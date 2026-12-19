import SunProof.ShiftCount
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
/-!
A uniform sorting argument for bounds on m/φ(m).
The counting of factors of two and the comparison by order of the primes
are adapted and generalized from Topgrace, proofs/mo-303516.R2.H1.lean,
https://github.com/lefttosolve2/open-math-agents/pull/273799 (Apache-2.0).
-/
namespace Sun303516
open Finset Nat

theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
    2^k ∣ m.totient := by
  have each (p : ℕ) (hp : p ∈ m.primeFactors) : 2 ∣ p-1 := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have ne : p ≠ 2 := by
      intro e
      exact ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [← Nat.totient_prime prime]
    exact (Nat.totient_even (by have := prime.two_le; omega : 2 < p)).two_dvd
  have dv := Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => 2) (fun p => p-1) each
  rw [Finset.prod_const] at dv
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 2 hk) dv) _

def prefixNum (p : ℕ → ℕ) (k : ℕ) := ∏ i ∈ range k, p i
def prefixDen (p : ℕ → ℕ) (k : ℕ) := ∏ i ∈ range k, (p i - 1)

theorem rank_compare (P : ℕ → Prop) [DecidablePred P] (p : ℕ → ℕ) (K : ℕ)
    (hlo : ∀ i : Fin K, 2 ≤ p i.val)
    (rank : ∀ i : Fin K, ((range (p i.val)).filter P).card ≤ i.val)
    (S : Finset ℕ) (pr : ∀ q ∈ S, P q) (few : S.card ≤ K) :
    prefixDen p S.card * (∏ q ∈ S,q) ≤ prefixNum p S.card * (∏ q ∈ S,(q-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp [prefixNum,prefixDen]
  | insert q S top ih =>
    have nq : q ∉ S := fun h => (top q h).false
    rw [Finset.card_insert_of_notMem nq] at few ⊢
    have hq := pr q (Finset.mem_insert_self ..)
    have sub (r : ℕ) (hr : r ∈ S) := pr r (Finset.mem_insert_of_mem hr)
    have le : p S.card ≤ q := by
      by_contra! lt
      have hs : insert q S ⊆ (range (p S.card)).filter P := by
        intro x hx
        refine mem_filter.mpr ⟨mem_range.mpr ?_,pr x hx⟩
        rcases mem_insert.mp hx with rfl|h
        · exact lt
        · exact lt_trans (top x h) lt
      have hb := (card_le_card hs).trans (rank ⟨S.card,few⟩)
      rw [card_insert_of_notMem nq] at hb
      exact Nat.not_succ_le_self _ hb
    have lo : 2 ≤ p S.card := hlo ⟨S.card,few⟩
    have step : (p S.card-1)*q ≤ p S.card*(q-1) := by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      omega
    have data := Nat.mul_le_mul (ih sub (by omega)) step
    rw [mul_mul_mul_comm (prefixDen p S.card),mul_mul_mul_comm (prefixNum p S.card)] at data
    rw [show prefixNum p (S.card+1)=prefixNum p S.card*p S.card by unfold prefixNum; rw [Finset.prod_range_succ],
        show prefixDen p (S.card+1)=prefixDen p S.card*(p S.card-1) by unfold prefixDen; rw [Finset.prod_range_succ],
        Finset.prod_insert nq, Finset.prod_insert nq, mul_comm q, mul_comm (q-1)]
    exact data

theorem ratio_compare (P : ℕ → Prop) [DecidablePred P] (p : ℕ → ℕ) (K a b : ℕ)
    (hlo : ∀ i : Fin K, 2 ≤ p i.val)
    (rank : ∀ i : Fin K, ((range (p i.val)).filter P).card ≤ i.val)
    (hstrict : ∀ i : Fin (K+1), a*prefixNum p i.val < b*prefixDen p i.val)
    {m : ℕ} (hm : 0 < m) (pr : ∀ q ∈ m.primeFactors, P q) (few : m.primeFactors.card ≤ K) :
    a*m < b*m.totient := by
  have ratio := rank_compare P p K hlo rank m.primeFactors pr few
  have strict : a*prefixNum p m.primeFactors.card < b*prefixDen p m.primeFactors.card :=
    hstrict ⟨_,Nat.lt_succ_of_le few⟩
  have pos := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd m) hm
  have scaled := Nat.mul_le_mul_left m ratio
  rw [← mul_assoc,mul_comm m (prefixDen _ _),mul_assoc,← mul_assoc m,mul_comm m (prefixNum _ _),
      mul_assoc,← Nat.totient_mul_prod_primeFactors] at scaled
  have rel := Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using scaled :
      prefixDen p m.primeFactors.card * m * (∏ t ∈ m.primeFactors,t) ≤
      prefixNum p m.primeFactors.card * m.totient * (∏ t ∈ m.primeFactors,t)) pos
  have t := Nat.mul_lt_mul_of_pos_right strict (Nat.totient_pos.mpr hm)
  have ha := Nat.mul_le_mul_left a rel
  rw [← mul_assoc a (prefixNum ..)] at ha
  have h := lt_of_le_of_lt ha t
  rw [Nat.mul_left_comm a, mul_assoc, Nat.mul_left_comm b] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem oddFactor {m q : ℕ} (ho : Odd m) (hq : q ∈ m.primeFactors) :
    q.Prime ∧ q≠2 :=
  ⟨Nat.prime_of_mem_primeFactors hq,
    fun e => ho.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors hq)⟩


set_option maxRecDepth 16384 in
theorem ratio_seven {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 7) : 2*m < 6*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3,5,7,11,13,17,19][i]!) 7 2 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq

set_option maxRecDepth 16384 in
theorem ratio_twelve {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 12) : 2*m < 7*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3,5,7,11,13,17,19,23,29,31,37,41][i]!) 12 2 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq

set_option maxRecDepth 16384 in
theorem ratio_noThree {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3)
    (few : m.primeFactors.card ≤ 6) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3)
    (fun i => #[5,7,11,13,17,19][i]!) 6 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_noThreeFive {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3 ∧ q≠5)
    (few : m.primeFactors.card ≤ 7) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3 ∧ q≠5)
    (fun i => #[7,11,13,17,19,23,29][i]!) 7 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_noFive {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5)
    (few : m.primeFactors.card ≤ 7) : 2*m < 5*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5)
    (fun i => #[3,7,11,13,17,19,23][i]!) 7 2 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_noFiveThree {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5)
    (few : m.primeFactors.card ≤ 3) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5)
    (fun i => #[3,7,11][i]!) 3 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_noFiveMod {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠5 ∧ ¬3 ∣ q-1)
    (few : m.primeFactors.card ≤ 7) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠5 ∧ ¬3 ∣ q-1)
    (fun i => #[3,11,17,23,29,41,47][i]!) 7 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_noMod {m : ℕ} (ho : Odd m)
    (hr : ∀ q ∈ m.primeFactors, q≠3 ∧ ¬3 ∣ q-1)
    (few : m.primeFactors.card ≤ 6) : 3*m < 5*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2) ∧ q≠3 ∧ ¬3 ∣ q-1)
    (fun i => #[5,11,17,23,29,41][i]!) 6 3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => ⟨oddFactor ho hq,hr q hq⟩

set_option maxRecDepth 16384 in
theorem ratio_one {m : ℕ} (ho : Odd m)
    (few : m.primeFactors.card ≤ 1) : 1*m < 2*m.totient := by
  apply ratio_compare (fun q => (q.Prime ∧ q≠2))
    (fun i => #[3][i]!) 1 1 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ho.pos _ few
  exact fun q hq => oddFactor ho hq

end Sun303516
#print axioms Sun303516.ratio_noFiveMod
