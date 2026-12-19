import SunProof.Ratio
import SunProof.EvenSmall

/-! Control the odd part of any hypothetical squarefree exception. -/
namespace Sun303516
open Nat Finset

theorem Obstruction.first {m p : ℕ} (h : Obstruction m) (hp : p.Prime)
    (hd : p ∣ m+m.totient) : (p-1)*m.totient ≤ m := by
  simpa using h.prime_bound (d := 1) (by decide) (one_dvd _) hp (by simpa using hd)

theorem Obstruction.second {m p : ℕ} (h : Obstruction m) (hp : p.Prime)
    (hd : p ∣ 2*m+m.totient) : (p-1)*m.totient ≤ 2*m := by
  have hm := h.large
  exact h.prime_bound (by decide) (Nat.totient_even (by omega)).two_dvd hp hd

theorem Obstruction.prime_of_double {m p : ℕ} (h : Obstruction m) (lo : m < 8*m.totient)
    (hm : 3 ∣ m) (hf : 3 ∣ m.totient) (hp : p.Prime) (ne : p ≠ 2)
    (hd : p ∣ m+2*m.totient) : p = 3 := by
  by_contra ne3
  have hc : Coprime 3 p := prime_three.coprime_iff_not_dvd.mpr (by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h|h <;> omega)
  have h3 : (3:ℕ).totient = 2 := by decide
  have lt := h.shifts 3 1 p hm hf (by decide) hp hc (coprime_one_right _)
    (coprime_one_right _) (by simpa [h3] using hd) (one_dvd _)
  simp only [h3,one_mul] at lt
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have := hp.two_le
  have hh := Nat.mul_le_mul_right (2*m.totient) (show 4 ≤ p-1 by omega)
  omega

theorem factor_not_one {u : ℕ} (hf : ¬3 ∣ u.totient) {q : ℕ}
    (hq : q ∈ u.primeFactors) : ¬3 ∣ q-1 := by
  have t := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at t
  exact fun h => hf (h.trans t)

theorem ext_excl {u p : ℕ} (h : ¬p ∣ u) {q : ℕ}
    (hq : q ∈ u.primeFactors) : q ≠ p :=
  fun e => h (e ▸ Nat.dvd_of_mem_primeFactors hq)

theorem power_not_between {a b : ℕ} (h : 3^a < 3^b) : 3*3^a ≤ 3^b := by
  have he : a < b := lt_of_not_ge fun h' => h.not_ge (Nat.pow_le_pow_right (by decide) h')
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) he

theorem Obstruction.oddSmall {m : ℕ} (h : Obstruction m) (ho : Odd m)
    (few : m.primeFactors.card ≤ 6) : False := by
  have hm := h.large
  have hF := Nat.totient_pos.mpr (by omega : 0 < m)
  have he := (Nat.totient_even (by omega : 2 < m)).two_dvd
  have hm2 := ho.not_two_dvd_nat
  have lt : m < 4*m.totient := by have := ratio_seven ho (by omega); omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m+m.totient = 3^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    have upper := h.first hp hd
    have lo := hp.two_le
    have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have small : p-1 < 4 := by
      by_contra! hge
      exact lt.not_ge ((Nat.mul_le_mul_right _ hge).trans upper)
    have ne2 : p ≠ 2 := by rintro rfl; omega
    omega
  have ha3 : 3 ∣ 3^a := dvd_pow_self _ (by rintro rfl; simp at ha; omega)
  by_cases h3 : 3 ∣ m
  · have hf : 3 ∣ m.totient := by omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, m+2*m.totient = 3^b := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp hd
      exact h.prime_of_double (by omega) h3 hf hp (by rintro rfl; omega) hd
    have := power_not_between (a:=a) (b:=b) (by omega)
    omega
  · have hf : ¬3 ∣ m.totient := by omega
    have rat := ratio_noMod ho (fun q hq => ⟨ext_excl h3 hq, factor_not_one hf hq⟩) few
    have := h.parity
    omega

theorem extra_five {u : ℕ} (ho : Odd u) (hs : Squarefree u)
    (h5 : 5 ∣ u) (few : ¬256 ∣ u.totient) : u.primeFactors.card ≤ 6 := by
  obtain ⟨v,rfl⟩ := h5
  have hv : Odd v := ho.of_dvd_nat (dvd_mul_left _ _)
  have hc := Nat.coprime_of_squarefree_mul hs
  rw [Nat.totient_mul hc, show (5:ℕ).totient = 4 by decide] at few
  have hu : v.primeFactors.card ≤ 5 := by
    by_contra! hs'
    have h6 := two_power hv hs'
    norm_num at h6
    omega
  rw [Nat.primeFactors_mul (by decide) hv.pos.ne']
  have h := Finset.card_union_le (5:ℕ).primeFactors v.primeFactors
  have ht : (5:ℕ).primeFactors.card = 1 := by decide +kernel
  omega

theorem Obstruction.has_three {u : ℕ} (h : Obstruction (2*u)) (hu : Odd u)
    (few : ¬256 ∣ u.totient) :
    3 ∣ u ∧ 4*u.totient ≤ 2*u ∧ 2*u < 6*u.totient ∧ u.primeFactors.card ≤ 7 := by
  have hle : 4*(2*u).totient ≤ 2*u := le_of_not_gt (SunEven.close h (by simp))
  rw [Nat.totient_two_mul_of_odd hu] at hle
  have hs := h.sqfree.squarefree_of_dvd (dvd_mul_left u 2)
  have card : u.primeFactors.card ≤ 7 := by
    by_contra! hf
    exact few (two_power hu hf)
  refine ⟨?_,hle,ratio_seven hu card,card⟩
  by_contra h3
  by_cases h5 : 5 ∣ u
  · have := ratio_noThree hu (fun _ => ext_excl h3) (extra_five hu hs h5 few)
    omega
  · have := ratio_noThreeFive hu (fun q hq => ⟨ext_excl h3 hq,ext_excl h5 hq⟩) card
    omega

end Sun303516
#print axioms Sun303516.Obstruction.oddSmall
#print axioms Sun303516.Obstruction.has_three
