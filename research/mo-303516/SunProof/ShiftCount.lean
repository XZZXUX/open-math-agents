import SunProof.Core
import Mathlib.NumberTheory.PrimeCounting

/-!
An elementary replacement for a height argument: for a long family of
shifts, a distinct prime is needed for every denominator. The prime
powers are compared to a common multiple of all pairwise differences.
-/
namespace Sun303516
open Nat Finset

/-- If N does not divide L, some prime power divides N but not L. -/
theorem power_gap {N L : ℕ} (hN : 0 < N) (hL : 0 < L) (h : ¬ N ∣ L) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ∃ j : ℕ, p^j ∣ N ∧ ¬ p^j ∣ L := by
  rw [← Nat.factorization_prime_le_iff_dvd hN.ne' hL.ne'] at h
  push Not at h
  obtain ⟨p,hp,hbad⟩ := h
  refine ⟨p,hp,(hp.dvd_iff_one_le_factorization hN.ne').mpr (by omega),
    N.factorization p, (hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl, ?_⟩
  exact fun hf => not_le.mpr hbad ((hp.pow_dvd_iff_le_factorization hL.ne').mp hf)

private theorem power_separates {x y d e p L : ℕ} (hc : x.Coprime y)
    (hL : d-e ∣ L) (hpd : p ∣ d*x+y)
    (hd : ∃ i : ℕ, p^i ∣ d*x+y ∧ ¬ p^i ∣ L)
    (he : ∃ j : ℕ, p^j ∣ e*x+y ∧ ¬ p^j ∣ L) : False := by
  have hpc : p.Coprime x := Nat.Coprime.of_dvd_left hpd
    ((Nat.coprime_mul_right_add_left y x d).mpr hc.symm)
  obtain ⟨i,hi,hiL⟩ := hd
  obtain ⟨j,hj,hjL⟩ := he
  have hm : p^(min i j) ∣ (d-e)*x := by
    rw [Nat.sub_mul, ← Nat.add_sub_add_right (d*x) y (e*x)]
    exact Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow _ (min_le_left _ _)) hi)
      (dvd_trans (Nat.pow_dvd_pow _ (min_le_right _ _)) hj)
  have hb := dvd_trans ((hpc.pow_left _).dvd_of_dvd_mul_right hm) hL
  rcases le_total i j with hle|hge
  · rw [min_eq_left hle] at hb
    exact hiL hb
  · rw [min_eq_right hge] at hb
    exact hjL hb

/-- The primes are private to the shifts. This uses no analytic theorem. -/
theorem distinct_shift_primes {x y L : ℕ} (hc : x.Coprime y) (hp : 0 < L)
    (S : Finset ℕ) (hg : ∀ d ∈ S, L < d*x+y)
    (hgap : ∀ d ∈ S, ∀ e ∈ S, e < d → d-e ∣ L) :
    ∃ f : ℕ → ℕ, Set.InjOn f S ∧ ∀ d ∈ S, (f d).Prime ∧ f d ∣ d*x+y := by
  have hS : ∀ d : ℕ, ∃ p : ℕ, d ∈ S →
      p.Prime ∧ p ∣ d*x+y ∧ ∃ j : ℕ, p^j ∣ d*x+y ∧ ¬ p^j ∣ L := by
    intro d
    by_cases hd : d ∈ S
    · have hx := hg d hd
      obtain ⟨p,h1,h2,h3⟩ := power_gap (lt_trans hp hx) hp
        (fun h => not_le.mpr hx (Nat.le_of_dvd hp h))
      exact ⟨p,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨0,fun h => False.elim (hd h)⟩
  choose f hf using hS
  refine ⟨f, ?_, fun d hd => ⟨(hf d hd).1,(hf d hd).2.1⟩⟩
  intro d hd e he heq
  have hd' := hf d hd
  have he' := hf e he
  rw [heq] at hd'
  rcases lt_trichotomy d e with h|h|h
  · exact False.elim (power_separates hc (hgap e he d hd h) he'.2.1 he'.2.2 hd'.2.2)
  · exact h
  · exact False.elim (power_separates hc (hgap d hd e he h) hd'.2.1 hd'.2.2 he'.2.2)

def shortDivisors (F T : ℕ) := F.divisors.filter (· ≤ T)

theorem Obstruction.prime_bound {m : ℕ} (h : Obstruction m)
    {d q : ℕ} (hd : 0 < d) (hdF : d ∣ m.totient)
    (hp : q.Prime) (hq : q ∣ d*m+m.totient) :
    (q-1)*m.totient ≤ d*m := by
  by_cases hdiv : q ∣ d
  · have hle : q-1 ≤ d := le_trans (Nat.sub_le _ _) (Nat.le_of_dvd hd hdiv)
    exact Nat.mul_le_mul hle (Nat.totient_le m)
  · have hq1 : q ∣ d*m+(1:ℕ).totient*m.totient := by simpa using hq
    have hd1 : d ∣ (q-1)*((1:ℕ).totient*m.totient) := by
      simpa using (dvd_mul_of_dvd_right hdF (q-1))
    simpa using h.shifts 1 d q (one_dvd _) (one_dvd _) hd hp
      (Nat.coprime_one_left _) (Nat.coprime_one_left _)
      (hp.coprime_iff_not_dvd.mpr hdiv) hq1 hd1

/-- For every counterexample a whole divisor counting function
is bounded by a prime counting function. -/
theorem Obstruction.count {m T : ℕ} (h : Obstruction m)
    (hs : T.factorial ≤ m / Nat.gcd m m.totient) :
    (shortDivisors m.totient T).card ≤ (T*m/m.totient+1).primeCounting := by
  let g := m.gcd m.totient
  let x := m/g
  let y := m.totient/g
  have hm : 0 < m := lt_trans (by decide : 0 < 42) h.large
  have hF := Nat.totient_pos.mpr hm
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hx : g*x = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*y = m.totient := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hypos : 0 < y := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _ |>.trans (dvd_of_eq hy)) hF
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  let S := shortDivisors m.totient T
  have hmemb : ∀ d ∈ S, 0 < d ∧ d ∣ m.totient ∧ d ≤ T := by
    intro d hd
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hd
    have h3 := (Nat.mem_divisors.mp h1).1
    exact ⟨Nat.pos_of_dvd_of_pos h3 hF,h3,h2⟩
  have hb : ∀ d ∈ S, T.factorial < d*x+y := by
    intro d hd
    have hxle : T.factorial ≤ x := hs
    have := Nat.le_mul_of_pos_left x (hmemb d hd).1
    omega
  have hgap : ∀ d ∈ S, ∀ e ∈ S, e < d → d-e ∣ T.factorial := by
    intro d hd e _ he
    exact Nat.dvd_factorial (Nat.sub_pos_of_lt he)
      (le_trans (Nat.sub_le _ _) (hmemb d hd).2.2)
  obtain ⟨f,hfi,hfd⟩ := distinct_shift_primes hc (Nat.factorial_pos T) S hb hgap
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card_of_injOn f ?_ hfi
  intro d hd
  obtain ⟨hp,hq⟩ := hfd d hd
  obtain ⟨hpos,hdiv,hle⟩ := hmemb d hd
  have hf : f d ∣ d*m+m.totient := by
    have hgm : g*(d*x+y) = d*m+m.totient := by
      rw [Nat.mul_add, Nat.mul_left_comm, hx, hy]
    rw [← hgm]
    exact dvd_mul_of_dvd_right hq _
  have hu : (f d-1)*m.totient ≤ T*m := le_trans
    (h.prime_bound hpos hdiv hp hf) (Nat.mul_le_mul_right _ hle)
  have := (Nat.le_div_iff_mul_le hF).mpr hu
  exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩

end Sun303516
#print axioms Sun303516.Obstruction.count
