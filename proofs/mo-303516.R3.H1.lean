import OMAReductions.R_mo_303516_R3

/-!
MO 303516, third reduction, step 1. Apache-2.0.
Sun's question https://mathoverflow.net/questions/303516

Amplification and the lower bound on the Euler product. Earlier witness
constructions by Tringali, Paseman and Xiao on MO, and prior work by
RobVanProd, zhoubobby and brennanmceachran. Topgrace's two adapted Lean
sections from https://github.com/lefttosolve2/open-math-agents/pull/273799
are marked in place. They are reorganized for the quadratic bound and
the shifted prime-factor obstruction used here.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/

noncomputable section
namespace Sun303516.Analytic
open Finset Real

def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def D (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p:ℝ) / (p-1:ℝ)
variable {P S : Finset ℕ} {p q N M : ℕ} {t : ℝ}

theorem prime_one (hp : Nat.Prime p) : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt

theorem Primes.sub (h : Primes S) (hs : P ⊆ S) : Primes P := fun p he => h p (hs he)

theorem D_pos (h : Primes S) : 0 < D S := by
  apply Finset.prod_pos
  intro p hp
  have := prime_one (h p hp)
  exact div_pos (by linarith) (by linarith)

structure CyclicSet (S : Finset ℕ) : Prop where
  primes : Primes S
  odd : 2 ∉ S
  avoids : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1

end Sun303516.Analytic
end

-- SunProof.Core
section

namespace Sun303516
open Nat

def Good (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient

theorem lift_one {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hm : Good m) : Good (p*m) := by
  obtain ⟨n, hn, hlt, hd⟩ := hm
  refine ⟨p*n, Nat.mul_pos hp.pos hn, ?_, ?_⟩
  · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
    rw [← Nat.mul_assoc p m m]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m hp.pos)
  · rw [← Nat.mul_add, Nat.totient_mul_of_prime_of_dvd hp hpm, Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    exact dvd_trans hd (Nat.mul_dvd_mul_left _
      (Nat.totient_dvd_of_dvd (Nat.dvd_mul_left n p)))

theorem trial {m c : ℕ} (hm : 0 < m) (hpos : m < c)
    (hs : c ≤ m*m) (hd : c ∣ m.totient * (c-m).totient) : Good m := by
  refine ⟨c-m, by omega, by omega, ?_⟩
  rwa [Nat.add_sub_of_le hpos.le]

theorem parity_trial (m : ℕ) (hm : 42 < m) (h : m+2 < 2*m.totient) :
    Good m := by
  have hs : 2*m.totient ≤ m*m :=
    Nat.mul_le_mul (by omega) (Nat.totient_le _)
  apply trial (c := 2*m.totient) (by omega) (by omega) hs
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ (Nat.totient_even (by omega)).two_dvd

theorem common_trial {m g : ℕ} (hm : 0 < m)
    (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (h : m < g.totient*m.totient) : Good m := by
  have hg : g.totient ≤ m := le_trans (Nat.totient_le _) (Nat.le_of_dvd hm hgm)
  apply trial hm h (Nat.mul_le_mul hg (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _
    (Nat.totient_dvd_of_dvd (Nat.dvd_sub (dvd_mul_of_dvd_right hgf _) hgm))

theorem four_trial {m : ℕ} (hm : 42 < m)
    (h : m < 4*m.totient) (hd : 4 ∣ (4*m.totient-m).totient) : Good m := by
  apply trial (by omega) h (Nat.mul_le_mul (by omega) (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ hd

theorem size_shift {m T d g q w : ℕ}
    (hm : 42 < m) (hd : 0 < d) (hg : 0 < g)
    (hT : T ≤ m) (hs : g = 1 → 2*T ≤ m+2)
    (he : d*w = (q-1)*T) (hdiv : g*q ∣ d*m+T) :
    w ≤ m*m := by
  have hql : g*q ≤ d*m+T := Nat.le_of_dvd (by have := Nat.le_mul_of_pos_left m hd; omega) hdiv
  have h : (m+T)*T ≤ g*(m*m) := by
    by_cases heq : g = 1
    · have h5 : 5*T ≤ 3*m := by have := hs heq; omega
      have h8 : 5*(m+T) ≤ 8*m := by omega
      have hq := Nat.mul_le_mul h8 h5
      rw [heq, one_mul]
      nlinarith only [hq, Nat.zero_le (m*m)]
    · have hg2 : 2 ≤ g := by omega
      calc
        _ ≤ (2*m)*m := Nat.mul_le_mul (by omega) hT
        _ = 2*(m*m) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hg2
  have hqT : g*(d*w) ≤ d*(g*(m*m)) := by
    rw [he, ← Nat.mul_assoc]
    calc
      _ ≤ (d*(m+T))*T := by
        apply Nat.mul_le_mul_right
        apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le q 1))
        apply le_trans hql
        rw [Nat.mul_add]
        have := Nat.le_mul_of_pos_left T hd
        omega
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_left_comm d g] at hqT
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hqT hg) hd

theorem shift_trial {m d g q w : ℕ}
    (hm : 42 < m) (hh : 2*m.totient ≤ m+2)
    (hd : 0 < d) (hg : 0 < g) (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (hsmall : g.totient*m.totient ≤ m)
    (hp : q.Prime) (hc : g.Coprime q) (hgd : g.Coprime d) (hqd : q.Coprime d)
    (hdiv : q ∣ d*m+g.totient*m.totient)
    (he : d*w = (q-1)*(g.totient*m.totient)) (hw : m < w) : Good m := by
  let T := g.totient*m.totient
  have hgt : g ∣ T := dvd_mul_of_dvd_right hgf _
  have hgq : g*q ∣ d*m+T := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_add (dvd_mul_of_dvd_right hgm _) hgt) hdiv
  have hw2 : w ≤ m*m := size_shift hm hd hg hsmall (by
    intro heq; simpa [heq] using hh) he hgq
  apply trial (by omega) hw hw2
  have hgn : g ∣ w-m := by
    apply Nat.dvd_sub _ hgm
    apply hgd.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_right hgt _
  have hqn : q ∣ w-m := by
    apply hqd.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left hdiv).mpr
    have hei : d*(w-m)+(d*m+T) = q*T := by
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hw.le, he]
      change (q-1)*T+T = q*T
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    rw [hei]
    exact Nat.dvd_mul_right _ _
  have hphi := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hgn hqn)
  rw [Nat.totient_mul hc, Nat.totient_prime hp] at hphi
  apply dvd_trans _ (Nat.mul_dvd_mul_left m.totient hphi)
  have hwdiv : w ∣ d*w := Nat.dvd_mul_left _ _
  rw [he] at hwdiv
  rw [show m.totient * (g.totient * (q - 1)) = (q-1)*(g.totient*m.totient) by ring]
  exact hwdiv

set_option maxHeartbeats 1200000 in
theorem initial_range {m : ℕ} (hm : 6 < m) (h : m ≤ 42) : Good m := by
  interval_cases m
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨13, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨35, by decide +kernel⟩
  · exact ⟨22, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨46, by decide +kernel⟩

theorem reduce_to_squarefree
    (squarecase : ∀ m : ℕ, 42 < m → Squarefree m → Good m) :
    ∀ m : ℕ, 6 < m → Good m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hs : m ≤ 42
    · exact initial_range hm hs
    by_cases hsf : Squarefree m
    · exact squarecase m (by omega) hsf
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, a, ha⟩ := hsf
    let t := p*a
    have hmt : m = p*t := by rw [ha, Nat.mul_assoc]
    have ht : 0 < t := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hmt
      omega
    have hpt : p ∣ t := Nat.dvd_mul_right _ _
    have h6 : 6 < t := by
      by_contra! hz
      have hp6 := le_trans (Nat.le_of_dvd ht hpt) hz
      have h36 := Nat.mul_le_mul hp6 hz
      omega
    have hlt : t < m := by
      rw [hmt]
      have hh := Nat.mul_le_mul_right t hp.two_le
      omega
    rw [hmt]
    exact lift_one hp hpt (ih t hlt h6)

structure Obstruction (m : ℕ) : Prop where
  large : 42 < m
  sqfree : Squarefree m
  parity : 2*m.totient ≤ m+2
  four : m < 4*m.totient → ¬4 ∣ (4*m.totient-m).totient
  common : ∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m
  shifts : ∀ g d q : ℕ, g ∣ m → g ∣ m.totient → 0 < d → q.Prime →
      g.Coprime q → g.Coprime d → q.Coprime d →
      q ∣ d*m+g.totient*m.totient → d ∣ (q-1)*(g.totient*m.totient) →
      (q-1)*(g.totient*m.totient) ≤ d*m

theorem obstruction_of_failure {m : ℕ} (hm : 42 < m) (hs : Squarefree m)
    (bad : ¬ Good m) : Obstruction m := by
  have hh : 2*m.totient ≤ m+2 := le_of_not_gt fun h => bad (parity_trial m hm h)
  have hcommon : ∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m :=
    fun _ hgm hgf => le_of_not_gt fun h => bad (common_trial (by omega) hgm hgf h)
  refine ⟨hm, hs, hh, fun h hd => bad (four_trial hm h hd), hcommon, ?_⟩
  intro g d q hgm hgf hd hp hc hgd hqd hdiv hdvd
  obtain ⟨w, hw⟩ := hdvd
  by_contra! h
  rw [hw] at h
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgm (by omega)
  exact bad (shift_trial hm hh hd hg hgm hgf (hcommon g hgm hgf) hp hc hgd hqd
    hdiv hw.symm (Nat.lt_of_mul_lt_mul_left h))

theorem reduction (exclude : ∀ m : ℕ, ¬ Obstruction m) : ∀ m : ℕ, 6 < m → Good m := by
  apply reduce_to_squarefree
  intro m hm hs
  by_contra bad
  exact exclude m (obstruction_of_failure hm hs bad)

end Sun303516

end

-- SunProof.ShiftCount
section

namespace Sun303516
open Nat Finset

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

end

-- SunProof.Ratio
-- Adapted from Topgrace, PR 273799, mo-303516.R2.H1, Apache-2.0.
section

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

end

-- SunProof.EvenSmall
-- Adapted from Topgrace, PR 273799, mo-303516.R1.H2.R1.H1, Apache-2.0.
section

namespace SunEven
open Finset

open Sun303516

private theorem two_power {m k : ℕ} (ho : Odd m) (hk : k ≤ m.primeFactors.card) :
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

private theorem residue (x e : ℕ) (hx : x%2 = 1) :
    (x^e)%8 = if e%2 = 0 then 1 else x%8 := by
  have sq : x*x%8 = 1 := by
    rw [Nat.mul_mod]
    have : x%8 = 1 ∨ x%8 = 3 ∨ x%8 = 5 ∨ x%8 = 7 := by omega
    rcases this with h | h | h | h <;> rw [h]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases he : e%2 = 0
    · rw [if_pos he, if_neg (by omega : (e+1)%2 ≠ 0), one_mul, Nat.mod_mod]
    · rw [if_neg he, if_pos (by omega : (e+1)%2 = 0), ← Nat.mul_mod, sq]

private theorem smooth (A B w : ℕ) (positive : 0 < w)
    (factors : ∀ p : ℕ, p.Prime → p ∣ w → p = A ∨ p = B) :
    ∃ b c : ℕ, w = A^b*B^c := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases one : w = 1
    · exact ⟨0, 0, by simpa⟩
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd one
    have dich := factors p hp dvd
    obtain ⟨t, rfl⟩ := dvd
    have pos : 0 < t := Nat.pos_of_mul_pos_left positive
    have lt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt pos
    obtain ⟨b, c, he⟩ := ih t lt pos (fun q hq d => factors q hq (dvd_mul_of_dvd_right d _))
    rcases dich with e | e
    · exact ⟨b+1, c, by rw [he, e, pow_succ]; ring⟩
    · exact ⟨b, c+1, by rw [he, e, pow_succ]; ring⟩

private theorem period {M k : ℕ} (t n : ℕ) (h : t^k ≡ 1 [MOD M]) :
    t^(n%k) ≡ t^n [MOD M] := by
  have r := ((h.pow (n/k)).symm).mul_left (t^(n%k))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at r
  exact r

private def M : Nat := 32*13*31*41*61
private def possible (X Y k t m : Nat) : Prop :=
  ∃ r : Fin k, (X+6*t^r.val)%m = 3*Y%m
private instance (X Y k t m : Nat) : Decidable (possible X Y k t m) := by
  unfold possible
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem sieveFour :
    ∀ a b : Fin 60,
      let X := 9^a.val
      let Y := 5*25^b.val
      X%13 ≠ 2*Y%13 →
      (X%7 = 3*Y%7 ∨ X%11 = 3*Y%11) →
      possible X Y 4 121 32 →
      possible X Y 30 49 403 →
      possible X Y 60 49 533 →
      possible X Y 30 49 61 →
      ∀ u v : Fin 60, (X+6*49^u.val*121^v.val)%M ≠ (3*Y)%M := by
  decide +kernel

private def N : Nat := 16*13*19*37

set_option maxHeartbeats 0 in
private theorem sieveTwo :
    ∀ a b u : Fin 18,
      let X := 3*9^a.val
      let Y := 20*25^b.val
      X%13 ≠ 2*Y%13 → (X+33*121^u.val)%N ≠ (3*Y)%N := by
  decide +kernel

private theorem sieve2 (a b u s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 3*9^a+33*121^u = 3*(20*25^b)) (sum : s+3*9^a = 2*(20*25^b)) :
    False := by
  have x := (period (M := N) (k := 18) 9 a (by decide)).mul_left 3
  have y := (period (M := N) (k := 18) 25 b (by decide)).mul_left 20
  have z := (period (M := N) (k := 18) 121 u (by decide)).mul_left 33
  have n13 : 13 ∣ N := by decide
  have ne : 3*9^(a%18)%13 ≠ (2*(20*25^(b%18)))%13 := by
    intro con
    have h := ((x.of_dvd n13).symm.trans con).trans ((y.mul_left 2).of_dvd n13)
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have e := x.add z
  rw [eq] at e
  exact sieveTwo ⟨a%18,by omega⟩ ⟨b%18,by omega⟩ ⟨u%18,by omega⟩ ne
    (e.trans (y.mul_left 3).symm)

private theorem sieve4 (a b u v s : ℕ) (no13 : ¬ 13 ∣ s)
    (eq : 9^a+6*49^u*121^v = 3*(5*25^b)) (sum : s+9^a = 2*(5*25^b))
    (large : 1 < 49^u*121^v) : False := by
  have x := period (M := 77*M) (k := 60) 9 a (by decide)
  have y := (period (M := 77*M) (k := 60) 25 b (by decide)).mul_left 5
  let X := 9^(a%60)
  let Y := 5*25^(b%60)
  have ne : X%13 ≠ (2*Y)%13 := by
    intro con
    have h := ((x.of_dvd (show 13 ∣ 77*M by decide)).symm.trans con).trans
      ((y.mul_left 2).of_dvd (show 13 ∣ 77*M by decide))
    rw [← sum] at h
    unfold Nat.ModEq at h
    omega
  have match_p (p : ℕ) (dv : p ∣ 77*M) (use : p ∣ 6*49^u*121^v) : X%p = 3*Y%p := by
    have z := Nat.modEq_zero_iff_dvd.mpr use
    have t := (x.of_dvd dv).add z.symm
    rw [add_zero, eq] at t
    exact t.trans ((y.mul_left 3).of_dvd dv).symm
  have flag : X%7 = 3*Y%7 ∨ X%11 = 3*Y%11 := by
    by_cases h : u = 0
    · have hv : v ≠ 0 := by intro e; rw [e,h] at large; norm_num at large
      exact Or.inr (match_p 11 (by decide) (dvd_mul_of_dvd_right
        (dvd_pow (by decide : 11 ∣ 121) hv) _))
    · exact Or.inl (match_p 7 (by decide) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow (by decide : 7 ∣ 49) h) _) _))
  have test (k t m : ℕ) (pos : 0 < k) (dv : m ∣ 77*M) (per : t^k ≡ 1 [MOD m])
      (i j : ℕ) (hi : t^i ≡ 49 [MOD m]) (hj : t^j ≡ 121 [MOD m]) : possible X Y k t m := by
    refine ⟨⟨(i*u+j*v)%k, Nat.mod_lt _ pos⟩, ?_⟩
    have term := (hi.pow u).mul (hj.pow v)
    rw [← pow_mul, ← pow_mul, ← pow_add] at term
    have z := ((period t _ per).trans term).mul_left 6
    rw [← mul_assoc 6 (49^u)] at z
    have e := (x.of_dvd dv).add z
    rw [eq] at e
    exact e.trans ((y.mul_left 3).of_dvd dv).symm
  have dm : M ∣ 77*M := dvd_mul_left _ _
  have zz := ((period (M := M) (k := 60) 49 u (by decide)).mul_left 6).mul
    (period (M := M) (k := 60) 121 v (by decide))
  have endEq := (x.of_dvd dm).add zz
  rw [eq] at endEq
  exact sieveFour ⟨a%60,by omega⟩ ⟨b%60,by omega⟩ ne flag
    (test 4 121 32 (by decide) (by decide) (by decide) 2 1 (by decide) (by decide))
    (test 30 49 403 (by decide) (by decide) (by decide) 1 11 (by decide) (by decide))
    (test 60 49 533 (by decide) (by decide) (by decide) 1 17 (by decide) (by decide))
    (test 30 49 61 (by decide) (by decide) (by decide) 1 15 (by decide) (by decide))
    ⟨u%60,by omega⟩ ⟨v%60,by omega⟩ (endEq.trans ((y.mul_left 3).of_dvd dm).symm)

private theorem parity3 (p i : ℕ) (hp : p%3 = 2) :
    p^i%3 = if i%2 = 0 then 1 else 2 := by
  have sq : p^2 ≡ 1 [MOD 3] := by
    rw [pow_two]
    change p*p%3 = 1%3
    rw [Nat.mul_mod,hp]
  have h := period p i sq
  unfold Nat.ModEq at h
  rw [← h]
  by_cases even : i%2 = 0
  · simp [even]
  · rw [if_neg even, show i%2 = 1 by omega, pow_one,hp]

private theorem rem3_one (p i : ℕ) (hp : p%3 = 1) : p^i%3 = 1 := by
  have h : p ≡ 1 [MOD 3] := hp
  have q := h.pow i
  rw [one_pow] at q
  exact q

private theorem odd_part (s E a b c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 3 ≤ a) (ao : a%2 = 1)
    (eq : 3^a+E = 3*(2^b*5^c)) (sum : s+3^a = 2*(2^b*5^c))
    (rem : (2^b*5^c)%3 = 2) (odd : E%2 = 1)
    (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let T := E/3
  have et : E = 3*T := by dsimp [T]; omega
  have remT : T%3 = 2 := by omega
  have par : (b%2 = 0 ∧ c%2 = 1) ∨ (b%2 = 1 ∧ c%2 = 0) := by
    rw [Nat.mul_mod, parity3 2 b (by decide), parity3 5 c (by decide)] at rem
    split_ifs at rem <;> norm_num at rem <;> omega
  have red (p : ℕ) (pr : p.Prime) (d : p ∣ T) :
      (p = 7 ∧ b%2 = 1) ∨ (p = 11 ∧ b%2 = 0) := by
    have de : p ∣ E := by rw [et]; exact dvd_mul_of_dvd_right d _
    have hi := small p pr de
    have no2 : p ≠ 2 := by rintro rfl; omega
    have no3 : p ≠ 3 := by rintro rfl; omega
    have test : ∀ q : Fin 13, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
        ∀ i j : Fin q.val, i.val ≠ 0 →
        (i.val^2%q.val = (5*j.val^2)%q.val → q.val = 11) ∧
        (i.val^2%q.val = (2*j.val^2)%q.val → q.val = 7) := by decide +kernel
    let X := 3^(a/2)
    let Y := 2^(b/2)*5^(c/2)
    have nx : X%p ≠ 0 := by
      intro h
      exact no3 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp
        (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)))
    have rule := test ⟨p,by omega⟩ pr no2 no3 ⟨X%p,Nat.mod_lt _ pr.pos⟩
      ⟨Y%p,Nat.mod_lt _ pr.pos⟩ nx
    have ee : 3^a = 3*X^2 := by
      dsimp [X]
      rw [← pow_mul, ← pow_succ', show a/2*2+1 = a by omega]
    have sumT : X^2+T = 2^b*5^c := by omega
    have con : X^2 ≡ 2^b*5^c [MOD p] := by
      have e := (Nat.ModEq.refl (X^2)).add (Nat.modEq_zero_iff_dvd.mpr d)
      rw [sumT,add_zero] at e
      exact e.symm
    have lift (k : ℕ) (h : 2^b*5^c = k*Y^2) :
        (X%p)^2%p = (k*(Y%p)^2)%p := by
      rw [h] at con
      exact ((Nat.mod_modEq X p).pow 2).trans
        (con.trans (((Nat.mod_modEq Y p).pow 2).mul_left k).symm)
    rcases par with l | r
    · refine Or.inr ⟨rule.1 (lift 5 ?_),l.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show b/2*2 = b by omega,
        show 5^c = 5*5^(c/2*2) by rw [← pow_succ',show c/2*2+1=c by omega]]
      ring
    · refine Or.inl ⟨rule.2 (lift 2 ?_),r.1⟩
      dsimp [Y]
      rw [mul_pow, ← pow_mul, ← pow_mul, show c/2*2 = c by omega,
        show 2^b = 2*2^(b/2*2) by rw [← pow_succ',show b/2*2+1=b by omega]]
      ring
  have t : T = 11^T.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p pr d
    rcases red p pr d with h | h
    · have seven : T = 7^T.primeFactorsList.length := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
        intro q pq dq
        rcases red q pq dq with l | r <;> omega
      have h7 := rem3_one 7 T.primeFactorsList.length (by decide)
      rw [← seven] at h7
      omega
    · exact h.1
  let j := T.primeFactorsList.length
  have t' : T = 11^j := t
  have jo : j%2 = 1 := by
    have r := parity3 11 j (by decide)
    rw [← t'] at r
    split at r <;> omega
  have evenb : b%2 = 0 := by
    have l := red 11 (by decide) (by rw [t']; exact dvd_pow_self _ (by omega))
    omega
  have e8 := residue 11 j (by decide)
  have a8 := residue 3 a (by decide)
  rw [← t'] at e8
  rw [if_neg (by omega : j%2 ≠ 0)] at e8
  rw [if_neg (by omega : a%2 ≠ 0)] at a8
  have eqb : b = 2 := by
    by_cases g : 3 ≤ b
    · have h8 : 8 ∣ 2^b*5^c := dvd_mul_of_dvd_left (pow_dvd_pow 2 g) _
      omega
    have h5 := residue 5 c (by decide)
    by_cases z : b = 0
    · rw [z,pow_zero,one_mul] at eq
      split at h5 <;> omega
    omega
  have hx : 3^a = 3*9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(a/2)+1 = a by omega]
  have hy : 2^b*5^c = 20*25^(c/2) := by
    rw [eqb, show 25 = (5:ℕ)^2 by decide, ← pow_mul,
      show 5^c = 5*5^(2*(c/2)) by rw [← pow_succ',show 2*(c/2)+1=c by omega]]
    ring
  have ht : E = 33*121^(j/2) := by
    rw [et,t', show 121 = (11:ℕ)^2 by decide, ← pow_mul,
      show 11^j = 11*11^(2*(j/2)) by rw [← pow_succ',show 2*(j/2)+1=j by omega]]
    ring
  exact sieve2 (a/2) (c/2) (j/2) s no13 (by omega) (by omega)

private theorem even_part (s E a c : ℕ)
    (no13 : ¬ 13 ∣ s) (big : 2 ≤ a) (ae : a%2 = 0) (co : c%2 = 1)
    (eq : 3^a+E = 3*5^c) (sum : s+3^a = 2*5^c)
    (large : 6 < E) (small : ∀ p : ℕ, p.Prime → p ∣ E → p ≤ 12) : False := by
  have a8 := residue 3 a (by decide)
  have c8 := residue 5 c (by decide)
  rw [if_pos ae] at a8
  rw [if_neg (by omega : c%2 ≠ 0)] at c8
  have dv9 : 9 ∣ 3^a := pow_dvd_pow 3 big
  have c3 := parity3 5 c (by decide)
  rw [if_neg (by omega : c%2 ≠ 0)] at c3
  let T := E/6
  have factor : E = 6*T := by dsimp [T]; omega
  have t3 : T%3 = 1 := by omega
  have t4 : T%4 = 1 := by omega
  have facts (p : ℕ) (pr : p.Prime) (dp : p ∣ T) : p = 7 ∨ p = 11 := by
    have de : p ∣ E := by rw [factor]; exact dvd_mul_of_dvd_right dp _
    have hi := small p pr de
    have n2 : p ≠ 2 := by rintro rfl; omega
    have n3 : p ≠ 3 := by rintro rfl; omega
    have n5 : p ≠ 5 := by
      rintro rfl
      have dy : 5 ∣ 5^c := dvd_pow_self 5 (by omega)
      have dx : 5 ∣ 3^a := by omega
      exact (by decide : ¬ 5 ∣ 3) (pr.dvd_of_dvd_pow dx)
    exact (by decide : ∀ r : Fin 13, r.val.Prime → r.val ≠ 2 → r.val ≠ 3 → r.val ≠ 5 →
      r.val = 7 ∨ r.val = 11) ⟨p,by omega⟩ pr n2 n3 n5
  obtain ⟨u,v,ht⟩ := smooth 7 11 T (by omega) facts
  have ve : v%2 = 0 := by
    rw [ht,Nat.mul_mod,rem3_one 7 u (by decide),parity3 11 v (by decide)] at t3
    split at t3 <;> omega
  have ue : u%2 = 0 := by
    have t8 : T%8 = 1 ∨ T%8 = 5 := by omega
    rw [ht, Nat.mul_mod, residue 7 u (by decide), residue 11 v (by decide), if_pos ve] at t8
    split at t8 <;> omega
  have hx : 3^a = 9^(a/2) := by
    rw [show 9 = (3:ℕ)^2 by decide, ← pow_mul, show 2*(a/2)=a by omega]
  have hy : 5^c = 5*25^(c/2) := by
    rw [show 25 = (5:ℕ)^2 by decide, ← pow_mul, ← pow_succ', show 2*(c/2)+1=c by omega]
  have hT : T = 49^(u/2)*121^(v/2) := by
    rw [ht, show 49 = (7:ℕ)^2 by decide, show 121 = (11:ℕ)^2 by decide, ← pow_mul, ← pow_mul,
      show 2*(u/2) = u by omega,show 2*(v/2) = v by omega]
  apply sieve4 (a/2) (c/2) (u/2) (v/2) s no13
  · rw [mul_assoc 6, ← hT]
    omega
  · omega
  · rw [← hT]
    omega

private structure Bad (m : ℕ) : Prop where
  high : 42 < m
  lt : m < 4*m.totient
  first : ∀ p ∈ (m+m.totient).primeFactors, (p-1)*m.totient ≤ m
  second : ∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m
  obs : Obstruction m

private theorem Bad.four {m : ℕ} (h : Bad m) : ¬ 4 ∣ (4*m.totient-m).totient :=
  h.obs.four h.lt

private theorem Bad.big_prime {m p : ℕ} (h : Bad m) (lt : m < 3*m.totient)
    (four : 4 ∣ m.totient) (pr : p.Prime) (dv : p ∣ m+m.totient/4) : p ≤ 12 := by
  by_contra! big
  have dv' : p ∣ 4*m+m.totient := by
    have h4 : p ∣ 4*(m+m.totient/4) := dvd_mul_of_dvd_right dv 4
    rwa [Nat.mul_add,Nat.mul_div_cancel' four] at h4
  have upper := h.obs.prime_bound (by decide) four pr dv'
  have lower := Nat.mul_le_mul_right m.totient (by omega : 12 ≤ p-1)
  omega

private theorem Bad.smooth_first {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ m+m.totient) : p = 2 ∨ p = 3 := by
  have high := h.high
  have bound := h.first p (pr.mem_primeFactors dp (by omega))
  have lt := h.lt
  have lo := pr.two_le
  have sm : p-1 < 4 := by
    by_contra! ge
    exact lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have ne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
  omega

private theorem Bad.smooth_second {m p : ℕ} (h : Bad m) (pr : p.Prime)
    (dp : p ∣ 2*m+m.totient) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∧ 3*m.totient ≤ m := by
  by_cases eq : p = 2
  · exact Or.inl eq
  have odd := pr.odd_of_ne_two eq
  have hp : 2*(p/2)+1 = p := by have := Nat.odd_iff.mp odd; omega
  have bound := h.second (p/2) (by rwa [hp]) (by rwa [hp])
  have sm : p/2 < 4 := by
    by_contra! ge
    exact h.lt.not_ge ((Nat.mul_le_mul_right _ ge).trans bound)
  have lo := pr.two_le
  by_cases e : p = 7
  · subst p; exact Or.inr (Or.inr (Or.inr ⟨rfl,bound⟩))
  omega

private theorem Bad.squarefree {m s : ℕ} (h : Bad m) (_ho : Odd s) (ds : s ∣ m) :
    Squarefree s := h.obs.sqfree.squarefree_of_dvd ds

private theorem as_prime {s : ℕ} (hs : 1 < s) (sf : Squarefree s)
    (card : s.primeFactors.card ≤ 1) : s.Prime := by
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_cases hz : s.primeFactors.card = 0
  · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at prod
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : s.primeFactors.card = 1)
  have pr := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [hp])
  rw [hp, Finset.prod_singleton] at prod
  exact prod ▸ pr

private theorem exact_two {s : ℕ} (hs : 1 < s) (ho : Odd s) (sf : Squarefree s)
    (four : 4 ∣ s.totient) (n8 : ¬ 8 ∣ s.totient) :
    s%4 = 1 ∧ (s.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s=p*q ∧ s.totient=(p-1)*(q-1)) := by
  by_cases low : s.primeFactors.card ≤ 1
  · have pr := as_prime hs sf low
    rw [Nat.totient_prime pr] at four
    exact ⟨by omega,Or.inl pr⟩
  have few : s.primeFactors.card ≤ 2 := by
    by_contra! many
    exact n8 (two_power ho (by omega : 3 ≤ s.primeFactors.card))
  obtain ⟨p,q,ne,e⟩ := Finset.card_eq_two.mp (by omega : s.primeFactors.card = 2)
  have hp := Nat.prime_of_mem_primeFactors (show p ∈ s.primeFactors by simp [e])
  have hq := Nat.prime_of_mem_primeFactors (show q ∈ s.primeFactors by simp [e])
  have prod := Nat.prod_primeFactors_of_squarefree sf
  rw [e, Finset.prod_pair ne] at prod
  have phi : s.totient = (p-1)*(q-1) := by
    rw [← prod,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr ne),
        Nat.totient_prime hp,Nat.totient_prime hq]
  have np : ¬ 2 ∣ p := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_left h q)
  have nq : ¬ 2 ∣ q := fun h => ho.not_two_dvd_nat (prod ▸ dvd_mul_of_dvd_right h p)
  have n4p : ¬ 4 ∣ p-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul h (by omega : 2 ∣ q-1))
  have n4q : ¬ 4 ∣ q-1 := fun h => n8 (phi.symm ▸ Nat.mul_dvd_mul (by omega : 2 ∣ p-1) h)
  refine ⟨?_,Or.inr ⟨p,q,hp,hq,prod.symm,phi⟩⟩
  rw [← prod,Nat.mul_mod,show p%4=3 by omega,show q%4=3 by omega]

private theorem prime_from_sum {s m : ℕ} (h : Bad m) (ho : Odd s)
    (four : 4 ∣ s.totient) (dvd : s+s.totient/2 ∣ m+m.totient) :
    ∃ a : ℕ, s+s.totient/2 = 3^a := by
  have n2 := ho.not_two_dvd_nat
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p pr dp
  rcases h.smooth_first pr (dp.trans dvd) with rfl | e
  · omega
  · exact e

private theorem two_not_one {s m : ℕ} (h : Bad m) (hs : 10 < s)
    (ho : Odd s) (ds : s ∣ m) (sum : s+s.totient/2 ∣ m+m.totient)
    (one : 2*s.totient-s = 1) : False := by
  have sf := h.squarefree ho ds
  by_cases four : 4 ∣ s.totient
  · obtain ⟨a,ha⟩ := prime_from_sum h ho four sum
    by_cases eight : 8 ∣ s.totient
    · have p := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at p
      have even : a%2 = 0 := by
        by_contra no
        rcases (show a%4=1 ∨ a%4=3 by omega) with t | t <;> rw [t] at p <;> norm_num at p <;> omega
      have r := residue 3 a (by decide)
      rw [if_pos even] at r
      omega
    · have e := (exact_two (by omega) ho sf four eight).1
      omega
  · have card : s.primeFactors.card ≤ 1 := by
      by_contra! many
      exact four (two_power ho (by omega : 2 ≤ s.primeFactors.card))
    have pr := as_prime (by omega) sf card
    rw [Nat.totient_prime pr] at one
    omega

private theorem multiple_four {m : ℕ} (h : Bad m) (dv : 4 ∣ m) : False := by
  obtain ⟨s,rfl⟩ := dv
  have high := h.high
  have four := h.four
  have lt := h.lt
  have ev := (Nat.totient_even (by omega : 2 < 4*s)).two_dvd
  rcases Nat.even_or_odd s with he | ho
  · have e := he.two_dvd
    have d8 : 8 ∣ 4*(4*s).totient-4*s := by omega
    have raw := Nat.totient_dvd_of_dvd d8
    rw [show Nat.totient 8 = 4 by decide] at raw
    exact four raw
  · have phi : (4*s).totient = 2*s.totient := by
      rw [show 4*s=2*(2*s) by omega,Nat.totient_two_mul_of_even (by exact even_two_mul _),
        Nat.totient_two_mul_of_odd ho]
    have ge := (Nat.totient_even (by omega : 2 < s)).two_dvd
    let t := 2*s.totient-s
    have notone : t ≠ 1 := by
      apply two_not_one h (by omega) ho (dvd_mul_left _ _)
      exact ⟨4,by omega⟩
    have ot : Odd t := by
      apply Nat.odd_iff.mpr
      have := ho.not_two_dvd_nat
      dsimp [t]
      omega
    have tp : 2 < t := by have := ot.not_two_dvd_nat; omega
    have ee := (Nat.totient_even tp).two_dvd
    rw [show 4*(4*s).totient-4*s = 2*(2*t) by dsimp [t]; omega,
        Nat.totient_two_mul_of_even (even_two_mul t),Nat.totient_two_mul_of_odd ot] at four
    omega

private theorem three_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (four : 4 ∣ s.totient) (d3 : 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have sf := h.squarefree ho (dvd_mul_left s 2)
  have no9 := Nat.squarefree_iff_prime_squarefree.mp sf 3 (by decide)
  have d9 : 9 ∣ 3^a := pow_dvd_pow 3 (by omega : 2 ≤ a)
  let t := 2*s.totient-s
  have dt : 3 ∣ t := by dsimp [t]; omega
  have n9 : ¬ 9 ∣ t := by dsimp [t]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have tor : Odd t := by
    apply Nat.odd_iff.mpr
    have := ho.not_two_dvd_nat
    dsimp [t]
    omega
  have no4 : ¬ 4 ∣ t.totient := by
    have nd := h.four
    rw [show 4*(2*s).totient-2*s=2*t by dsimp [t]; omega, Nat.totient_two_mul_of_odd tor] at nd
    exact nd
  have eq : t = 3 := by
    obtain ⟨v,ev⟩ := dt
    by_contra ne
    have not3 : ¬ 3 ∣ v := by omega
    have vodd : ¬ 2 ∣ v := by have := tor.not_two_dvd_nat; omega
    have vbig : 2 < v := by omega
    rw [ev,Nat.totient_mul ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr not3),
        show Nat.totient 3=2 by decide] at no4
    have := (Nat.totient_even vbig).two_dvd
    omega
  have eq3 : 2*s.totient-s=3 := eq
  have n8 : ¬ 8 ∣ s.totient := by
    intro d8
    have r := residue 3 a (by decide)
    have even : a%2=0 := by rw [← ha] at r; split at r <;> omega
    have t5 : 3^a%5 = 1 ∨ 3^a%5 = 4 := by
      have e := period (M:=5) (k:=4) 3 a (by decide)
      unfold Nat.ModEq at e
      rw [← e]
      rcases (show a%4=0 ∨ a%4=2 by omega) with t | t <;> rw [t] <;> decide
    omega
  rcases (exact_two (by omega) ho sf four n8).2 with hs | ⟨p,q,hp,hq,prod,g⟩
  · rw [Nat.totient_prime hs] at eq3
    omega
  · rw [prod] at d3
    rcases (by decide : Nat.Prime 3).dvd_mul.mp d3 with d | d
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp d
      subst p; omega
    · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp d
      subst q; omega

private theorem prime_case {s : ℕ} (h : Bad (2*s)) (ho : Odd s) (pr : s.Prime) : False := by
  have high := h.high
  have phi : (2*s).totient = s-1 := by
    rw [Nat.totient_two_mul_of_odd ho,Nat.totient_prime pr]
  let t := 2*s+(2*s).totient
  have ts : t+1=3*s := by dsimp [t]; omega
  obtain ⟨a,ha⟩ : ∃ a : ℕ, t = 2^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    rcases h.smooth_first hp d with e | rfl
    · exact e
    · omega
  have ge : 3 ≤ a := by by_contra! ne; interval_cases a <;> norm_num at ha <;> omega
  have e8 : 8 ∣ t := by rw [ha]; exact pow_dvd_pow 2 ge
  let u := 2*(2*s)+(2*s).totient
  have us : u+1=5*s := by dsimp [u]; omega
  have r : u%8=6 := by omega
  obtain ⟨b,hb⟩ : ∃ b : ℕ, u/2 = 3^b := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp d
    have du : p ∣ u := by rw [show u=2*(u/2) by omega]; exact dvd_mul_of_dvd_right d _
    rcases h.smooth_second hp du with rfl | ok | rfl | ⟨_,bad⟩
    · omega
    · exact ok
    · omega
    · omega
  have eq : 3^(b+1) = 5*2^(a-1)+1 := by
    have h2 : 2^a=2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [pow_succ]
    omega
  have four : (b+1)%4 = 0 := by
    have e := period (M:=5) (k:=4) 3 (b+1) (by decide)
    unfold Nat.ModEq at e
    have bound := Nat.mod_lt (b+1) (by decide : 0 < 4)
    interval_cases h' : (b+1)%4 <;> norm_num at e <;> omega
  let z := 3^((b+1)/2)
  have sq : z*z = 3^(b+1) := by
    dsimp [z]
    rw [← pow_add, show (b+1)/2+(b+1)/2=b+1 by omega]
  have rz : z%8=1 := by
    dsimp [z]
    rw [residue 3 _ (by decide), if_pos (by omega : ((b+1)/2)%2=0)]
  have d : z+1 ∣ 5*2^(a-1) := by
    refine ⟨z-1,?_⟩
    rw [Nat.mul_sub,add_mul,one_mul,mul_one]
    omega
  let v := (z+1)/2
  have odd : Odd v := by apply Nat.odd_iff.mpr; dsimp [v]; omega
  have dv : v ∣ z+1 := ⟨2,by dsimp [v]; omega⟩
  have d5 : v ∣ 5 := (odd.coprime_two_right.pow_right (a-1)).dvd_of_dvd_mul_right (dv.trans d)
  have vl := Nat.le_of_dvd (by decide : 0 < 5) d5
  have zl : z ≤ 9 := by dsimp [v] at vl; omega
  have bound := Nat.mul_le_mul zl zl
  rw [pow_succ] at sq
  omega
private theorem no_four {u : ℕ} (hu : 1 < u) (odd : u%2 = 1) (no : ¬ 4 ∣ u.totient) :
    ∃ r j : ℕ, r.Prime ∧ r%4 = 3 ∧ u = r^j := by
  obtain ⟨r, pr, dr⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have low := pr.two_le
  have oddr : ¬ 2 ∣ r := fun h => (by omega : ¬ 2 ∣ u) (h.trans dr)
  have dv := Nat.totient_dvd_of_dvd dr
  rw [Nat.totient_prime pr] at dv
  have rem : ¬ 4 ∣ r-1 := fun h => no (h.trans dv)
  have card : u.primeFactors.card ≤ 1 := by
    by_contra! many
    exact no (two_power (Nat.odd_iff.mpr odd) (by omega : 2 ≤ u.primeFactors.card))
  refine ⟨r, _, pr, by omega, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro p hp dp
  exact Finset.card_le_one_iff.mp card (hp.mem_primeFactors dp (by omega))
    (pr.mem_primeFactors dr (by omega))

private theorem square_mod_five {t : ℕ} (ht : 0 < t)
    (ht4 : t%4=1) (no : ¬ 4 ∣ t.totient) : t%5 ≠ 2 ∧ t%5 ≠ 3 := by
  by_cases eq : t=1
  · rw [eq]; decide
  obtain ⟨p,j,_,rem,e⟩ := no_four (by omega : 1 < t) (by omega) no
  have res := residue p j (by omega)
  rw [← e] at res
  have even : j%2=0 := by split at res <;> omega
  have sq : t=p^(j/2)*p^(j/2) := by rw [← pow_add, show j/2+j/2=j by omega,e]
  rw [sq, Nat.mul_mod]
  have h := Nat.mod_lt (p^(j/2)) (by decide : 0<5)
  interval_cases hv : p^(j/2)%5 <;> decide

set_option maxHeartbeats 900000 in
private theorem parity_a {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a) :
    a%2=0 := by
  have lt := h.lt
  have phi := Nat.totient_two_mul_of_odd ho
  have ra := residue 3 a (by decide)
  by_contra no
  rw [if_neg no] at ra
  let t := 2*s.totient-s
  have ht : 0 < t := by dsimp [t]; omega
  have ht4 : t%4=1 := by dsimp [t]; omega
  have htodd : Odd t := Nat.odd_iff.mpr (by omega)
  have n4 := h.four
  rw [show 4*(2*s).totient-2*s = 2*t by dsimp [t]; omega,Nat.totient_two_mul_of_odd htodd] at n4
  have sq := square_mod_five ht ht4 n4
  have e : 5 ∣ t+3^a := by dsimp [t]; omega
  have h5 := period (M:=5) (k:=4) 3 a (by decide)
  unfold Nat.ModEq at h5
  rcases (show a%4=1 ∨ a%4=3 by omega) with hc|hc <;> rw [hc] at h5 <;> norm_num at h5 <;> omega

set_option maxHeartbeats 1500000 in
private theorem parity_of_eight {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (eight : 8 ∣ s.totient) (a : ℕ) (ha : s+s.totient/2 = 3^a)
    (rB : (s+s.totient/4)%3=2) :
    a%2=0 ∧ ¬ 5 ∣ s ∧ ¬ 32 ∣ s.totient := by
  let B := s+s.totient/4
  have r : B%3=2 := rB
  have high := h.high
  have lt := h.lt
  have n2 := ho.not_two_dvd_nat
  have phi := Nat.totient_two_mul_of_odd ho
  have sum : 2*(2*s)+(2*s).totient = 4*B := by dsimp [B]; omega
  have odd : ¬ 2 ∣ B := by dsimp [B]; omega
  obtain ⟨c,d,pow⟩ : ∃ c d : ℕ, B=5^c*7^d := by
    refine smooth 5 7 B (by omega) ?_
    intro p hp dp
    have dv : p ∣ 2*(2*s)+(2*s).totient := by rw [sum]; exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with rfl | rfl | e | ⟨e,_⟩
    · omega
    · omega
    · exact Or.inl e
    · exact Or.inr e
  have co : c%2=1 := by
    rw [pow,Nat.mul_mod,parity3 5 c (by decide),rem3_one 7 d (by decide)] at r
    split at r <;> omega
  have d5 : 5 ∣ B := by
    rw [pow]; exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
  have ae := parity_a h ho eight a ha
  have ra := residue 3 a (by decide)
  refine ⟨ae,?_,?_⟩
  · intro d
    have dv : 5 ∣ 3^a := by dsimp [B] at d5; omega
    exact (by decide : ¬ 5 ∣ 3) ((by decide : Nat.Prime 5).dvd_of_dvd_pow dv)
  intro d32
  rw [if_pos ae] at ra
  have rem : B%8=1 := by dsimp [B]; omega
  rw [pow,Nat.mul_mod,residue 5 c (by decide),residue 7 d (by decide),if_neg (by omega : c%2≠0)] at rem
  split at rem <;> norm_num at rem

private theorem no_five {s : ℕ} (hs : 21 < s)
    (sf : Squarefree s) (n8 : ¬ 8 ∣ s.totient) : ¬ 5 ∣ s := by
  rintro ⟨w,rfl⟩
  have n5 : ¬ 5 ∣ w := by
    intro d
    exact Nat.squarefree_iff_prime_squarefree.mp sf 5 (by decide) (Nat.mul_dvd_mul_left 5 d)
  have cop := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  have ev := (Nat.totient_even (by omega : 2 < w)).two_dvd
  rw [Nat.totient_mul cop,show Nat.totient 5 = 4 by decide] at n8
  omega

set_option maxHeartbeats 600000 in
private theorem ratio {s : ℕ} (hs : 21 < s) (ho : Odd s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) (n5 : ¬ 5 ∣ s)
    (n32 : ¬ 32 ∣ s.totient) : 2*s < 3*s.totient := by
  have card : s.primeFactors.card ≤ 4 := by
    by_contra! ge
    exact n32 (two_power ho (by omega : 5 ≤ s.primeFactors.card))
  have low (p : ℕ) (hp : p ∈ s.primeFactors) : 11 ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 2 ∣ p := fun d => ho.not_two_dvd_nat (d.trans dp)
    have b : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have c : ¬ 5 ∣ p := fun d => n5 (d.trans dp)
    have d : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    by_contra! small
    exact (by decide : ∀ r : Fin 11, r.val.Prime → ¬ 2 ∣ r.val → ¬ 3 ∣ r.val →
      ¬ 5 ∣ r.val → ¬ 3 ∣ r.val-1 → False) ⟨p,small⟩ pr a b c d
  have compare : (∏ p ∈ s.primeFactors, 10*p) ≤ ∏ p ∈ s.primeFactors, 11*(p-1) :=
    Finset.prod_le_prod (by intros; omega) (by intro p hp; have := low p hp; omega)
  have prod := Nat.prod_primeFactors_of_squarefree sf
  have phi : s.totient = ∏ p ∈ s.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,prod,Nat.div_self (by omega),one_mul]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    prod,← phi] at compare
  interval_cases e : s.primeFactors.card <;> norm_num at compare <;> omega

private theorem phi_mod_three {s : ℕ} (hs : 21 < s) (sf : Squarefree s)
    (n3 : ¬ 3 ∣ s) (nf : ¬ 3 ∣ s.totient) : s.totient%3 = 1 := by
  have each (p : ℕ) (hp : p ∈ s.primeFactors) : (p-1)%3=1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dp := Nat.dvd_of_mem_primeFactors hp
    have dv := Nat.totient_dvd_of_dvd dp
    rw [Nat.totient_prime pr] at dv
    have a : ¬ 3 ∣ p := fun d => n3 (d.trans dp)
    have b : ¬ 3 ∣ p-1 := fun d => nf (d.trans dv)
    have lo := pr.two_le
    omega
  have aux (S : Finset ℕ) (h : ∀ p ∈ S, (p-1)%3=1) : (∏ p ∈ S, (p-1))%3=1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp,Nat.mul_mod,h p (Finset.mem_insert_self p S),
          ih (fun z hz => h z (Finset.mem_insert_of_mem hz))]
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self (by omega),one_mul]
  exact aux _ each

set_option maxHeartbeats 2500000 in
private theorem regular {s : ℕ} (h : Bad (2*s)) (ho : Odd s)
    (sf : Squarefree s) (four : 4 ∣ s.totient) (n3 : ¬ 3 ∣ s)
    (a : ℕ) (big : 3 ≤ a) (ha : s+s.totient/2=3^a) : False := by
  have high := h.high
  have hs : 21 < s := by omega
  have d3 : 3 ∣ 3^a := dvd_pow_self _ (by omega)
  have nf : ¬ 3 ∣ s.totient := by omega
  have no13 : ¬ 13 ∣ s := by
    intro d
    have t := Nat.totient_dvd_of_dvd d
    rw [Nat.totient_prime (by decide : Nat.Prime 13)] at t
    omega
  have rG := phi_mod_three hs sf n3 nf
  let B := s+s.totient/4
  have rB : B%3=2 := by dsimp [B]; omega
  have eight := fun e => parity_of_eight h ho e a ha rB
  have limits : (¬ 5 ∣ s) ∧ ¬ 32 ∣ s.totient := by
    by_cases e : 8 ∣ s.totient
    · exact (eight e).2
    · exact ⟨no_five hs sf e,by omega⟩
  have lt := ratio hs ho sf n3 nf limits.1 limits.2
  have phi := Nat.totient_two_mul_of_odd ho
  have lt3 : 2*s < 3*(2*s).totient := by omega
  let E := 2*s+(2*s).totient/4
  have small (p : ℕ) (hp : p.Prime) (dp : p ∣ E) : p ≤ 12 :=
    h.big_prime lt3 (by omega) hp dp
  have support (p : ℕ) (hp : p.Prime) (dp : p ∣ B) : p=2 ∨ p=5 := by
    have dv : p ∣ 2*(2*s)+(2*s).totient := by
      rw [show 2*(2*s)+(2*s).totient=4*B by dsimp [B]; omega]
      exact dvd_mul_of_dvd_right dp _
    rcases h.smooth_second hp dv with e | rfl | e | ⟨_,bad⟩
    · exact Or.inl e
    · omega
    · exact Or.inr e
    · omega
  have eq : 3^a+E=3*B := by dsimp [B,E]; omega
  have sum : s+3^a=2*B := by dsimp [B]; omega
  have n2 := ho.not_two_dvd_nat
  by_cases e : 8 ∣ s.totient
  · have ae := (eight e).1
    obtain ⟨c,pow⟩ : ∃ c : ℕ, B=5^c := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dp
      rcases support p hp dp with rfl | r
      · dsimp [B] at dp; omega
      · exact r
    have co : c%2=1 := by
      rw [pow,parity3 5 c (by decide)] at rB
      split at rB <;> omega
    exact even_part s E a c no13 (by omega) ae co (by omega) (by omega) (by omega) small
  · have rem := (exact_two (by omega) ho sf four e).1
    have ao : a%2=1 := by
      have remA := residue 3 a (by decide)
      split at remA <;> omega
    obtain ⟨b,c,pow⟩ := smooth 2 5 B (by omega) support
    have odd : E%2=1 := by dsimp [E]; omega
    exact odd_part s E a b c no13 big ao (by omega) (by omega) (by omega) odd small

theorem close {m : ℕ} (ho' : Obstruction m) (he : Even m) (lt : m < 4*m.totient) :
    False := by
  have hm := ho'.large
  have h : Bad m := by
    refine ⟨hm,lt,?_,?_,ho'⟩
    · intro p hp
      simpa using ho'.prime_bound (d:=1) (by decide) (one_dvd _) (Nat.prime_of_mem_primeFactors hp)
        (by simpa using Nat.dvd_of_mem_primeFactors hp)
    · intro k hp hd
      have hq := ho'.prime_bound (d:=2) (by decide) (Nat.totient_even (by omega)).two_dvd hp hd
      rw [Nat.add_sub_cancel,Nat.mul_assoc] at hq
      omega
  by_cases d4 : 4 ∣ m
  · exact multiple_four h d4
  obtain ⟨s,rfl⟩ := he.two_dvd
  have ho : Odd s := Nat.odd_iff.mpr (by omega)
  have sf := h.squarefree ho (dvd_mul_left s 2)
  by_cases pr : s.Prime
  · exact prime_case h ho pr
  have card : 2 ≤ s.primeFactors.card := by
    by_contra! few
    exact pr (as_prime (by omega) sf (by omega))
  have four : 4 ∣ s.totient := two_power ho card
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨a,ha⟩ := prime_from_sum h ho four ⟨2,by omega⟩
  have big : 3 ≤ a := by by_contra! sm; interval_cases a <;> norm_num at ha <;> omega
  by_cases d3 : 3 ∣ s
  · exact three_case h ho four d3 a big ha
  · exact regular h ho sf four d3 a big ha
end SunEven

end

-- SunProof.LowBase
section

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

end

-- SunProof.LowEven
section

namespace Sun303516
open Nat Finset

theorem Obstruction.five_shift {m p : ℕ} (h : Obstruction m) (lo : m < 8*m.totient)
    (hm : 5 ∣ m) (hf : 5 ∣ m.totient) (hp : p.Prime) (ne : p ≠ 2)
    (hd : p ∣ m+4*m.totient) : p = 5 := by
  by_contra ne5
  have hc : Coprime 5 p := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by
    intro h5
    rcases (Nat.dvd_prime hp).mp h5 with h|h <;> omega)
  have h5 : (5:ℕ).totient = 4 := by decide
  have lt := h.shifts 5 1 p hm hf (by decide) hp hc (coprime_one_right _)
    (coprime_one_right _) (by simpa [h5] using hd) (one_dvd _)
  simp only [h5,one_mul] at lt
  have := hp.two_le
  have hh := Nat.mul_le_mul_right (4*m.totient) (show 2 ≤ p-1 by omega)
  omega

variable {u v : ℕ}

theorem smoothA (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) {p : ℕ} (hp : p.Prime) (hd : p ∣ u+v) :
    p = 3 ∨ p = 5 := by
  have hh : p ∣ 2*u+(2*u).totient := by rw [hv, ← mul_add]; exact dvd_mul_of_dvd_right hd _
  have b := h.first hp hh
  rw [hv] at b
  have small : p-1 < 6 := by
    by_contra! hge
    have := Nat.mul_le_mul_right (2*v) hge
    omega
  have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  have := hp.two_le
  omega

theorem must_share_three (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (he : 2 ∣ v) (lt : u < 6*v)
    (lo : 4*v ≤ u) (h3 : 3 ∣ u) (few : u.primeFactors.card ≤ 7) : 3 ∣ v := by
  have hm := h.large
  have phi := Nat.totient_two_mul_of_odd ho
  by_contra hf
  obtain ⟨a,ha⟩ : ∃ a : ℕ, u+v = 5^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    rcases smoothA h ho hv he lt hp hd with rfl|e
    · omega
    · exact e
  have h5 : ¬5 ∣ u := by
    intro hd
    have hv5 : 5 ∣ v := by
      have : 5 ∣ 5^a := dvd_pow_self _ (by rintro rfl; simp at ha; omega)
      omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, u+4*v = 5^b := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dd
      have hh : p ∣ 2*u+4*(2*u).totient := by
        rw [show 2*u+4*(2*u).totient = 2*(u+4*v) by omega]
        exact dvd_mul_of_dvd_right dd _
      have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
      exact h.five_shift (by omega) (by omega) (by omega) hp ne2 hh
    have hlt : a < b := lt_of_not_ge fun he' => (show 5^a < 5^b by omega).not_ge
      (Nat.pow_le_pow_right (by decide) he')
    have hh := Nat.pow_le_pow_right (show 0 < 5 by decide) hlt
    rw [pow_succ] at hh
    omega
  have h3' : ¬3 ∣ u.totient := by omega
  have := ratio_noFiveMod ho (fun q hq => ⟨ext_excl h5 hq, factor_not_one h3' hq⟩) few
  omega

theorem mod_3powers (c : ℕ) : (3:ℕ)^c % 8 = 1 ∨ 3^c % 8 = 3 := by
  induction c with
  | zero => decide
  | succ c ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

theorem mod_5powers (j : ℕ) : ((5:ℕ)^j % 8 = 1 ∧ 5^j % 3 = 1) ∨
    (5^j % 8 = 5 ∧ 5^j % 3 = 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod _ _ 8,Nat.mul_mod _ _ 3]
    rcases ih with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide

theorem only_seven {b : ℕ} (hb : 0 < b) (h7 : ∀ p : ℕ, p.Prime → p ∣ b → p=7) :
    b%3 = 1 := by
  rw [Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' (fun {p} => h7 p)]
  generalize b.primeFactorsList.length = k
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod, ih]

theorem ac_powers (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) (h3 : 3 ∣ u) (hf : 3 ∣ v) :
    ∃ c j : ℕ, 27 ∣ 3^c ∧ u+2*v = 3^c ∧ u+v = 3*5^j ∧ 5 ∣ 5^j ∧ ¬5 ∣ u+2*v := by
  have hm := h.large
  have hu := ho.not_two_dvd_nat
  obtain ⟨c,hc⟩ : ∃ c : ℕ, u+2*v = 3^c := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ 2*u+2*(2*u).totient := by
      rw [show 2*u+2*(2*u).totient = 2*(u+2*v) by omega]
      exact dvd_mul_of_dvd_right dd _
    exact h.prime_of_double (by omega) (by omega) (by omega) hp (by rintro rfl; omega) hh
  have hb : 3 ≤ c := by by_contra! he'; interval_cases c <;> norm_num at hc <;> omega
  have h27 : 27 ∣ 3^c := Nat.pow_dvd_pow 3 hb
  have h9 : ¬9 ∣ u := fun hd => Nat.squarefree_iff_prime_squarefree.mp
    (h.sqfree.squarefree_of_dvd (dvd_mul_left u 2)) 3 prime_three hd
  have hd : 3 ∣ u+v := by omega
  obtain ⟨w,hw⟩ := hd
  obtain ⟨j,hj⟩ : ∃ j : ℕ, w = 5^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ u+v := by rw [hw]; exact dvd_mul_of_dvd_right dd _
    rcases smoothA h ho hv he lt hp hh with rfl|hh'
    · omega
    · exact hh'
  rw [hj] at hw
  refine ⟨c,j,h27,hc,hw,dvd_pow_self _ ?_,?_⟩
  · rintro rfl; simp at hw; omega
  · rw [hc]; intro hd5
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd5
    omega

theorem residue_five {c j : ℕ} (h : 3^c % 8 = (3*5^j) % 8) : 5^j % 3 = 1 := by
  rw [Nat.mul_mod] at h
  rcases mod_5powers j with ⟨_,r⟩ | ⟨r,_⟩
  · exact r
  rw [r] at h
  have := mod_3powers c
  omega

theorem low_b {c j : ℕ} (hc : u+2*v = 3^c) (hj : u+v = 3*5^j)
    (h27 : 27 ∣ 3^c) (h8 : 8 ∣ v) : ∃ b, u+v/2 = 9*b ∧ b%3=2 := by
  have h : 3^c % 8 = (3*5^j) % 8 := by rw [← hc,← hj]; omega
  have hr := residue_five h
  obtain ⟨l,hl⟩ := h27
  have hs : 5^j = 3*(5^j/3)+1 := by omega
  have hv : 2*(u+v/2) = 9*5^j - 3^c := by omega
  have ht : 9 ∣ u+v/2 := by omega
  obtain ⟨b,hb⟩ := ht
  refine ⟨b,hb,?_⟩
  have h2 : 2*b+3*l = 5^j := by omega
  clear hl hc hj h hs hv hb h8
  omega

theorem check_seven {b : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (h4 : 4 ∣ v) (hb : u+v/2 = 9*b)
    (hb3 : b%3 = 2) (h5 : 5 ∣ u+v) (hn : ¬5 ∣ u+2*v)
    (hr : 2*u < 5*(2*u).totient) : False := by
  have hp' (p : ℕ) (hp : p.Prime) (dp : p ∣ b) : p < 11 := by
    have hdiv : p ∣ 2*(2*u)+(2*u).totient := by
      rw [show 2*(2*u)+(2*u).totient = 36*b by omega]
      exact dvd_mul_of_dvd_right dp _
    have hu := h.second hp hdiv
    by_contra! ge
    have := Nat.mul_le_mul_right (2*u).totient (show 10 ≤ p-1 by omega)
    omega
  have h2 := ho.not_two_dvd_nat
  have bn2 : ¬2 ∣ b := by omega
  have bn3 : ¬3 ∣ b := by omega
  have bn5 : ¬5 ∣ b := by omega
  have b7 : ∀ p : ℕ, p.Prime → p ∣ b → p = 7 := by
    intro p hp dp
    have np : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := ⟨fun e => bn2 (e ▸ dp),fun e => bn3 (e ▸ dp),
      fun e => bn5 (e ▸ dp)⟩
    exact (by decide +kernel : ∀ t : Fin 11, t.val.Prime → t.val ≠ 2 ∧ t.val ≠ 3 ∧ t.val ≠ 5 →
      t.val = 7) ⟨p,hp' p hp dp⟩ hp np
  have := only_seven (by omega : 0 < b) b7
  omega

set_option maxHeartbeats 450000 in
theorem obstruction_even_low {u : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (few : ¬256 ∣ u.totient) : False := by
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨h3,hlo,hhi,card⟩ := h.has_three ho few
  have hk : 2 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_one ho (by omega)
    omega
  have h4 : 4 ∣ u.totient := two_power ho hk
  obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
  have he : 2 ∣ v := by omega
  have hf := must_share_three h ho hv he (by omega) (by omega) h3 card
  obtain ⟨c,j,h27,hc,hj,hd,h5⟩ := ac_powers h ho hv he (by omega) h3 hf
  have hnu : ¬ 5 ∣ u := by omega
  have hup := ratio_noFive ho (fun _ => ext_excl hnu) card
  have hk4 : 4 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_noFiveThree ho (fun _ => ext_excl hnu) (by omega)
    omega
  have h16 : 16 ∣ u.totient := two_power ho hk4
  have h8 : 8 ∣ v := by omega
  obtain ⟨b,hb,b3⟩ := low_b hc hj h27 h8
  exact check_seven h ho hv (dvd_trans (by decide : 4 ∣ 8) h8) hb b3
    (by rw [hj]; exact dvd_mul_of_dvd_right hd _) h5 (by rwa [phi])

end Sun303516

end

-- SunProof.Window
section

namespace Sun303516
open Nat Finset

structure Chain (B w J x y : ℕ) : Prop where
  pos : 0 < y
  odd : Odd x
  cop : x.Coprime y
  high : 2^w ∣ y
  bounds : ∀ i ≤ J, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i

def NoChain (B w J : ℕ) := ∀ x y : ℕ, ¬ Chain B w J x y

theorem Obstruction.normalize {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, 0 < δ ∧ Odd u ∧ m = δ*u ∧ m.totient = δ*v ∧
      128 ∣ v ∧ (7*m.totient ≤ m → 4096 ∣ v) := by
  have hm := h.large
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have hu : 256 ∣ u.totient := Classical.byContradiction fun hn => obstruction_even_low h ho hn
    have phi := Nat.totient_two_mul_of_odd ho
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
    refine ⟨2,u,v,by decide,ho,rfl,hv,by omega,?_⟩
    intro h7
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    have hh : 8192 ∣ u.totient := two_power ho hk
    omega
  · have hk : 7 ≤ m.primeFactors.card := by
      by_contra! hf
      exact h.oddSmall ho (by omega)
    refine ⟨1,m,m.totient,by decide,ho,by simp,by simp,two_power ho hk,?_⟩
    intro h7
    apply two_power (k:=12) ho
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega

theorem Obstruction.scaled {m a w : ℕ} (h : Obstruction m) (ha : 0 < a)
    (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) :
    ∃ g x y : ℕ, 0 < g ∧ m = g*x ∧ a*m.totient = g*y ∧
      0 < y ∧ Odd x ∧ x.Coprime y ∧ 2^w ∣ y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hv,h7,h12⟩ := h.normalize
  obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime u (a*v)
  have hg := Nat.gcd_pos_of_pos_left (a*v) ho.pos
  have hf : 0 < m.totient := Nat.totient_pos.mpr (lt_trans (by decide : 0 < 42) h.large)
  have hp : 0 < a*v := Nat.mul_pos ha (Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_mul_left v δ) (dvd_of_eq hv.symm)) hf)
  have hdv : 2^w ∣ v := by
    rcases hw with e | ⟨e,e'⟩
    · exact (Nat.pow_dvd_pow 2 e).trans h7
    · exact (Nat.pow_dvd_pow 2 e').trans (h12 e)
  refine ⟨δ*u.gcd (a*v),x,y,Nat.mul_pos hδ hg,?_,?_,?_,ho.of_dvd_nat ⟨_,hx⟩,hc,?_⟩
  · rw [hm,Nat.mul_assoc, Nat.mul_comm (u.gcd _) x, ← hx]
  · rw [hv,Nat.mul_left_comm, Nat.mul_assoc δ, Nat.mul_comm (u.gcd _) y, ← hy]
  · rw [hy] at hp
    exact Nat.pos_of_mul_pos_right hp
  · have cp := (ho.coprime_two_left.of_dvd_right (Nat.gcd_dvd_left u (a*v))).pow_left w
    exact cp.dvd_of_dvd_mul_right (hy ▸ dvd_mul_of_dvd_right hdv a)

theorem Obstruction.chain {m B w J : ℕ} (h : Obstruction m)
    (lt : m < B*m.totient) (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) (hj : J < w) :
    ∃ x y, Chain B w J x y := by
  obtain ⟨g,x,y,hg,hm,hf,hp,ho,hc,hd⟩ := h.scaled (by decide : 0 < 1) hw
  rw [one_mul] at hf
  refine ⟨x,y,hp,ho,hc,hd,?_⟩
  intro i hi q hq hdiv
  have hiw : i ≤ w := by omega
  have hdy := dvd_trans (Nat.pow_dvd_pow 2 hiw) hd
  have hdf : 2^i ∣ m.totient := by rw [hf]; exact dvd_mul_of_dvd_right hdy _
  have hdm : q ∣ 2^i*m+m.totient := by
    have he : 2^i*m+m.totient = g*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add g,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _
  have hlt := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2^i by positivity)
  rw [← Nat.mul_assoc, Nat.mul_comm (2^i) B] at hlt
  have hb := h.prime_bound (by positivity) hdf hq hdm
  have := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hb hlt)
  omega

theorem Obstruction.eight {m : ℕ} (h : Obstruction m)
    (c₇ : NoChain 7 7 5) (c₈ : NoChain 8 9 6) : 8*m.totient ≤ m := by
  by_contra! lt
  by_cases he : m < 7*m.totient
  · obtain ⟨x,y,c⟩ := h.chain he (Or.inl le_rfl) (by decide : 5 < 7)
    exact c₇ x y c
  · obtain ⟨x,y,c⟩ := h.chain lt (.inr ⟨le_of_not_gt he,by decide⟩) (by decide : 6 < 9)
    exact c₈ x y c

end Sun303516

end

-- SunProof.SquareFinal
section

namespace Sun303516

theorem small_orders (q : ℕ) (hp : q.Prime) (hodd : Odd q) (hlim : q ≤ 8) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ q ∣ 2^i-1 ∧ ¬ q^2 ∣ 2^i-1 := by
  have h : q = 3 ∨ q = 5 ∨ q = 7 := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases h with rfl|rfl|rfl
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩

private theorem square_dvd {q n : ℕ} (hp : q.Prime)
    (hd : q ∣ n) (hs : ∃ t : ℕ, n = t^2) : q^2 ∣ n := by
  obtain ⟨t,rfl⟩ := hs
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _

theorem all_squares_impossible {x y : ℕ} (hc : x.Coprime y)
    (Z : ℕ → ℕ) (h0 : 1 < Z 0) (ho : Odd (Z 0))
    (hs : ∀ q : ℕ, q.Prime → q ∣ Z 0 → q ≤ 8)
    (he : ∀ i : ℕ, i ≤ 4 → 2^i*Z i = 2^i*x+y)
    (hsq : ∀ i : ℕ, i ≤ 4 → ∃ t : ℕ, Z i = t^2) : False := by
  let q := (Z 0).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ Z 0 := Nat.minFac_dvd _
  have hq : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_left hd (Nat.coprime_two_right.mpr ho))
  have hx : q.Coprime x := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    have hz : Z 0 = x+y := by simpa using he 0 (by decide)
    rw [hz] at hd
    have hy : q ∣ y := (Nat.dvd_add_iff_right hv).mpr hd
    have hd1 := Nat.dvd_gcd hv hy
    rw [hc.gcd_eq_one] at hd1
    exact hp.not_dvd_one hd1
  obtain ⟨i,_,hi,hi1,hi2⟩ := small_orders q hp hq (hs q hp hd)
  have hz : Z 0 = x+y := by simpa using he 0 (by decide)
  have hpow : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
  have hrel : 2^i*Z i = (2^i-1)*x + Z 0 := by
    rw [he i hi, hz, Nat.sub_mul, one_mul]
    have : x ≤ 2^i*x := Nat.le_mul_of_pos_left x hpow
    omega
  have hdi : q ∣ Z i := by
    apply ((Nat.coprime_two_right.mpr hq).pow_right i).dvd_of_dvd_mul_left
    rw [hrel]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hi1 _) hd
  have both := dvd_mul_of_dvd_right (square_dvd hp hdi (hsq i hi)) (2^i)
  rw [hrel] at both
  exact hi2 ((hx.pow_left 2).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (square_dvd hp hd (hsq 0 (by decide)))).mpr both))

end Sun303516

end

-- SunProof.Patterns
section

namespace Sun303516.Sieve
open Nat

def row (s : ℕ → ℕ) (n : ℕ) := (List.range n).map s

@[simp] theorem row_len (s : ℕ → ℕ) (n : ℕ) : (row s n).length = n := by
  simp [row]

theorem row_step (s : ℕ → ℕ) (n : ℕ) : row s (n+1) = row s n ++ [s n] := by
  simp [row,List.range_succ]

theorem row_get (s : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    (row s n)[i]?.getD 0 = s i := by
  rw [row,List.getElem?_map,List.getElem?_range hi]; rfl

structure Parts (B w J x y : ℕ) (s : ℕ → ℕ) : Prop where
  chain : Chain B w J x y
  size : J < w
  fact : ∀ i ≤ J, Squarefree (s i) ∧ ∃ z : ℕ, z^2*s i = x+y/2^i

variable {B w J x y p t i j k n : ℕ} {s : ℕ → ℕ}

theorem split (h : Chain B w J x y) (hj : J < w) : ∃ s, Parts B w J x y s := by
  choose s z hz using fun i : ℕ => Nat.sq_mul_squarefree (x+y/2^i)
  exact ⟨s,h,hj,fun i _ => ⟨(hz i).2,z i,(hz i).1⟩⟩

theorem Parts.dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^i ∣ y :=
  dvd_trans (Nat.pow_dvd_pow 2 (le_trans hi h.size.le)) h.chain.high

theorem Parts.val_dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^(w-i) ∣ y/2^i := by
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2^i by positivity)
  rw [← pow_add, Nat.add_sub_of_le (le_trans hi h.size.le), Nat.mul_div_cancel' (h.dvd hi)]
  exact h.chain.high

theorem Parts.odd (h : Parts B w J x y s) (hi : i ≤ J) : Odd (x+y/2^i) := by
  have hj := h.size
  exact h.chain.odd.add_even (even_iff_two_dvd.mpr ((dvd_pow_self 2
    (by omega : w-i ≠ 0)).trans (h.val_dvd hi)))

theorem Parts.divisor (h : Parts B w J x y s) (hi : i ≤ J) : s i ∣ x+y/2^i := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  rw [← hz]; exact dvd_mul_left _ _

theorem Parts.eqn (h : Parts B w J x y s) (hi : i ≤ J) :
    2^i*(x+y/2^i) = 2^i*x+y := by rw [Nat.mul_add,Nat.mul_div_cancel' (h.dvd hi)]

theorem Parts.residue (h : Parts B w J x y s) (hi : i ≤ J) :
    s i ≡ x [MOD 2^min 3 (w-i)] := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  have ho := h.odd hi
  rw [← hz] at ho
  have hodd : Odd z := ho.of_dvd_nat ((dvd_pow_self z (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have hs : z^2 ≡ 1 [MOD 8] := by
    have h₁ := Nat.odd_iff.mp hodd
    change z^2 % 8 = 1
    rw [pow_two,Nat.mul_mod]
    rcases (show z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 by omega) with e|e|e|e <;> rw [e]
  have ht := (hs.mul_right (s i)).of_dvd
    (show 2^min 3 (w-i) ∣ 8 from Nat.pow_dvd_pow 2 (min_le_left ..))
  rw [one_mul,hz] at ht
  apply ht.symm.trans
  have hd := (Nat.pow_dvd_pow 2 (min_le_right 3 (w-i))).trans (h.val_dvd hi)
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right x (y/2^i))).mpr
    (by rwa [Nat.add_sub_cancel_left]) |>.symm

def phase (p t i : ℕ) : ℕ := if t = p then 1 else (2^i + t) % p

def atPrime (B p t c i a : ℕ) : Bool :=
  let v := phase p t i
  if v = 0 then decide (p ≤ B*2^i)
  else ((2^i*a*v % p)^(p/2))%p == c

def testSign (B p t c : ℕ) (r : List ℕ) : Bool :=
  (List.range r.length).all fun i => atPrime B p t c i (r[i]?.getD 0)

def testParam (B p t : ℕ) (r : List ℕ) : Bool :=
  testSign B p t 1 r || testSign B p t (p-1) r

def forced (B p j : ℕ) (r : List ℕ) : Bool :=
  testParam B p ((p-2^j%p)%p) r

def localOK (B p : ℕ) (r : List ℕ) : Bool :=
  (List.range (p+1)).any (fun t => testParam B p t r)

private theorem digit_good (h : Parts B w J x y s) (hi : i ≤ J) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    atPrime B p t (a^(p/2)).val i (s i) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hk : 2*(p/2) = p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega
  rw [← h.eqn hi,Nat.cast_mul] at he
  unfold atPrime
  dsimp only
  split
  next hz =>
    rw [hz,Nat.cast_zero,zero_mul] at he
    have h2 : (↑((2:ℕ)^i) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hn (((Nat.dvd_prime prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp he).resolve_left h2)
    exact decide_eq_true (h.chain.bounds i hi p hp hd)
  next hv =>
    have hv' : (↑(phase p t i) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      have hl : phase p t i < p := by
        unfold phase
        split
        · exact hp.one_lt
        · exact Nat.mod_lt _ hp.pos
      exact fun hd => hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd)
    obtain ⟨z,hz⟩ := (h.fact i hi).2
    rw [← hz,Nat.cast_mul,Nat.cast_pow z] at he
    have hz' : (z : ZMod p) ≠ 0 := by
      intro heq
      apply mul_ne_zero hv' ha
      rw [← he,heq]; ring
    have key : (↑(2^i*s i*phase p t i % p) : ZMod p) * (↑z)^2 =
        (↑(phase p t i))^2 * a := by
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul]
      calc
        _ = (↑(phase p t i)) * ((↑((2:ℕ)^i)) * ((↑z)^2 * (↑(s i))) : ZMod p) := by ring
        _ = _ := by rw [he]; ring
    have hpow := congrArg (fun u : ZMod p => u^(p/2)) key
    rw [mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hz',mul_one,
      mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hv',one_mul] at hpow
    rw [beq_iff_eq,← ZMod.val_natCast p,Nat.cast_pow, hpow]

private theorem param_good (h : Parts B w J x y s) (hk : k ≤ J+1) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : ∀ i : ℕ, (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    testParam B p t (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have ht : testSign B p t (a^(p/2)).val (row s k) = true := by
    rw [testSign,List.all_eq_true]
    intro i hi
    rw [List.mem_range,row_len] at hi
    rw [row_get s hi]
    exact digit_good h (by omega) hp hn a ha (he i)
  have hs : (a^(p/2))^2 = 1 := by
    rw [← pow_mul,show p/2*2 = p-1 by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hv : (a^(p/2)).val = 1 ∨ (a^(p/2)).val = p-1 := by
    rcases sq_eq_one_iff.mp hs with e|e
    · exact .inl (by rw [e,ZMod.val_one])
    · right
      rw [e]
      cases p with
      | zero => exact False.elim (hp.ne_zero rfl)
      | succ p => exact ZMod.val_neg_one p
  rw [testParam,Bool.or_eq_true]
  rcases hv with hv|hv
  · left; rwa [hv] at ht
  · right; rwa [hv] at ht

theorem Parts.local_test (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) : localOK B p (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [localOK,List.any_eq_true]
  by_cases hx : (x : ZMod p) = 0
  · have hy : (y : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro hd
      exact hp.not_dvd_one (h.chain.cop.gcd_eq_one ▸
        Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx) hd)
    refine ⟨p,List.mem_range.mpr (Nat.lt_succ_self _),param_good h hk hp hn y hy ?_⟩
    intro i
    simp [phase,hx]
  · let t := ((y : ZMod p) / x).val
    have ht : t < p := ZMod.val_lt _
    refine ⟨t,List.mem_range.mpr (by omega),param_good h hk hp hn x hx ?_⟩
    intro i
    unfold phase
    rw [if_neg ht.ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      show (t : ZMod p) = (y : ZMod p)/x from ZMod.natCast_zmod_val _,
      add_mul,div_mul_cancel₀ _ hx]

theorem Parts.forced (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) (hj : j ≤ J) (hd : p ∣ x+y/2^j) :
    Sieve.forced B p j (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have he : (↑((2:ℕ)^j) : ZMod p) * (↑x) + ↑y = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← h.eqn hj, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right hd _
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx'
    rw [hx',mul_zero,zero_add] at he
    have ht := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx')
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    rw [h.chain.cop.gcd_eq_one] at ht
    exact hp.not_dvd_one ht
  apply param_good h hk hp hn x hx
  intro i
  unfold phase
  rw [if_neg (Nat.mod_lt _ hp.pos).ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,
      ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hp.pos).le,ZMod.natCast_self,
      ZMod.natCast_mod,Nat.cast_mul,add_mul]
  have hy : (y : ZMod p) = -((↑((2:ℕ)^j) : ZMod p)* ↑x) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact he)
  rw [hy,zero_sub,neg_mul]

end Sun303516.Sieve

end

-- SunProof.Enumerate
section

namespace Sun303516.Sieve
open Nat Finset

def products : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let rest := products ps
    rest ++ rest.map (fun z => p*z)

theorem products_complete (qs : List ℕ) (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ qs) :
    (∏ p ∈ S, p) ∈ products qs := by
  induction qs generalizing S with
  | nil =>
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem (fun p h => by simpa using hs p h)
    simp [he,products]
  | cons q qs ih =>
    rw [products,List.mem_append]
    by_cases hq : q ∈ S
    · right
      refine List.mem_map.mpr ⟨∏ p ∈ S.erase q, p, ih _ ?_, ?_⟩
      · intro p hp
        obtain ⟨hne,hp⟩ := Finset.mem_erase.mp hp
        exact (List.mem_cons.mp (hs p hp)).resolve_left hne
      · exact Finset.mul_prod_erase S (fun t : ℕ => t) hq
    · left
      refine ih S ?_
      intro p hp
      exact (List.mem_cons.mp (hs p hp)).resolve_left (fun he => hq (he ▸ hp))

def primes (b : ℕ) : List ℕ :=
  (List.range (b+1)).filter (fun p => decide (p.Prime ∧ p ≠ 2))

def same (w i : ℕ) (r : List ℕ) (a : ℕ) : Bool :=
  if i = 0 then true
  else (a % 2^min 3 (w-i)) == ((r[0]?.getD 0) % 2^min 3 (w-i))

def options (B w i : ℕ) (ps r : List ℕ) :=
  (products (ps.filter fun p => forced B p i r)).filter (same w i r)

variable {B w J x y i j n p : ℕ} {s : ℕ → ℕ}

theorem Parts.options (h : Parts B w J x y s) (hi : i ≤ J) (ps : List ℕ)
    (hps : ps = primes (B*2^i)) : s i ∈ Sieve.options B w i ps (row s i) := by
  rw [Sieve.options,List.mem_filter]
  constructor
  · have he := Nat.prod_primeFactors_of_squarefree (h.fact i hi).1
    rw [← he]
    refine products_complete _ _ ?_
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hd' := hd.trans (h.divisor hi)
    have hn : p ≠ 2 := by rintro rfl; exact (h.odd hi).not_two_dvd_nat hd'
    have hb := h.chain.bounds i hi p hpr hd'
    rw [List.mem_filter,hps,primes,List.mem_filter,List.mem_range]
    exact ⟨⟨by omega,decide_eq_true ⟨hpr, hn⟩⟩,h.forced (by omega) hpr hn hi hd'⟩
  · by_cases he : i = 0
    · simp [same,he]
    rw [same,if_neg he,beq_iff_eq,row_get _ (Nat.pos_of_ne_zero he)]
    have h₀ := h.residue (i:=0) (by omega)
    rw [Nat.sub_zero] at h₀
    have hle : min 3 (w-i) ≤ min 3 w := min_le_min le_rfl (Nat.sub_le _ _)
    exact (h.residue hi).trans (h₀.of_dvd (Nat.pow_dvd_pow 2 hle)).symm

def reject (B code : ℕ) (r : List ℕ) : Bool :=
  let p := code / 16
  let j := code % 16
  if p ≤ 2 then false
  else if ¬ p.Prime then false
  else if j = 15 then !(localOK B p r)
  else if j < r.length ∧ (r[j]?.getD 0) % p = 0 then !(forced B p j r)
  else false

theorem Parts.accepted (h : Parts B w J x y s) (hn : n ≤ J+1)
    (code : ℕ) : reject B code (row s n) = false := by
  unfold reject
  dsimp only
  generalize hp : code / 16 = p
  generalize hj : code % 16 = j
  split
  · rfl
  next hge =>
    split
    · rfl
    next hpr =>
      have hp' := not_not.mp hpr
      have h2 : p ≠ 2 := by omega
      split
      · rw [h.local_test hn hp' h2]; rfl
      · split
        next hj' =>
          rw [row_len] at hj'
          have hd := hj'.2
          rw [row_get s hj'.1] at hd
          have hdiv := dvd_trans (Nat.dvd_of_mod_eq_zero hd) (h.divisor (i:=j) (by omega))
          rw [h.forced hn hp' h2 (by omega : j ≤ J) hdiv]; rfl
        · rfl

def validate (B : ℕ) (r kept : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: others, code :: tail =>
    (if code = 0 then kept.contains a else reject B code (r ++ [a])) &&
      validate B r kept others tail

theorem validate_sound {r keep as hints : List ℕ} {a : ℕ}
    (hv : validate B r keep as hints = true)
    (ha : a ∈ as)
    (safe : ∀ code : ℕ, reject B code (r ++ [a]) = false) : a ∈ keep := by
  induction as generalizing hints with
  | nil => simp at ha
  | cons t ts ih =>
    cases hints with
    | nil => simp [validate] at hv
    | cons c cs =>
      rw [validate,Bool.and_eq_true] at hv
      rcases List.mem_cons.mp ha with h|h
      · subst t
        have hhead := hv.1
        split at hhead
        · exact List.contains_iff_mem.mp hhead
        · rw [safe] at hhead; contradiction
      · exact ih hv.2 h

structure Line where
  prefixRow : List ℕ
  kept : List ℕ
  hints : List ℕ

def inputs (lines : List Line) := lines.map Line.prefixRow
def outputs (lines : List Line) :=
  lines.flatMap fun L => L.kept.map fun a => L.prefixRow ++ [a]

def valid (B w i : ℕ) (ps : List ℕ) (lines : List Line) :=
  lines.all fun L => validate B L.prefixRow L.kept (options B w i ps L.prefixRow) L.hints

theorem advance {ps : List ℕ} {lines : List Line}
    (hp : ps = primes (B*2^i)) (hv : valid B w i ps lines = true)
    (h : Parts B w J x y s) (hi : i ≤ J)
    (hr : row s i ∈ inputs lines) : row s (i+1) ∈ outputs lines := by
  obtain ⟨L,hL,hrow⟩ := List.mem_map.mp hr
  have ht := List.all_eq_true.mp hv L hL
  rw [hrow] at ht
  have ha := validate_sound ht (h.options hi ps hp) (by
    intro c
    rw [← row_step]
    exact h.accepted (by omega) c)
  exact List.mem_flatMap.mpr ⟨L,hL,List.mem_map.mpr ⟨s i,ha,by rw [hrow,row_step]⟩⟩

theorem final_row (h : Parts B w J x y s) (hb : B ≤ 8) (hj : 4 ≤ J)
    (he : row s (J+1) = List.replicate (J+1) 1) : False := by
  have hy := h.chain.pos
  have hx := h.chain.odd.pos
  apply all_squares_impossible h.chain.cop (fun i => x+y/2^i) (by simp; omega)
    (h.odd (by omega)) (fun p hp hd => (h.chain.bounds _ (by omega) p hp hd).trans (by simpa))
    (fun i hi => h.eqn (by omega))
  intro i hi
  have hsi := row_get s (i:=i) (n:=J+1) (by omega)
  rw [he,List.getElem?_replicate] at hsi
  simp [show i < J+1 by omega] at hsi
  obtain ⟨z,hz⟩ := (h.fact i (by omega)).2
  rw [← hsi,mul_one] at hz
  exact ⟨z,hz.symm⟩

end Sun303516.Sieve

end

-- SunProof.Chain7
section

namespace Sun303516.Sieve.B7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps0 : List ℕ := [3,5,7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step0 : List Line := [
  ⟨[],[1,7,5,35,3,21,15,105],[0,0,0,0,0,0,0,0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes0 : ps0 = primes (7*2^0) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : valid 7 7 0 ps0 step0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps1 : List ℕ := [3,5,7,11,13]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step1 : List Line := [
  ⟨[1],[1,1001,65,385,33,273,2145,105],[0,0,0,0,0,0,0,0]⟩,
  ⟨[7],[143,55,39,15],[0,0,0,0]⟩,
  ⟨[5],[13,77,429,21],[0,0,0,0]⟩,
  ⟨[35],[11,3],[0,0]⟩,
  ⟨[3],[11,91,715,35],[0,0,0,0]⟩,
  ⟨[21],[13,5],[0,0]⟩,
  ⟨[15],[143,7],[0,0]⟩,
  ⟨[105],[1],[0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes1 : ps1 = primes (7*2^1) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : valid 7 7 1 ps1 step1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue1 : outputs step0 = inputs step1 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps2 : List ℕ := [3,5,7,11,13,17,19,23]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step2 : List Line := [
  ⟨[1,1],[1,3289,897,33],[0,0,0,0]⟩,
  ⟨[1,1001],[],[209,177]⟩,
  ⟨[1,65],[57],[209,209,0,81]⟩,
  ⟨[1,385],[],[113,177]⟩,
  ⟨[1,33],[1],[0,49]⟩,
  ⟨[1,273],[],[209]⟩,
  ⟨[1,2145],[2737],[209,209,177,0]⟩,
  ⟨[1,105],[96577],[113,49,113,0]⟩,
  ⟨[7,143],[],[177,209]⟩,
  ⟨[7,55],[],[]⟩,
  ⟨[7,39],[55],[0]⟩,
  ⟨[7,15],[391],[112,0,112,49]⟩,
  ⟨[5,13],[],[]⟩,
  ⟨[5,77],[],[]⟩,
  ⟨[5,429],[],[]⟩,
  ⟨[5,21],[221],[80,49,80,0]⟩,
  ⟨[35,11],[],[80,112]⟩,
  ⟨[35,3],[323],[112,0,112,49]⟩,
  ⟨[3,11],[3,1995],[177,177,0,0]⟩,
  ⟨[3,91],[11],[0,209]⟩,
  ⟨[3,715],[8211],[209,209,177,0]⟩,
  ⟨[3,35],[51,289731],[113,81,113,81,113,0,113,0]⟩,
  ⟨[21,13],[165],[112,0]⟩,
  ⟨[21,5],[1173,12597],[112,81,112,81,112,0,112,0]⟩,
  ⟨[15,143],[23],[0,80,209,80]⟩,
  ⟨[15,7],[22287,663],[113,80,113,80,80,0,80,0]⟩,
  ⟨[105,1],[969,15249],[112,80,112,80,112,0,112,0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes2 : ps2 = primes (7*2^2) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : valid 7 7 2 ps2 step2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue2 : outputs step1 = inputs step2 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps3 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step3 : List Line := [
  ⟨[1,1,1],[1,5217],[0,0]⟩,
  ⟨[1,1,3289],[],[370,370]⟩,
  ⟨[1,1,897],[],[370,370,370,370]⟩,
  ⟨[1,1,33],[1,11137],[0,0,50,50]⟩,
  ⟨[1,65,57],[],[81,209]⟩,
  ⟨[1,33,1],[57,111777,1113,777],[177,177,177,177,0,0,0,0]⟩,
  ⟨[1,2145,2737],[],[177,81,81,177]⟩,
  ⟨[1,105,96577],[],[81,113,113,306]⟩,
  ⟨[7,39,55],[7],[209,209,0,178]⟩,
  ⟨[7,15,391],[399],[274,81,81,0]⟩,
  ⟨[5,21,221],[],[113]⟩,
  ⟨[35,3,323],[274659],[306,274,80,80,80,80,306,0]⟩,
  ⟨[3,11,3],[37259,371],[48,0,0,48]⟩,
  ⟨[3,11,1995],[],[48,177,306,48]⟩,
  ⟨[3,91,11],[],[113,113]⟩,
  ⟨[3,715,8211],[],[81,177]⟩,
  ⟨[3,35,51],[],[48,113,113,48]⟩,
  ⟨[3,35,289731],[],[113,48]⟩,
  ⟨[21,13,165],[],[]⟩,
  ⟨[21,5,1173],[],[48,48]⟩,
  ⟨[21,5,12597],[6293],[81,0]⟩,
  ⟨[15,143,23],[],[48,80]⟩,
  ⟨[15,7,22287],[],[113]⟩,
  ⟨[15,7,663],[],[113]⟩,
  ⟨[105,1,969],[],[80,80,306,48]⟩,
  ⟨[105,1,15249],[],[80,80]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes3 : ps3 = primes (7*2^3) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : valid 7 7 3 ps3 step3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue3 : outputs step2 = inputs step3 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps4 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step4 : List Line := [
  ⟨[1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,5217],[23305],[755,51,51,755,755,287,0,755]⟩,
  ⟨[1,1,33,1],[],[178,95]⟩,
  ⟨[1,1,33,11137],[6969],[178,691,691,178,0,178,178,95]⟩,
  ⟨[1,33,1,57],[],[177,177]⟩,
  ⟨[1,33,1,111777],[],[177,49]⟩,
  ⟨[1,33,1,1113],[252601],[177,177,49,0]⟩,
  ⟨[1,33,1,777],[],[177]⟩,
  ⟨[7,39,55,7],[],[112]⟩,
  ⟨[7,15,391,399],[3320503,54223],[81,112,112,81,81,112,112,81,112,370,49,112,112,49,0,112,112,49,370,112,112,0,49,112,81,112,112,81,81,112,112,81]⟩,
  ⟨[35,3,323,274659],[7811,42357704051,13362629195,618995],[112,49,112,659,0,112,49,112,112,49,112,306,306,112,49,112,306,112,49,112,112,49,112,306,659,112,49,112,112,49,112,467,467,112,49,112,112,49,112,659,306,112,49,112,112,49,112,306,112,49,112,306,306,112,49,112,112,49,112,0,659,112,49,112,49,112,659,112,112,467,112,49,49,112,306,112,112,306,112,49,112,306,112,49,49,112,306,112,112,659,112,49,49,112,0,112,112,0,112,49,49,112,659,112,112,306,112,49,49,112,306,112,49,112,306,112,112,306,112,49,49,112,467,112,112,659,112,49]⟩,
  ⟨[3,11,3,37259],[],[177,595]⟩,
  ⟨[3,11,3,371],[757803],[115,115,177,177,177,177,287,0]⟩,
  ⟨[21,5,12597,6293],[],[274,112]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes4 : ps4 = primes (7*2^4) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : valid 7 7 4 ps4 step4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue4 : outputs step3 = inputs step4 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps5 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step5 : List Line := [
  ⟨[1,1,1,1,1],[1],[0,191]⟩,
  ⟨[1,1,1,5217,23305],[],[755,595,755,1268]⟩,
  ⟨[1,1,33,11137,6969],[],[178,178]⟩,
  ⟨[1,33,1,1113,252601],[],[177]⟩,
  ⟨[7,15,391,399,3320503],[],[370,112,112,370,370,112,112,370]⟩,
  ⟨[7,15,391,399,54223],[],[370,112,112,370,370,112,112,370]⟩,
  ⟨[35,3,323,274659,7811],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[35,3,323,274659,42357704051],[],[112,112,112,112,467,80,659,80,112,112,112,112,80,1716,80,659]⟩,
  ⟨[35,3,323,274659,13362629195],[],[112,112,112,112,467,659,306,306,112,112,112,112,80,80,80,80]⟩,
  ⟨[35,3,323,274659,618995],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[3,11,3,371,757803],[],[]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes5 : ps5 = primes (7*2^5) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : valid 7 7 5 ps5 step5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue5 : outputs step4 = inputs step5 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last : outputs step5 = [List.replicate (5+1) 1] := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem exclusion : NoChain 7 7 5 := by
  intro x y H
  obtain ⟨s,h⟩ := Sieve.split H (by decide)
  have h0 : row s 0 ∈ inputs step0 := by simp [row,inputs,step0]
  have h1 := advance primes0 check0 h (by decide) h0
  rw [glue1] at h1
  have h2 := advance primes1 check1 h (by decide) h1
  rw [glue2] at h2
  have h3 := advance primes2 check2 h (by decide) h2
  rw [glue3] at h3
  have h4 := advance primes3 check3 h (by decide) h3
  rw [glue4] at h4
  have h5 := advance primes4 check4 h (by decide) h4
  rw [glue5] at h5
  have h6 := advance primes5 check5 h (by decide) h5
  rw [last,List.mem_singleton] at h6
  exact final_row h (by decide) (by decide) h6

end Sun303516.Sieve.B7

end

-- SunProof.Chain8
section

namespace Sun303516.Sieve.B8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps0 : List ℕ := [3,5,7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step0 : List Line := [
  ⟨[],[1,7,5,35,3,21,15,105],[0,0,0,0,0,0,0,0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes0 : ps0 = primes (8*2^0) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : valid 8 9 0 ps0 step0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps1 : List ℕ := [3,5,7,11,13]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step1 : List Line := [
  ⟨[1],[1,1001,65,385,33,273,2145,105],[0,0,0,0,0,0,0,0]⟩,
  ⟨[7],[143,55,39,15],[0,0,0,0]⟩,
  ⟨[5],[13,77,429,21],[0,0,0,0]⟩,
  ⟨[35],[11,3],[0,0]⟩,
  ⟨[3],[11,91,715,35],[0,0,0,0]⟩,
  ⟨[21],[13,5],[0,0]⟩,
  ⟨[15],[143,7],[0,0]⟩,
  ⟨[105],[1],[0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes1 : ps1 = primes (8*2^1) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : valid 8 9 1 ps1 step1 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue1 : outputs step0 = inputs step1 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps2 : List ℕ := [3,5,7,11,13,17,19,23,29,31]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step2 : List Line := [
  ⟨[1,1],[1,3289,897,33],[0,0,0,0]⟩,
  ⟨[1,1001],[12673],[209,0,209,177]⟩,
  ⟨[1,65],[57],[209,209,0,81]⟩,
  ⟨[1,385],[],[113,177,177,81]⟩,
  ⟨[1,33],[1],[0,49]⟩,
  ⟨[1,273],[145],[209,0]⟩,
  ⟨[1,2145],[2737],[209,49,209,177,209,177,209,0]⟩,
  ⟨[1,105],[12673,290377,7657,96577],[113,49,113,0,49,113,0,113,49,113,0,113,113,49,113,0]⟩,
  ⟨[7,143],[],[177,112,112,209]⟩,
  ⟨[7,55],[],[112,81,112,177]⟩,
  ⟨[7,39],[55],[112,0]⟩,
  ⟨[7,15],[31,391,8671,198679],[0,112,49,112,112,0,112,49,112,0,112,49,0,112,49,112]⟩,
  ⟨[5,13],[10013],[80,0,209,80]⟩,
  ⟨[5,77],[93],[80,113,0,80]⟩,
  ⟨[5,429],[],[]⟩,
  ⟨[5,21],[29,351509,9269,221],[0,80,49,80,80,0,80,49,80,0,80,49,0,80,49,80]⟩,
  ⟨[35,11],[899],[0,112,80,112]⟩,
  ⟨[35,3],[13547,323,7163,86822723],[112,49,112,0,49,112,0,112,49,112,0,112,112,49,112,0]⟩,
  ⟨[3,11],[3,1995],[177,177,0,0]⟩,
  ⟨[3,91],[11,435],[0,209,209,0]⟩,
  ⟨[3,715],[2139,8211],[209,0,209,177,209,177,209,0]⟩,
  ⟨[3,35],[2139,38019,51,871131,1131,22971,13708851,289731],[113,81,113,81,81,113,81,113,81,113,81,113,113,81,113,81,113,0,113,0,0,113,0,113,0,113,0,113,113,0,113,0]⟩,
  ⟨[21,13],[29,165],[0,112,112,0]⟩,
  ⟨[21,5],[93,1653,1173,20036013,26013,528333,596037,12597],[81,112,81,112,112,81,112,81,112,81,112,81,81,112,81,112,0,112,0,112,112,0,112,0,112,0,112,0,0,112,0,112]⟩,
  ⟨[15,143],[23,84847],[80,0,209,80,209,80,80,0]⟩,
  ⟨[15,7],[87,1767,1054527,22287,27807,494247,663,11324703],[80,113,80,113,113,80,113,80,113,80,113,80,80,113,80,113,0,80,0,80,80,0,80,0,80,0,80,0,0,80,0,80]⟩,
  ⟨[105,1],[2001,40641,45849,969,1209,21489,15249,260468169],[112,80,112,80,80,112,80,112,80,112,80,112,112,80,112,80,112,0,112,0,0,112,0,112,0,112,0,112,112,0,112,0]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes2 : ps2 = primes (8*2^2) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : valid 8 9 2 ps2 step2 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue2 : outputs step1 = inputs step2 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps3 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step3 : List Line := [
  ⟨[1,1,1],[1,102601,177,5217],[0,0,0,0]⟩,
  ⟨[1,1,3289],[],[370,370]⟩,
  ⟨[1,1,897],[102601,469345],[370,50,0,370,50,370,370,0]⟩,
  ⟨[1,1,33],[1,11137],[0,0,50,50]⟩,
  ⟨[1,1001,12673],[],[177]⟩,
  ⟨[1,65,57],[],[81,209]⟩,
  ⟨[1,33,1],[57,111777,1113,777],[177,177,177,177,0,0,0,0]⟩,
  ⟨[1,273,145],[1,4209],[0,0]⟩,
  ⟨[1,2145,2737],[],[177,209,209,81,81,209,209,177]⟩,
  ⟨[1,105,12673],[],[81]⟩,
  ⟨[1,105,290377],[],[81,113,113,466]⟩,
  ⟨[1,105,7657],[],[81,113,498,113]⟩,
  ⟨[1,105,96577],[],[81,113,113,81,370,113,113,306]⟩,
  ⟨[7,39,55],[7],[209,209,0,178]⟩,
  ⟨[7,15,31],[231,9471],[81,81,0,0]⟩,
  ⟨[7,15,391],[39711,399],[274,274,81,81,81,81,0,0]⟩,
  ⟨[7,15,8671],[399,231],[466,370,210,466,210,466,466,370,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,81,466,370,0,466,0,466,466,370]⟩,
  ⟨[7,15,198679],[],[81,498]⟩,
  ⟨[5,13,10013],[],[80,209]⟩,
  ⟨[5,77,93],[31349],[113,177,0,177]⟩,
  ⟨[5,21,29],[10797,82533],[80,80,80,80,0,113,113,0]⟩,
  ⟨[5,21,351509],[],[]⟩,
  ⟨[5,21,9269],[],[]⟩,
  ⟨[5,21,221],[],[80,113]⟩,
  ⟨[35,11,899],[],[177,498,80,80,498,177,80,80]⟩,
  ⟨[35,3,13547],[35931],[370,306,80,80,80,80,370,0]⟩,
  ⟨[35,3,323],[35931,274659],[274,306,306,274,80,80,80,80,80,80,80,80,0,306,306,0]⟩,
  ⟨[35,3,7163],[],[80,306]⟩,
  ⟨[35,3,86822723],[],[498,498,80,80,80,80,498,498]⟩,
  ⟨[3,11,3],[37259,371],[48,0,0,48]⟩,
  ⟨[3,11,1995],[1403],[0,48,177,48,306,48,177,48]⟩,
  ⟨[3,91,11],[],[113,48,48,113]⟩,
  ⟨[3,91,435],[],[48]⟩,
  ⟨[3,715,2139],[],[48]⟩,
  ⟨[3,715,8211],[],[81,209,209,177]⟩,
  ⟨[3,35,2139],[],[498]⟩,
  ⟨[3,35,38019],[],[]⟩,
  ⟨[3,35,51],[59,505571],[0,48,48,113,113,48,48,0]⟩,
  ⟨[3,35,871131],[],[113,48]⟩,
  ⟨[3,35,1131],[],[48,48]⟩,
  ⟨[3,35,22971],[],[498,48]⟩,
  ⟨[3,35,13708851],[],[113,48]⟩,
  ⟨[3,35,289731],[],[370,48,113,48]⟩,
  ⟨[21,13,29],[301],[48,209,0,48]⟩,
  ⟨[21,13,165],[],[]⟩,
  ⟨[21,5,93],[77],[0,48]⟩,
  ⟨[21,5,1653],[77],[466,48,0,48]⟩,
  ⟨[21,5,1173],[],[48,48,48,48]⟩,
  ⟨[21,5,20036013],[],[48,498]⟩,
  ⟨[21,5,26013],[77],[48,81,81,48,48,81,81,48,466,48,48,466,0,48,48,370]⟩,
  ⟨[21,5,528333],[77],[48,81,81,48,0,48,48,370]⟩,
  ⟨[21,5,596037],[],[498]⟩,
  ⟨[21,5,12597],[6293],[81,0]⟩,
  ⟨[15,143,23],[],[48,80,80,48]⟩,
  ⟨[15,143,84847],[],[80,48]⟩,
  ⟨[15,7,87],[27511],[48,113,48,0]⟩,
  ⟨[15,7,1767],[],[48,498,498,48]⟩,
  ⟨[15,7,1054527],[],[]⟩,
  ⟨[15,7,22287],[],[113]⟩,
  ⟨[15,7,27807],[],[]⟩,
  ⟨[15,7,494247],[],[]⟩,
  ⟨[15,7,663],[],[113]⟩,
  ⟨[15,7,11324703],[],[48]⟩,
  ⟨[105,1,2001],[217],[80,0]⟩,
  ⟨[105,1,40641],[11977],[80,80,48,0]⟩,
  ⟨[105,1,45849],[],[80,80,80,80]⟩,
  ⟨[105,1,969],[11977],[80,80,80,80,0,48,306,48]⟩,
  ⟨[105,1,1209],[],[80,80]⟩,
  ⟨[105,1,21489],[],[80,306]⟩,
  ⟨[105,1,15249],[192577],[80,80,80,80,48,370,48,0]⟩,
  ⟨[105,1,260468169],[],[80,80,48,498]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes3 : ps3 = primes (8*2^3) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : valid 8 9 3 ps3 step3 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue3 : outputs step2 = inputs step3 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps4 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step4 : List Line := [
  ⟨[1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,102601],[],[755,595,947,947]⟩,
  ⟨[1,1,1,177],[1],[0,51]⟩,
  ⟨[1,1,1,5217],[23305],[755,51,51,755,755,287,0,755]⟩,
  ⟨[1,1,897,102601],[],[370,370]⟩,
  ⟨[1,1,897,469345],[],[370,370]⟩,
  ⟨[1,1,33,1],[],[178,178,95,287]⟩,
  ⟨[1,1,33,11137],[6969],[178,178,691,115,691,115,178,178,0,691,178,178,178,178,95,691]⟩,
  ⟨[1,33,1,57],[],[177,177]⟩,
  ⟨[1,33,1,111777],[],[177,49]⟩,
  ⟨[1,33,1,1113],[252601],[177,177,49,0]⟩,
  ⟨[1,33,1,777],[],[177]⟩,
  ⟨[1,273,145,1],[1],[0]⟩,
  ⟨[1,273,145,4209],[1],[0]⟩,
  ⟨[7,39,55,7],[],[112]⟩,
  ⟨[7,15,31,231],[4183,111343],[112,49,112,0,49,112,0,112]⟩,
  ⟨[7,15,31,9471],[16315303],[112,81,81,112,112,49,659,112,49,112,112,0,81,112,112,81]⟩,
  ⟨[7,15,391,39711],[4687],[112,370,0,112,979,112,112,370,81,112,112,81,112,81,81,112]⟩,
  ⟨[7,15,391,399],[3320503,54223],[81,112,112,81,81,112,112,81,112,370,49,112,112,49,0,112,112,49,370,112,112,0,49,112,81,112,112,81,81,112,112,81]⟩,
  ⟨[7,15,8671,399],[],[466,81,81,466,112,112,112,112,112,112,112,112,81,49,49,81,112,112,112,112,49,81,81,49,81,466,466,81,112,112,112,112]⟩,
  ⟨[7,15,8671,231],[],[81,112,112,49,112,370,81,112,112,466,81,112,81,112,112,49]⟩,
  ⟨[5,77,93,31349],[],[177,177,498,498,177,177,287,467]⟩,
  ⟨[5,21,29,10797],[8549],[0,49,979,49,383,49,979,49]⟩,
  ⟨[5,21,29,82533],[334589,259541,474112613,367769597,413,3667853,585221,5197347701,739565,6568076765,88205,783348605,29358511805,22773425045,3501473885,2716096565],[49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0,49,49,49,49,659,659,979,979,49,49,49,49,979,979,0,0]⟩,
  ⟨[35,3,13547,35931],[635],[112,112,370,49,49,370,112,112,0,49,112,112,112,112,49,947]⟩,
  ⟨[35,3,323,35931],[260147,24760067,395,37595],[112,112,306,49,49,306,112,112,49,306,112,112,112,112,306,49,49,947,112,112,112,112,0,49,112,112,0,49,49,947,112,112,112,112,49,947,0,49,112,112,0,49,112,112,112,112,49,947,306,49,112,112,112,112,49,306,112,112,49,306,306,49,112,112]⟩,
  ⟨[35,3,323,274659],[7811,42357704051,13362629195,618995],[112,49,112,659,0,112,49,112,112,49,112,306,306,112,49,112,306,112,49,112,112,49,112,306,659,112,49,112,112,49,112,467,467,112,49,112,112,49,112,659,306,112,49,112,112,49,112,306,112,49,112,306,306,112,49,112,112,49,112,0,659,112,49,112,49,112,659,112,112,467,112,49,49,112,306,112,112,306,112,49,112,306,112,49,49,112,306,112,112,659,112,49,49,112,0,112,112,0,112,49,49,112,659,112,112,306,112,49,49,112,306,112,49,112,306,112,112,306,112,49,49,112,467,112,112,659,112,49]⟩,
  ⟨[3,11,3,37259],[],[177,595]⟩,
  ⟨[3,11,3,371],[757803],[115,115,177,177,177,177,287,0]⟩,
  ⟨[3,11,1995,1403],[123],[979,306,177,177,177,177,0,306]⟩,
  ⟨[3,35,51,59],[107,1172827,29267,25123,24747,21243,6069147,66523920267],[0,81,81,0,81,191,191,81,81,0,0,81,191,81,81,191,191,81,81,191,81,0,0,81,81,191,191,81,0,81,81,0]⟩,
  ⟨[3,35,51,505571],[107],[0,81,659,81]⟩,
  ⟨[21,13,29,301],[],[112,112]⟩,
  ⟨[21,5,93,77],[27501,12549,69,334029],[112,0,112,0,0,112,0,112]⟩,
  ⟨[21,5,1653,77],[],[112,81]⟩,
  ⟨[21,5,26013,77],[15573309],[466,112,112,81,112,81,370,112,112,81,466,112,210,112,112,81,81,112,112,466,112,370,81,112,112,466,81,112,81,112,112,0]⟩,
  ⟨[21,5,528333,77],[6901],[0,112,112,370,112,81,81,112]⟩,
  ⟨[21,5,12597,6293],[],[274,112,274,112]⟩,
  ⟨[15,7,87,27511],[327,2904087,1003767,778623,39,346359,1422337839,1103308791,1239,11003559,12980919,10069311,1755663,15592043103,1548183,1200927,2218695,19704230295,1956495,1517655,264615,2350045815,2772353415,2150517135,2415,21447615,88075535415,68320275135,3422055,30391270455,10504421655,8148289695],[466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,466,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,659,659,979,979,979,979,659,659,979,979,0,0,0,0,979,979,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0,979,979,659,659,659,659,979,979,0,0,979,979,979,979,0,0]⟩,
  ⟨[105,1,2001,217],[113,74835041,16535177,1589568401,53449,35396974393,4229929,406633777,505,32785,73896145,696385,238865,15507305,18903665,178145,249,23937,5289,3502677273,117777,11322201,1353,896033721,14209185,133905,301816785,19594184745,6720944505,63337065,77208945,5012465865],[466,0,466,0,112,112,112,112,112,112,112,112,466,0,466,0,112,112,112,112,466,0,466,0,466,0,466,0,112,112,112,112,0,466,0,466,112,112,112,112,112,112,112,112,0,466,0,466,112,112,112,112,0,466,0,466,0,466,0,466,112,112,112,112,0,466,0,466,112,112,112,112,112,112,112,112,0,466,0,466,112,112,112,112,0,466,0,466,0,466,0,466,112,112,112,112,466,0,466,0,112,112,112,112,112,112,112,112,466,0,466,0,112,112,112,112,466,0,466,0,466,0,466,0,112,112,112,112]⟩,
  ⟨[105,1,40641,11977],[14673,1905],[370,306,112,112,112,112,306,370,112,112,306,370,370,306,112,112,112,112,370,947,0,370,112,112,0,370,112,112,112,112,370,947]⟩,
  ⟨[105,1,969,11977],[189564393,10613765577,780441,74280201,1185,112785,394038345,22062321705],[274,306,112,112,112,112,306,274,112,112,306,274,274,306,112,112,112,112,274,306,306,274,112,112,306,274,112,112,112,112,274,306,274,306,112,112,112,112,306,274,112,112,306,274,274,306,112,112,112,112,274,306,306,274,112,112,306,274,112,112,112,112,274,306,112,112,306,0,947,306,112,112,947,306,112,112,112,112,306,0,306,947,112,112,112,112,0,306,112,112,0,306,306,947,112,112,112,112,306,947,0,306,112,112,0,306,112,112,112,112,306,947,306,0,112,112,112,112,947,306,112,112,947,306,306,0,112,112]⟩,
  ⟨[105,1,15249,192577],[10033,37682297],[370,979,0,370,112,112,112,112,112,112,112,112,0,370,370,979,112,112,112,112,659,370,370,979,370,979,659,370,112,112,112,112,112,112,112,112,370,274,274,370,274,370,370,274,112,112,112,112,274,370,370,274,112,112,112,112,112,112,112,112,370,274,274,370]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes4 : ps4 = primes (8*2^4) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : valid 8 9 4 ps4 step4 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue4 : outputs step3 = inputs step4 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps5 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step5 : List Line := [
  ⟨[1,1,1,1,1],[1],[0,95]⟩,
  ⟨[1,1,1,177,1],[],[947]⟩,
  ⟨[1,1,1,5217,23305],[],[755,755]⟩,
  ⟨[1,1,33,11137,6969],[],[178]⟩,
  ⟨[1,33,1,1113,252601],[],[177,851]⟩,
  ⟨[1,273,145,1,1],[33],[209,113,0,209]⟩,
  ⟨[1,273,145,4209,1],[],[209,466,209,191]⟩,
  ⟨[7,15,31,231,4183],[623752692855,15785535,2941935,75749474055,4526535,28789602855,9945122655,48355529440335],[112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,179,112,179,112,179,112,179,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,179,112,179,112,179,112,179,112,179,112,179,112,179,112,179,112,112,179,112,179,112,179,112,179,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,498,112,498,112,498,112,498,112,498,112,498,112,498,112,498,112,112,498,112,498,112,498,112,498,112,319,112,1428,112,1428,112,0,1428,112,0,112,319,112,1428,112,1428,112,319,112,0,112,1428,112,112,0,112,1428,112,1428,112,319,112,0,112,1428,112,1428,112,319,1428,112,319,112,0,112,1428,112,1428,112,0,112,319,112,1428,112,112,319,112,1428,112,1428,112,0]⟩,
  ⟨[7,15,31,231,111343],[],[498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,179,112,112,179,112,179,179,112,112,179,179,112,179,112,112,179,112,179,179,112,179,112,112,179,179,112,112,179,112,179,179,112,179,112,112,179,112,179,179,112,112,179,179,112,179,112,112,179,112,179,179,112,179,112,112,179,179,112,112,179,112,179,179,112,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,498,498,112,498,112,112,498,498,112,112,498,112,498,498,112,498,112,112,498,112,498,498,112,112,498,498,112,498,112,112,498,112,756,1652,112,1652,112,112,319,223,112,112,1652,112,1652,756,112,479,112,112,1652,112,1652,756,112,112,756,1652,112,1652,112,112,223,112,1652,756,112,319,112,112,1652,1652,112,112,223,112,756,1652,112,1652,112,112,479,112,756,1652,112,112,1652,756,112,223,112,112,1652]⟩,
  ⟨[7,15,31,9471,16315303],[],[498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,498,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,659,1652,1652,659,1652,659,659,1652,1652,659,659,1652,659,1652,1652,659,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112,112]⟩,
  ⟨[7,15,391,39711,4687],[],[370,370,112,112]⟩,
  ⟨[7,15,391,399,3320503],[],[370,112,112,370]⟩,
  ⟨[7,15,391,399,54223],[],[370,112,112,370]⟩,
  ⟨[5,21,29,10797,8549],[],[]⟩,
  ⟨[5,21,29,82533,334589],[],[80,659]⟩,
  ⟨[5,21,29,82533,259541],[],[979,80,979,80,80,659,80,659]⟩,
  ⟨[5,21,29,82533,474112613],[],[80]⟩,
  ⟨[5,21,29,82533,367769597],[],[979,80]⟩,
  ⟨[5,21,29,82533,413],[],[]⟩,
  ⟨[5,21,29,82533,3667853],[],[979,113,979,113]⟩,
  ⟨[5,21,29,82533,585221],[],[80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,5197347701],[],[979,113,80,80,113,659,80,80,80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,739565],[],[80,659]⟩,
  ⟨[5,21,29,82533,6568076765],[],[979,80,80,659]⟩,
  ⟨[5,21,29,82533,88205],[],[80]⟩,
  ⟨[5,21,29,82533,783348605],[],[979,979,80,80]⟩,
  ⟨[5,21,29,82533,29358511805],[],[]⟩,
  ⟨[5,21,29,82533,22773425045],[],[979,113]⟩,
  ⟨[5,21,29,82533,3501473885],[],[80,80,659,113,80,80,113,979]⟩,
  ⟨[5,21,29,82533,2716096565],[],[979,113,80,80,979,113,80,80,113,659,80,80,113,659,80,80,80,80,659,113,80,80,659,113,80,80,113,979,80,80,113,979]⟩,
  ⟨[35,3,13547,35931,635],[],[112,112]⟩,
  ⟨[35,3,323,35931,260147],[],[306,80,467,80,467,80,306,80,112,112,112,112,112,112,112,112]⟩,
  ⟨[35,3,323,35931,24760067],[],[112,80]⟩,
  ⟨[35,3,323,35931,395],[],[80,80,112,112]⟩,
  ⟨[35,3,323,35931,37595],[],[80,947,306,80,112,112,112,112,467,80,80,306,112,112,112,112,112,112,112,112,80,1652,306,80,112,112,112,112,947,80,80,306]⟩,
  ⟨[35,3,323,274659,7811],[],[112,112,112,112]⟩,
  ⟨[35,3,323,274659,42357704051],[],[112,112,467,80,112,112,80,659]⟩,
  ⟨[35,3,323,274659,13362629195],[],[112,112,467,306,112,112,80,80]⟩,
  ⟨[35,3,323,274659,618995],[],[112,112,112,112]⟩,
  ⟨[3,11,3,371,757803],[],[]⟩,
  ⟨[3,11,1995,1403,123],[],[306,48,48,306,48,177,177,48]⟩,
  ⟨[3,35,51,59,107],[],[]⟩,
  ⟨[3,35,51,59,1172827],[],[113,48]⟩,
  ⟨[3,35,51,59,29267],[],[113]⟩,
  ⟨[3,35,51,59,25123],[],[]⟩,
  ⟨[3,35,51,59,24747],[],[]⟩,
  ⟨[3,35,51,59,21243],[],[113,48]⟩,
  ⟨[3,35,51,59,6069147],[],[113,113,48,48]⟩,
  ⟨[3,35,51,59,66523920267],[],[]⟩,
  ⟨[3,35,51,505571,107],[],[947,48]⟩,
  ⟨[21,5,93,77,27501],[],[498,112,48,112,112,48,112,498,498,112,48,112,112,48,112,498,112,48,112,498,498,112,48,112,112,48,112,498,498,112,48,112,112,223,112,48,48,112,479,112,112,1652,112,48,48,112,1652,112,48,112,479,112,112,223,112,48,48,112,1652,112,112,1652,112,48]⟩,
  ⟨[21,5,93,77,12549],[207917564285,980645,9596534285,16118509813445],[112,498,112,48,112,48,112,498,498,112,48,112,48,112,498,112,48,112,498,112,498,112,48,112,112,48,112,498,112,498,112,48,112,48,112,498,112,498,112,48,48,112,498,112,498,112,48,112,498,112,48,112,48,112,498,112,112,498,112,48,112,48,112,498,112,319,112,48,112,48,112,0,1428,112,48,112,48,112,1428,112,48,112,319,112,0,112,48,112,112,48,112,1428,112,1428,112,48,112,48,112,1428,112,1428,112,48,48,112,319,112,0,112,48,112,1428,112,48,112,48,112,1428,112,112,319,112,48,112,48,112,0]⟩,
  ⟨[21,5,93,77,69],[],[112,48,498,112,112,48,498,112,112,287,48,112,112,287,48,112]⟩,
  ⟨[21,5,93,77,334029],[],[112,498,498,112,48,112,112,48,498,112,112,498,112,48,48,112,498,112,112,498,112,48,48,112,112,498,498,112,48,112,112,48,112,498,498,112,48,112,112,48,498,112,112,498,112,48,48,112,498,112,112,498,112,48,48,112,112,498,498,112,48,112,112,48,112,756,1652,112,48,112,112,48,223,112,112,1652,112,48,48,112,479,112,112,1652,112,48,48,112,112,756,1652,112,48,112,112,48,112,1652,756,112,48,112,112,48,1652,112,112,223,112,48,48,112,1652,112,112,479,112,48,48,112,112,1652,756,112,48,112,112,48]⟩,
  ⟨[21,5,26013,77,15573309],[],[112,112,112,112]⟩,
  ⟨[21,5,528333,77,6901],[],[498,48,112,112]⟩,
  ⟨[15,7,87,27511,327],[],[]⟩,
  ⟨[15,7,87,27511,2904087],[],[]⟩,
  ⟨[15,7,87,27511,1003767],[],[80,659]⟩,
  ⟨[15,7,87,27511,778623],[],[80,659,80,48]⟩,
  ⟨[15,7,87,27511,39],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,346359],[],[80,80,659,113,80,80,48,48,80,80,48,48,80,80,113,979]⟩,
  ⟨[15,7,87,27511,1422337839],[],[80]⟩,
  ⟨[15,7,87,27511,1103308791],[],[80]⟩,
  ⟨[15,7,87,27511,1239],[],[]⟩,
  ⟨[15,7,87,27511,11003559],[],[]⟩,
  ⟨[15,7,87,27511,12980919],[],[80,659]⟩,
  ⟨[15,7,87,27511,10069311],[],[80,659]⟩,
  ⟨[15,7,87,27511,1755663],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,15592043103],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,1548183],[],[80]⟩,
  ⟨[15,7,87,27511,1200927],[],[80,80]⟩,
  ⟨[15,7,87,27511,2218695],[],[80,659]⟩,
  ⟨[15,7,87,27511,19704230295],[],[80,659]⟩,
  ⟨[15,7,87,27511,1956495],[],[]⟩,
  ⟨[15,7,87,27511,1517655],[],[]⟩,
  ⟨[15,7,87,27511,264615],[],[80]⟩,
  ⟨[15,7,87,27511,2350045815],[],[80,80]⟩,
  ⟨[15,7,87,27511,2772353415],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,2150517135],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,2415],[],[80,659]⟩,
  ⟨[15,7,87,27511,21447615],[],[80,659,80,48]⟩,
  ⟨[15,7,87,27511,88075535415],[],[]⟩,
  ⟨[15,7,87,27511,68320275135],[],[]⟩,
  ⟨[15,7,87,27511,3422055],[],[80]⟩,
  ⟨[15,7,87,27511,30391270455],[],[80]⟩,
  ⟨[15,7,87,27511,10504421655],[],[80,80,659,113,80,80,48,48]⟩,
  ⟨[15,7,87,27511,8148289695],[],[80,80,659,113,80,80,48,48,80,80,48,48,80,80,113,979]⟩,
  ⟨[105,1,2001,217,113],[],[112,466]⟩,
  ⟨[105,1,2001,217,74835041],[],[112]⟩,
  ⟨[105,1,2001,217,16535177],[],[112,48]⟩,
  ⟨[105,1,2001,217,1589568401],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,53449],[],[112,466,112,223]⟩,
  ⟨[105,1,2001,217,35396974393],[],[112,112]⟩,
  ⟨[105,1,2001,217,4229929],[],[112]⟩,
  ⟨[105,1,2001,217,406633777],[],[112,466]⟩,
  ⟨[105,1,2001,217,505],[],[112,48]⟩,
  ⟨[105,1,2001,217,32785],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,73896145],[],[112,466]⟩,
  ⟨[105,1,2001,217,696385],[],[112]⟩,
  ⟨[105,1,2001,217,238865],[],[112]⟩,
  ⟨[105,1,2001,217,15507305],[],[112,466]⟩,
  ⟨[105,1,2001,217,18903665],[],[112,466,112,1332]⟩,
  ⟨[105,1,2001,217,178145],[],[112,112]⟩,
  ⟨[105,1,2001,217,249],[],[112,466]⟩,
  ⟨[105,1,2001,217,23937],[],[112]⟩,
  ⟨[105,1,2001,217,5289],[],[112]⟩,
  ⟨[105,1,2001,217,3502677273],[],[112,466]⟩,
  ⟨[105,1,2001,217,117777],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,11322201],[],[112,48]⟩,
  ⟨[105,1,2001,217,1353],[],[112,48,48,112]⟩,
  ⟨[105,1,2001,217,896033721],[],[112,466,48,112,48,112,112,1332]⟩,
  ⟨[105,1,2001,217,14209185],[],[112]⟩,
  ⟨[105,1,2001,217,133905],[],[112,466]⟩,
  ⟨[105,1,2001,217,301816785],[],[112,466]⟩,
  ⟨[105,1,2001,217,19594184745],[],[112]⟩,
  ⟨[105,1,2001,217,6720944505],[],[112,48,48,112]⟩,
  ⟨[105,1,2001,217,63337065],[],[112,466,48,112,48,112,112,287]⟩,
  ⟨[105,1,2001,217,77208945],[],[112,466,48,112]⟩,
  ⟨[105,1,2001,217,5012465865],[],[112,48]⟩,
  ⟨[105,1,40641,11977,14673],[],[112,112]⟩,
  ⟨[105,1,40641,11977,1905],[],[112,112]⟩,
  ⟨[105,1,969,11977,189564393],[],[112]⟩,
  ⟨[105,1,969,11977,10613765577],[],[112,112,80,48,112,112,947,80,112,112,80,48,112,112,306,80,112,112,306,80,112,112,80,48,112,112,947,80,112,112,80,48]⟩,
  ⟨[105,1,969,11977,780441],[],[112,112,112,112,112,112,112,112]⟩,
  ⟨[105,1,969,11977,74280201],[],[112,80]⟩,
  ⟨[105,1,969,11977,1185],[],[112,112]⟩,
  ⟨[105,1,969,11977,112785],[],[112,112,112,112,80,48,306,80,112,112,112,112,947,80,80,48]⟩,
  ⟨[105,1,969,11977,394038345],[],[112,112,112,112]⟩,
  ⟨[105,1,969,11977,22062321705],[],[112,80,112,80]⟩,
  ⟨[105,1,15249,192577,10033],[],[112,112]⟩,
  ⟨[105,1,15249,192577,37682297],[],[112,112]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes5 : ps5 = primes (8*2^5) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : valid 8 9 5 ps5 step5 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue5 : outputs step4 = inputs step5 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def ps6 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def step6 : List Line := [
  ⟨[1,1,1,1,1,1],[1],[0,191,95,95]⟩,
  ⟨[1,273,145,1,1,33],[],[383,209]⟩,
  ⟨[7,15,31,231,4183,623752692855],[],[81]⟩,
  ⟨[7,15,31,231,4183,15785535],[],[49,81,81,498,81,49,498,81,81,49,498,81,49,81,81,498,81,1428,49,81,1428,81,81,49,1428,81,81,49,81,1428,49,81]⟩,
  ⟨[7,15,31,231,4183,2941935],[],[498,81,81,498,81,1428,1428,81]⟩,
  ⟨[7,15,31,231,4183,75749474055],[],[81,49,498,81,81,49,498,81,81,1428,49,81,81,1428,49,81]⟩,
  ⟨[7,15,31,231,4183,4526535],[],[81,498,81,1428]⟩,
  ⟨[7,15,31,231,4183,28789602855],[],[49,81,81,498,81,49,1428,81]⟩,
  ⟨[7,15,31,231,4183,9945122655],[],[498,81,81,498,81,1428,1428,81]⟩,
  ⟨[7,15,31,231,4183,48355529440335],[],[81,49,49,81,498,81,81,498,81,1428,1428,81,49,81,81,49]⟩,
  ⟨[21,5,93,77,12549,207917564285],[],[81,81]⟩,
  ⟨[21,5,93,77,12549,980645],[],[81,1428,1428,81,498,81,81,498,498,81,81,498,81,1428,1428,81]⟩,
  ⟨[21,5,93,77,12549,9596534285],[],[81,1428,498,81,498,81,81,1428,1428,81,81,498,81,498,1428,81]⟩,
  ⟨[21,5,93,77,12549,16118509813445],[],[81,498,498,81,1428,81,81,1428,81,498,498,81,1428,81,81,1428,81,1428,1428,81,498,81,81,498,81,1428,1428,81,498,81,81,498]⟩
]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem primes6 : ps6 = primes (8*2^6) := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : valid 8 9 6 ps6 step6 = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem glue6 : outputs step5 = inputs step6 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last : outputs step6 = [List.replicate (6+1) 1] := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem exclusion : NoChain 8 9 6 := by
  intro x y H
  obtain ⟨s,h⟩ := Sieve.split H (by decide)
  have h0 : row s 0 ∈ inputs step0 := by simp [row,inputs,step0]
  have h1 := advance primes0 check0 h (by decide) h0
  rw [glue1] at h1
  have h2 := advance primes1 check1 h (by decide) h1
  rw [glue2] at h2
  have h3 := advance primes2 check2 h (by decide) h2
  rw [glue3] at h3
  have h4 := advance primes3 check3 h (by decide) h3
  rw [glue4] at h4
  have h5 := advance primes4 check4 h (by decide) h4
  rw [glue5] at h5
  have h6 := advance primes5 check5 h (by decide) h5
  rw [glue6] at h6
  have h7 := advance primes6 check6 h (by decide) h6
  rw [last,List.mem_singleton] at h7
  exact final_row h (by decide) (by decide) h7

end Sun303516.Sieve.B8

end

-- SunProof.BelowEight
section

namespace Sun303516
open Nat

theorem Obstruction.ratio_eight {m : ℕ} (h : Obstruction m) : 8*m.totient ≤ m :=
  h.eight Sieve.B7.exclusion Sieve.B8.exclusion

theorem below_ratio {B : ℕ} (exclude : ∀ m : ℕ, Obstruction m → B*m.totient ≤ m)
    (m : ℕ) (hm : 6 < m) (lt : m < B*m.totient) : Good m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m ≤ 42
    · exact initial_range hm hs
    by_cases hsf : Squarefree m
    · exact Classical.byContradiction fun bad =>
        lt.not_ge (exclude m (obstruction_of_failure (by omega) hsf bad))
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p,hp,a,ha⟩ := hsf
    let t := p*a
    have hmt : m = p*t := by rw [ha,Nat.mul_assoc]
    have ht : 0 < t := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left t p)
      (dvd_of_eq hmt.symm)) (by omega)
    have hpt : p ∣ t := dvd_mul_right _ _
    have h6 : 6 < t := by
      by_contra! hz
      have h36 := Nat.mul_le_mul ((Nat.le_of_dvd ht hpt).trans hz) hz
      omega
    have hlt : t < m := by
      have := Nat.mul_le_mul_right t hp.two_le
      omega
    rw [hmt,Nat.totient_mul_of_prime_of_dvd hp hpt,Nat.mul_left_comm B p] at lt
    rw [hmt]
    exact lift_one hp hpt (ih t hlt h6 (Nat.lt_of_mul_lt_mul_left lt))

theorem ratio_eight (m : ℕ) (hm : 6 < m) (hr : m < 8*m.totient) : Good m :=
  below_ratio (fun _ h => h.ratio_eight) m hm hr

theorem sun_eight (m : ℕ) (hm : 6 < m) (hr : m < 8*m.totient) :
    ∃ n : ℕ, 0 < n ∧ (m+n) ∣ m.totient * n.totient := by
  obtain ⟨n,hn,_,hd⟩ := ratio_eight m hm hr
  exact ⟨n,hn,hd⟩

end Sun303516

end

-- SunProof.Amplify
section

noncomputable section
namespace Sun303516
open Finset Nat Analytic

theorem ratio_identity {x : ℕ} (_hx : 0 < x) :
    D x.primeFactors * (x.totient:ℝ) = x := by
  have hrel := Nat.totient_mul_prod_primeFactors x
  have hrel' : (x.totient:ℝ) * (∏ p ∈ x.primeFactors, (p:ℝ)) =
      x * ∏ p ∈ x.primeFactors, ((p:ℝ)-1) := by
    have hh := congrArg (fun n : ℕ => (n:ℝ)) hrel
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    refine hh.trans ?_
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  have hd : 0 < ∏ p ∈ x.primeFactors, ((p:ℝ)-1) :=
    prod_pos (fun p hp => sub_pos.mpr (prime_one (Nat.prime_of_mem_primeFactors hp)))
  rw [D,prod_div_distrib,div_mul_eq_mul_div,div_eq_iff hd.ne',mul_comm _ (x.totient:ℝ)]
  exact hrel'

theorem odd_totient_sq {g : ℕ} (ho : Odd g) (hs : Squarefree g) : g ≤ g.totient^2 := by
  have he : g.totient = ∏ p ∈ g.primeFactors, (p-1) := by
    have := Nat.totient_mul_prod_primeFactors g
    rw [prod_primeFactors_of_squarefree hs,mul_comm g.totient] at this
    exact Nat.eq_of_mul_eq_mul_left ho.pos this
  rw [he,← prod_pow]
  calc
    _ = ∏ p ∈ g.primeFactors, p := (prod_primeFactors_of_squarefree hs).symm
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨hp',hne⟩ := oddFactor ho hp
      have hh : 2 ≤ p-1 := by have := hp'.two_le; omega
      rw [sq]
      exact le_trans (by omega : p ≤ (p-1)*2) (Nat.mul_le_mul_left _ hh)

theorem common_totient_sq {g p : ℕ} (ho : Odd g) (hs : Squarefree g)
    (hp : p.Prime) (hd : p ∣ g) :
    g*(p-1)^2 ≤ p*g.totient^2 := by
  obtain ⟨a,rfl⟩ := hd
  have h1 := odd_totient_sq (ho.of_dvd_nat (dvd_mul_left a p))
    (hs.squarefree_of_dvd (dvd_mul_left a p))
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),Nat.totient_prime hp,mul_pow,
    Nat.mul_assoc,Nat.mul_comm a]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

structure Setup (m g x y : ℕ) : Prop where
  obs : Obstruction m
  go : Odd g
  gm : g ∣ m
  gf : g ∣ m.totient
  xo : Odd x
  cyc : CyclicSet x.primeFactors
  rel : ∃ h : ℕ, 0 < h ∧ m = h*x ∧ g.totient*m.totient = h*y
  py : 0 < y
  cop : x.Coprime y
  twelve : 2^12 ∣ y
  many : 2^x.primeFactors.card ∣ 2*y
  upper : (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors

theorem Obstruction.normal_odd {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, (δ = 1 ∨ δ = 2) ∧ Odd u ∧ m = δ*u ∧
    m.totient = u.totient ∧ m.totient = δ*v ∧ 2^12 ∣ v := by
  have hm := h.large
  have hr := h.ratio_eight
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have phi := Nat.totient_two_mul_of_odd ho
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := (Nat.totient_even (by omega)).two_dvd
    have hh : 8192 ∣ u.totient := two_power ho hk
    exact ⟨2,u,v,.inr rfl,ho,rfl,phi,hv,by norm_num; omega⟩
  · refine ⟨1,m,m.totient,.inl rfl,ho,by simp,rfl,by simp,two_power ho ?_⟩
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega

theorem cyclic_remaining {x : ℕ} (ho : Odd x) (hc : x.Coprime x.totient) :
    CyclicSet x.primeFactors := by
  have hp : Primes x.primeFactors := fun _ he => Nat.prime_of_mem_primeFactors he
  refine ⟨hp,fun e => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors e),?_⟩
  intro p h1 q h2 hd
  rw [← Nat.totient_prime (hp q h2)] at hd
  exact (hp p h1).coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors h1))
    (hd.trans (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h2)))

theorem upper_calc {g x y δ : ℕ} (hδ : δ ≤ 2) (hx : 0 < x)
    (he : g.totient^2*x.totient = δ*g*y) :
    (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors := by
  have hh : (g.totient:ℝ)^2 * x.totient ≤ 2*(g:ℝ)*y := by
    exact_mod_cast (he.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hδ)))
  have hpos : 0 < D x.primeFactors := D_pos fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    _ = (g.totient:ℝ)^2 * x.totient * D x.primeFactors := by
      rw [mul_assoc,mul_comm (x.totient:ℝ),ratio_identity hx,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hpos.le

theorem Obstruction.amplify {m : ℕ} (h : Obstruction m) : ∃ g x y, Setup m g x y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hphi,hf,h12⟩ := h.normal_odd
  obtain ⟨x,w,hxw,hux,hvw⟩ := Nat.exists_coprime u v
  let g := u.gcd v
  change u = x*g at hux
  change v = w*g at hvw
  have hδp : 0 < δ := by omega
  have hδc : δ ∣ 2 := by rcases hδ with rfl|rfl <;> simp
  have hg : g ∣ u := Nat.gcd_dvd_left u v
  have hx : x ∣ u := ⟨g,hux⟩
  have go := ho.of_dvd_nat hg
  have xo := ho.of_dvd_nat hx
  have hum : u ∣ m := by rw [hm]; exact dvd_mul_left _ _
  have hgu : g ∣ m.totient := (show g ∣ v from Nat.gcd_dvd_right _ _).trans (by rw [hf]; exact dvd_mul_left _ _)
  have hsq := h.sqfree.squarefree_of_dvd hum
  have hcg : x.Coprime g := Nat.coprime_of_squarefree_mul (hux ▸ hsq)
  have hcf : x.Coprime m.totient := by
    rw [hf,hvw]
    exact (xo.coprime_two_right.of_dvd_right hδc).mul_right (hxw.mul_right hcg)
  have hp := Nat.totient_pos.mpr (show 0 < m by have := h.large; omega)
  have hw : 0 < w := by rw [hf,hvw] at hp; exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hp)
  have hg' := Nat.totient_pos.mpr go.pos
  have hcg' := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hg.trans hum))
  have hcp := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hx.trans hum))
  have he : g.totient^2 * x.totient = δ*g*(g.totient*w) := by
    have ht : g.totient*x.totient = δ*(w*g) := by
      rw [← Nat.totient_mul hcg.symm,Nat.mul_comm g,← hux,← hphi,hf,hvw]
    rw [sq,mul_assoc,ht]
    ring
  refine ⟨g,x,g.totient*w,h,go,hg.trans hum,hgu,xo,cyclic_remaining xo hcp,
    ⟨δ*g, Nat.mul_pos hδp go.pos,?_,?_⟩,Nat.mul_pos hg' hw,hcg'.mul_right hxw,?_,?_,
    upper_calc (by omega : δ ≤ 2) xo.pos he⟩
  · rw [hm,hux]; ring
  · rw [hf,hvw]; ring
  · have hd : 2^12 ∣ w*g := hvw ▸ h12
    exact dvd_mul_of_dvd_right ((go.coprime_two_left.pow_left 12).dvd_of_dvd_mul_right hd) _
  · have hd := (two_power xo le_rfl).trans (Nat.totient_dvd_of_dvd (hx.trans hum))
    rw [hf,hvw,← mul_assoc] at hd
    have hδw := (go.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hd
    exact hδw.trans (Nat.mul_dvd_mul hδc (dvd_mul_left _ _))

end Sun303516
end
end

-- SunProof.Reduce
section

noncomputable section
namespace Sun303516
open Finset Nat Analytic

namespace Setup
variable {m g x y B w J p : ℕ}

theorem y_le (h : Setup m g x y) : y ≤ x := by
  obtain ⟨d,hd,hm,hf⟩ := h.rel
  have hh := h.obs.common g h.gm h.gf
  rw [hf,hm] at hh
  exact Nat.le_of_mul_le_mul_left hh hd

theorem bound_ratio (h : Setup m g x y) :
    (x:ℝ) ≤ 2 * D x.primeFactors * y := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) ≤ (g.totient:ℝ)^2 := by exact_mod_cast odd_totient_sq h.go hs
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  apply le_of_mul_le_mul_right _ hg
  calc
    _ ≤ (x:ℝ) * (g.totient:ℝ)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h.upper.trans (by apply le_of_eq; ring)

theorem exception (h : Setup m g x y) (hp : p.Prime) (hd : p ∣ g) :
    (p:ℝ) < 2*D x.primeFactors + 2 := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) * ((p:ℝ)-1)^2 ≤ p * (g.totient:ℝ)^2 := by
    have hc := common_totient_sq h.go hs hp hd
    have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at hc'
    exact hc'
  have h2 : (y:ℝ) ≤ x := by exact_mod_cast h.y_le
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.py
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h3 : ((p:ℝ)-1)^2 ≤ 2*D x.primeFactors * p := by
    apply le_of_mul_le_mul_left _ (mul_pos hy hg)
    calc
      _ = (y:ℝ)*(g*((p:ℝ)-1)^2) := mul_assoc _ _ _
      _ ≤ (x:ℝ)*(p*(g.totient:ℝ)^2) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (x:ℝ)*(g.totient:ℝ)^2*p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.upper hp0.le).trans (by apply le_of_eq; ring)
  apply lt_of_mul_lt_mul_right _ hp0.le
  nlinarith only [h3]

theorem high (h : Setup m g x y) (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) : 2^w ∣ y := by
  rcases hw with hw|hw
  · exact (Nat.pow_dvd_pow 2 hw).trans h.twelve
  · have hd := (Nat.pow_dvd_pow 2 hw).trans h.many
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    exact hd

theorem to_chain (h : Setup m g x y) (hb : 2*D x.primeFactors < B)
    (hex : ∀ p : ℕ, p.Prime → (p:ℝ) < 2*D x.primeFactors + 2 → p ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) :
    Chain B w J x y := by
  have hy := h.high hw
  refine ⟨h.py,h.xo,h.cop,hy,?_⟩
  intro i hi q hq hd
  by_cases hqg : q ∣ g
  · exact (hex q hq (h.exception hq hqg)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hiy : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ w)).trans hy
  have hdy := (Nat.pow_dvd_pow 2 (by omega : i ≤ w)).trans hy
  have hodd : Odd q := by
    have he : 2 ∣ y/2^i := by
      obtain ⟨u,hu⟩ := hiy
      rw [hu,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
      exact dvd_mul_right _ _
    exact (h.xo.add_even (even_iff_two_dvd.mpr he)).of_dvd_nat hd
  obtain ⟨d,hd0,hm,hf⟩ := h.rel
  have hv : q ∣ 2^i*m+g.totient*m.totient := by
    have he : 2^i*m+g.totient*m.totient = d*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add d,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have hdd : 2^i ∣ (q-1)*(g.totient*m.totient) := by
    rw [hf]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdy _) _
  have hs := h.obs.shifts g (2^i) q h.gm h.gf (by positivity) hq
    (hq.coprime_iff_not_dvd.mpr hqg).symm (h.go.coprime_two_right.pow_right i)
    (hodd.coprime_two_right.pow_right i) hv hdd
  rw [hf,hm,mul_left_comm (q-1),mul_left_comm (2^i)] at hs
  have hs' := Nat.le_of_mul_le_mul_left hs hd0
  have hv' : x < B*y := by
    have hy' : 0 < (y:ℝ) := by exact_mod_cast h.py
    exact_mod_cast h.bound_ratio.trans_lt (mul_lt_mul_of_pos_right hb hy')
  have hl := hs'.trans_lt (Nat.mul_lt_mul_of_pos_left hv' (by positivity))
  rw [← mul_assoc,mul_comm (2^i)] at hl
  have := Nat.lt_of_mul_lt_mul_right hl
  omega

theorem normal_chain (h : Setup m g x y) (hb : 2*D x.primeFactors + 2 ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) : Chain B w J x y :=
  h.to_chain (by linarith) (fun p _ hp => by exact_mod_cast (hp.le.trans hb)) hw hj

theorem four_le (h : Setup m g x y) : 4 ≤ D x.primeFactors := by
  by_contra! hn
  apply Sieve.B8.exclusion x y
  apply h.to_chain (by norm_num; linarith) _ (.inl (by decide)) (by decide)
  intro p hp he
  have hp9 : p < 10 := by exact_mod_cast (by linarith : (p:ℝ) < 10)
  have : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  omega

end Setup
end Sun303516
end
end

open Sun303516

theorem OMA.solution : OMA.R_mo_303516_R3.H1 := by
  intro m hm hs hh hf hc ht
  have h : Obstruction m := ⟨hm,hs,hh,hf,hc,ht⟩
  obtain ⟨g,x,y,u⟩ := h.amplify
  refine ⟨x,y,u.xo,u.py,u.cop,u.y_le,u.twelve,u.many,u.cyc.avoids,u.four_le,?_⟩
  intro B hB
  exact (u.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)).bounds
