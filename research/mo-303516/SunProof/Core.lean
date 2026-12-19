import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
Elementary part of the computer-assisted argument for MO 303516.
This module proves unconditional witness lemmas, including the quadratic
bound, and reduces the full assertion to the remaining obstruction.
-/
namespace Sun303516
open Nat

/-- Strengthened conclusion at the given input. -/
def Good (m : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient

/-- Lift along one extra factor of a prime already present in the input. -/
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

/-- The expression d*w = (q-1)*T covers both the unamplified
and the amplified shifts. The exceptional common factor is g. -/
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

/-- A prime dividing a shifted argument gives an explicit witness
whenever its size passes the threshold and the quotient is integral. -/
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

/-- Strong induction. For a repeated prime factor p, removing
one copy retains p. If the resulting integer is at most 6, then
the original input was at most 36. -/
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

/-- All remaining hypotheses are explicit arithmetic statements.
The rest of the paper excludes these using a sieve, a height bound,
the lattice certificate, and additional finite congruences. -/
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

/-- The remaining exclusion is an explicit hypothesis here. -/
theorem reduction (exclude : ∀ m : ℕ, ¬ Obstruction m) : ∀ m : ℕ, 6 < m → Good m := by
  apply reduce_to_squarefree
  intro m hm hs
  by_contra bad
  exact exclude m (obstruction_of_failure hm hs bad)

end Sun303516

#print axioms Sun303516.shift_trial
#print axioms Sun303516.reduce_to_squarefree
#print axioms Sun303516.reduction
