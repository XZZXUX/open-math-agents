import SunProof.Chain7
import SunProof.Chain8

/-!
Proof of Sun's assertion, including the strict quadratic bound, for
m < 8φ(m). The two finite certificates are verified inside Lean.
-/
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
#print axioms Sun303516.ratio_eight
#print axioms Sun303516.sun_eight
