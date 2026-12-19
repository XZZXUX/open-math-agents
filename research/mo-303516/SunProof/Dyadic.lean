import SunProof.Lattice
import Mathlib.Tactic

/-! A finite 2-adic logarithm. Squaring raises the available precision by
one bit. Only an algebraic identity and congruences of natural numbers
are required; this construction is independent of the LLL algorithm. -/
namespace Sun303516.Dyadic
open Finset

def Q : ℕ → ℕ → ℕ
  | 0, u => (u^2-1)/8
  | k+1, u => Q k u + 2^(k+2)*(Q k u)^2

variable {u v m k b : ℕ}

theorem odd_square (h : Odd u) : ∃ a, u^2 = 1+8*a := by
  obtain ⟨t,rfl⟩ := h
  rcases Nat.even_or_odd t with he|ho
  · obtain ⟨s,rfl⟩ := he
    exact ⟨s*(2*s+1),by ring⟩
  · obtain ⟨s,rfl⟩ := ho
    exact ⟨(2*s+1)*(s+1),by ring⟩

theorem Q_spec (k : ℕ) (hu : Odd u) : u^(2^(k+1)) = 1 + 2^(k+3) * Q k u := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := odd_square hu
    change u^2 = 1 + 8*Q 0 u
    rw [Q,ha,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  | succ k ih =>
    rw [pow_succ 2 (k+1),pow_mul,ih,Q,show k+1+3=k+3+1 by omega,
      pow_succ 2 (k+3),pow_succ 2 (k+2)]
    ring

theorem Q_mul (k : ℕ) (hu : Odd u) (hv : Odd v) :
    Q k (u*v) = Q k u + Q k v + 2^(k+3)*Q k u*Q k v := by
  have hh := Q_spec k (hu.mul hv)
  rw [mul_pow,Q_spec k hu,Q_spec k hv] at hh
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(k+3))
  apply Nat.add_left_cancel (n:=1)
  rw [← hh]
  ring

theorem Q_odd (k : ℕ) : Odd (Q k 3) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [Q]
    exact ih.add_even (even_iff_two_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k+2 ≠ 0)) _))

theorem Q_one (k : ℕ) : Q k 1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Q,ih]

theorem Q_trans (hu : Odd u) (hv : Odd v)
    (hle : u ≤ v) (he : u ≡ v [MOD 4*m]) : Q 0 u ≡ Q 0 v [MOD m] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he
  have h1 : 1 + 8*Q 0 v = v^2 := (Q_spec 0 hv).symm
  have h2 : 1 + 8*Q 0 u = u^2 := (Q_spec 0 hu).symm
  have hh : Q 0 v = Q 0 u + m*(u*t+2*m*t^2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    apply Nat.add_left_cancel (n:=1)
    rw [h1,ht]
    rw [mul_add 8 (Q 0 u),← add_assoc,h2]
    ring
  rw [hh,Nat.modEq_add_modulus_mul_iff]

theorem Q_compatible (k : ℕ) (hu : Odd u) (hv : Odd v)
    (he : u ≡ v [MOD 4*m]) : Q k u ≡ Q k v [MOD m] := by
  induction k with
  | zero =>
    rcases le_total u v with h|h
    · exact Q_trans hu hv h he
    · exact (Q_trans hv hu h he.symm).symm
  | succ k ih =>
    rw [Q,Q]
    exact ih.add ((ih.pow 2).mul_left _)

theorem Q_add (hk : b ≤ k+3) (hu : Odd u) (hv : Odd v) :
    Q k (u*v) ≡ Q k u + Q k v [MOD 2^b] := by
  rw [Q_mul k hu hv]
  have he : 2^b ∣ 2^(k+3)*Q k u*Q k v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk) _) _
  exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr he)).trans (by rw [add_zero])

theorem cast_eq {a c : ℕ} (h : a ≡ c [MOD m]) :
    (a:ℤ) ≡ (c:ℤ) [ZMOD (m:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  exact Nat.modEq_iff_dvd.mp h

def logarithm (k b : ℕ) (hk : b ≤ k+3) : LogMap (2^(b+2)) (2^b) where
  f u := ↑(Q k u)
  unit := by rw [Q_one,Int.natCast_zero]
  mul := by
    intro u v hu hv
    rw [← Nat.cast_add]
    exact cast_eq (Q_add hk hu hv)
  compatible := by
    intro u v hu hv he
    rw [pow_add,mul_comm] at he
    exact cast_eq (Q_compatible k hu hv he)

end Sun303516.Dyadic
