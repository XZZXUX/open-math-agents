import SunProof.Jump
import SunProof.Horner

/-! A fast evaluator for the logarithm, proved by congruences. The
claimed value v is accepted only after multiplication by the same
factorial as in the binomial identity. Its entire 2-part is cancelled. -/
namespace Sun303516.Dyadic

structure Param where
  b : ℕ
  k : ℕ
  R : ℕ
  a : ℕ
  F : ℕ

def Param.n (P : Param) := P.a+P.b

structure Valid (P : Param) : Prop where
  fac : P.F = (2*P.R).factorial
  dv : 2^P.a ∣ P.F
  od : (P.F/2^P.a)%2 = 1
  short : P.k+3 ≤ P.n
  length : P.n ≤ (P.k+3)*P.R
  few : 2*P.R ≤ 2^P.n

def check (P : Param) (u v : ℕ) : Bool :=
  let L := 2^(P.k+3)
  let N := 2^P.n
  let r := smallQ P.k P.n u
  let T := minusMod N (L*r)
  (r * horner P.F T (P.k+3) P.R P.R)%N == (P.F*v)%N

variable {P : Param} {u v : ℕ}

theorem Valid.cancel (h : Valid P) (hv : P.F*u ≡ P.F*v [MOD 2^P.n]) :
    u ≡ v [MOD 2^P.b] := by
  have hh : Odd (P.F/2^P.a) := Nat.odd_iff.mpr h.od
  have hc := hh.coprime_two_left.pow_left P.b
  apply Nat.ModEq.cancel_left_of_coprime hc
  apply Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^P.a ≠ 0)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' h.dv,← pow_add]
  exact hv

theorem Valid.sound (h : Valid P) (hu : Odd u) (hv : check P u v = true) :
    Q (P.k+P.n) u ≡ v [MOD 2^P.b] := by
  let N := 2^P.n
  let L := 2^(P.k+3)
  let r := smallQ P.k P.n u
  let T := minusMod N (L*r)
  have ht : L ∣ T := minusMod_dvd (Nat.pow_dvd_pow 2 h.short) (dvd_mul_right _ _)
  have hj : 2*P.n ≤ (P.k+3)*(2*P.R) := by
    rw [Nat.mul_left_comm (P.k+3)]
    exact Nat.mul_le_mul_left _ h.length
  have hh : r * horner P.F T (P.k+3) P.R P.R ≡ P.F*v [MOD N] := beq_iff_eq.mp hv
  apply h.cancel
  have h1 := Q_target hu h.few hj
  have h2 := horner_reduce (T:=T) ht (N:=N) (Nat.pow_dvd_pow 2 h.length)
    (by omega : P.R ≤ 2*P.R)
  rw [← h.fac] at h2 h1
  exact h1.trans (((h2.symm).mul_left r).trans hh)

end Sun303516.Dyadic
