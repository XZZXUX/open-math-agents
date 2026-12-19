import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq

/-! An entirely finite logarithm polynomial. Multiply the binomial
expansion by J! and work modulo L*N*N. For each retained term the
falling factorial can be evaluated at -1 modulo N. -/
namespace Sun303516.Dyadic
open Finset

variable {N J r L T k : ℕ}

theorem sum_modeq {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem neg_factor {x : ℕ} (h : x+T ≡ 0 [MOD N]) (hk : k ≤ N) :
    (N-k)*x ≡ k*T [MOD N] := by
  apply Nat.ModEq.add_left_cancel' (k*x)
  rw [← add_mul,Nat.add_sub_of_le hk,← mul_add]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
    (by simpa using (h.mul_left k).symm)

theorem desc_neg {x : ℕ} (h : x+T ≡ 0 [MOD N]) (hk : k < N) :
    (N-1).descFactorial k * x^k ≡ k.factorial * T^k [MOD N] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.factorial_succ,pow_succ x,pow_succ T,Nat.sub_sub,
      Nat.add_comm 1 k]
    calc
      _ = (N-(k+1))*x*((N-1).descFactorial k * x^k) := by ring
      _ ≡ (k+1)*T*(k.factorial*T^k) [MOD N] :=
        (neg_factor h hk.le).mul (ih (by omega))
      _ = _ := by ring

theorem desc_first (hn : 0 < N) (k : ℕ) :
    N.descFactorial (k+1) = N * (N-1).descFactorial k := by
  cases N with
  | zero => omega
  | succ n => simpa using Nat.succ_descFactorial_succ n k

theorem binom_term (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N])
    (hk : k < J) :
    J.factorial * ((L*r)^(k+1)*N.choose (k+1)) ≡
      L*N * (r * (J.factorial/(k+1) * T^k)) [MOD L*N*N] := by
  let U := J.factorial/(k+1).factorial
  have hu : U*(k+1).factorial = J.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)
  have he : J.factorial/(k+1) = U*k.factorial := by
    rw [← hu,Nat.factorial_succ,mul_left_comm U,Nat.mul_div_cancel_left _ (by omega)]
  have hv : L*N * (r*(U*((N-1).descFactorial k * (L*r)^k))) =
      J.factorial * ((L*r)^(k+1)*N.choose (k+1)) := by
    rw [← hu,pow_succ]
    have hd := desc_first hn k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
    calc
      _ = U * (N * (N-1).descFactorial k) * ((L*r)^k * (L*r)) := by ring
      _ = _ := by rw [← hd]; ring
  rw [← hv,he]
  have hh := (((desc_neg h (hk.trans_le hj)).mul_left U).mul_left r).mul_left' (L*N)
  simpa only [mul_assoc] using hh

def polynomial (J T : ℕ) := ∑ k ∈ range J, J.factorial/(k+1) * T^k

theorem binom_initial (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N]) :
    (∑ k ∈ range J, J.factorial*((L*r)^(k+1)*N.choose (k+1))) ≡
      L*N * (r * polynomial J T) [MOD L*N*N] := by
  rw [polynomial,mul_sum,mul_sum]
  exact sum_modeq _ fun _ hk => binom_term hn hj h (mem_range.mp hk)

theorem binom_tail (ht : N*N ∣ L^J) (hk : J ≤ k) :
    J.factorial*((L*r)^(k+1)*N.choose (k+1)) ≡ 0 [MOD L*N*N] := by
  have hd := ht.trans (Nat.pow_dvd_pow L hk)
  rw [Nat.modEq_zero_iff_dvd,mul_assoc L N N,mul_pow,pow_succ' L]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left L hd) _) _) _

theorem binom_jump (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N])
    (ht : N*N ∣ L^J) :
    J.factorial*(1+L*r)^N ≡ J.factorial + L*N*(r*polynomial J T) [MOD L*N*N] := by
  have he : (1+L*r)^N = 1 + ∑ k ∈ range N, (L*r)^(k+1)*N.choose (k+1) := by
    rw [add_comm,add_pow,sum_range_succ']
    simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,one_mul]
    exact Nat.add_comm _ _
  let f := fun k => J.factorial*((L*r)^(k+1)*N.choose (k+1))
  rw [he,mul_add,mul_one,mul_sum]
  apply Nat.ModEq.add_left
  have ha : (∑ k ∈ range N, f k) =
      (∑ k ∈ range J, f k) + ∑ k ∈ range (N-J), f (J+k) := by
    rw [← sum_range_add,Nat.add_sub_of_le hj]
  have hz : (∑ k ∈ range (N-J), f (J+k)) ≡ 0 [MOD L*N*N] := by
    have hx := sum_modeq (range (N-J)) (f:=fun k => f (J+k)) (g:=fun _ => 0)
      fun k _ => binom_tail (r:=r) ht (Nat.le_add_right J k)
    simpa using hx
  change (∑ k ∈ range N, f k) ≡ _ [MOD _]
  rw [ha]
  simpa only [add_zero] using (binom_initial hn hj h).add hz

end Sun303516.Dyadic
