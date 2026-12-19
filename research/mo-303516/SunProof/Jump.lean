import SunProof.Dyadic
import SunProof.Binomial

/-! A long block of squarings evaluated by a finite polynomial. -/
namespace Sun303516.Dyadic

variable {u k n J T m : ℕ}

theorem raised (hu : Odd u) (k n : ℕ) :
    (1+2^(k+3)*Q k u)^(2^n) = 1+2^(k+3)*2^n*Q (k+n) u := by
  rw [← Q_spec k hu,← pow_mul,← pow_add,show k+1+n=k+n+1 by omega,Q_spec _ hu,
    ← pow_add,show k+3+n=k+n+3 by omega]

theorem Q_jump (hu : Odd u) (hj : J ≤ 2^n)
    (ht : 2*n ≤ (k+3)*J) (hh : 2^(k+3)*Q k u + T ≡ 0 [MOD 2^n]) :
    J.factorial * Q (k+n) u ≡ Q k u * polynomial J T [MOD 2^n] := by
  have htail : 2^n*2^n ∣ (2^(k+3))^J := by
    rw [← pow_add,← pow_mul,← two_mul]
    exact Nat.pow_dvd_pow _ ht
  have hg := binom_jump (by positivity) hj hh htail
  rw [raised hu,mul_add,mul_one,mul_left_comm J.factorial] at hg
  exact Nat.ModEq.mul_left_cancel' (by positivity : 2^(k+3)*2^n ≠ 0)
    (Nat.ModEq.add_left_cancel' _ hg)

def squareLoop : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | n+1, x, M => squareLoop n ((x*x)%M) M

theorem squareLoop_correct (k x M : ℕ) :
    squareLoop k x M ≡ x^(2^k) [MOD M] := by
  induction k generalizing x with
  | zero => simp [squareLoop,Nat.ModEq]
  | succ k ih =>
    rw [squareLoop,pow_succ',pow_mul,sq x]
    exact (ih _).trans ((Nat.mod_modEq ..).pow _)

def smallQ (k n u : ℕ) :=
  squareLoop (k+1) u (2^(k+3)*2^n) / 2^(k+3)

theorem smallQ_ok (hu : Odd u) (k n : ℕ) :
    smallQ k n u ≡ Q k u [MOD 2^n] := by
  have he := squareLoop_correct (k+1) u (2^(k+3)*2^n)
  rw [Q_spec k hu,Nat.ModEq] at he
  replace he := congrArg (fun r => r / 2^(k+3)) he
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _
    (by positivity),Nat.div_eq_of_lt (by exact one_lt_pow₀ (by decide) (by omega) : 1 < 2^(k+3)),
    zero_add] at he
  exact he

def minusMod (N x : ℕ) := N - x%N

theorem minusMod_ok {N : ℕ} (hn : 0 < N) (x : ℕ) :
    x + minusMod N x ≡ 0 [MOD N] := by
  have h := (Nat.mod_modEq x N).symm.add_right (minusMod N x)
  apply h.trans
  rw [minusMod,Nat.add_sub_of_le (Nat.mod_lt x hn).le,Nat.modEq_zero_iff_dvd]

theorem minusMod_dvd {N L x : ℕ} (hL : L ∣ N) (hx : L ∣ x) :
    L ∣ minusMod N x := by
  have hh : L ∣ x%N := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hL (x/N))).mpr
    rw [Nat.mod_add_div]
    exact hx
  exact Nat.dvd_sub hL hh

theorem Q_target (hu : Odd u) (hj : J ≤ 2^n) (ht : 2*n ≤ (k+3)*J) :
    let r := smallQ k n u
    let T := minusMod (2^n) (2^(k+3)*r)
    J.factorial * Q (k+n) u ≡ r * polynomial J T [MOD 2^n] := by
  intro r T
  have hh : Q k u ≡ r [MOD 2^n] := (smallQ_ok hu k n).symm
  have he : 2^(k+3)*Q k u + T ≡ 0 [MOD 2^n] :=
    ((hh.mul_left _).add_right T).trans (minusMod_ok (by positivity) _)
  exact (Q_jump hu hj ht he).trans (hh.mul_right _)

end Sun303516.Dyadic
