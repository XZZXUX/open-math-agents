import SunProof.Harmonic
import Mathlib.Analysis.Complex.ExponentialBounds
/-!
An elementary upper bound for the prime product; the constants here are
designed for the later sieve, not asymptotic optimality.
-/
noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {S : Finset ℕ} {N p : ℕ}

theorem all_prime (N : ℕ) : Primes (Nat.primesLE N) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2

theorem D_moment (h : Primes S) : D S ≤ 2 * (moment S + 1) := by
  let t := 2 * (moment S + 1)
  have hm := moment_nonneg h
  have ht : 0 < t := by unfold t; linarith
  let n := ⌊exp t⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff (exp_pos t).le).mpr (by
    rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr ht.le)
  have hl : log n ≤ t := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mpr
    (Nat.floor_le (exp_pos t).le)
  have hhi : t ≤ log ((n:ℝ)+1) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have haux : W S n t ≤ ∑ i ∈ Icc 1 n, (t-log i)/(i:ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
    intro i hi _
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have hlog : log i ≤ log n := log_le_log (by positivity) (by exact_mod_cast h2)
    exact div_nonneg (by linarith) (by positivity)
  have hfull := ((W_lower h hhi).trans haux).trans (discrete_upper n t hn hl)
  have hsq := sq_nonneg (t-log n)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < moment S+2)
  dsimp only [t] at hfull hsq
  nlinarith only [hfull,hsq]

theorem factorial_floor {p N : ℕ} (hp : Nat.Prime p) :
    N/p ≤ N.factorial.factorization p := by
  have hd := Nat.factorial_dvd_factorial (Nat.mul_div_le N p)
  have hh := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hd
  have hh' := hh p
  rw [Nat.factorization_factorial_mul hp] at hh'
  omega

theorem factorial_log (N : ℕ) :
    log N.factorial = ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ)*log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  rw [Nat.support_factorization]
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp),h⟩

theorem prime_log_sum (hN : 0 < N) :
    ∑ p ∈ Nat.primesLE N, log p/(p:ℝ) ≤ log N + log 4 := by
  have hpos : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add, mul_sum]
  have hlog : log N.factorial ≤ N*log N := by
    have ht : (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    have hf := Nat.factorial_pos N
    simpa only [Real.log_pow] using log_le_log (by positivity) ht
  have hθ : (∑ p ∈ Nat.primesLE N, log p) ≤ N * log 4 := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log,mul_comm]
    exact Chebyshev.theta_le_log4_mul_x hpos.le
  apply le_trans _ (add_le_add hlog hθ)
  rw [factorial_log,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hp1 := prime_one hpr
  have hp0 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) ≤ ((N.factorial.factorization p : ℝ)+1)*p := by
    have hf := factorial_floor (N:=N) hpr
    have := Nat.lt_div_mul_add (a:=N) hpr.pos
    exact_mod_cast (show N ≤ (N.factorial.factorization p+1)*p by
      rw [add_mul,one_mul]
      exact this.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right p hf) p))
  rw [← mul_div_assoc,div_le_iff₀ hp0]
  nlinarith only [mul_le_mul_of_nonneg_right hn (log_nonneg hp1.le)]

theorem log_root (x : ℝ) (hx : 0 < x) : log x ≤ (4/5) * √x := by
  have hr := sqrt_pos_of_pos hx
  have hz := Real.log_le_sub_one_of_pos (show 0 < √x/(5/2) by positivity)
  have hk : log (5/2) ≤ 1 := (log_le_iff_le_exp (by norm_num : (0:ℝ)<5/2)).mpr
    (by linarith [Real.exp_one_gt_d9])
  rw [log_div hr.ne' (by norm_num),Real.log_sqrt hx.le] at hz
  linarith

theorem log_tail_step {x : ℝ} (hx : 2 ≤ x) :
    log x / (x*(x-1)) ≤ 2 * (1/√(x-1)-1/√x) := by
  have h : 0 < x := by linarith
  have ht : 0 < x-1 := by linarith
  have hu := sqrt_pos_of_pos h
  have hv := sqrt_pos_of_pos ht
  have hsq := sq_sqrt h.le
  have hsq' := sq_sqrt ht.le
  have hr : √x ≤ (3/2) * √(x-1) := by nlinarith
  have hm : log x * (√x + √(x-1)) ≤ 2 * (√x*√(x-1)) := by
    have hl := mul_le_mul_of_nonneg_right (log_root x h) (add_pos hu hv).le
    nlinarith only [hl, mul_le_mul_of_nonneg_left hr hu.le]
  have he : √x - √(x-1) = 1/(√x+√(x-1)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  rw [one_div,one_div,inv_sub_inv hv.ne' hu.ne',he]
  rw [show x*(x-1) = (√x * √(x-1))^2 by rw [mul_pow,hsq,hsq']]
  have ho := le_div_iff₀ (show 0 < √x + √(x-1) by positivity) |>.mpr hm
  apply le_trans (div_le_div_of_nonneg_right ho (by positivity))
  apply le_of_eq
  field_simp

theorem log_tail (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) ≤ 2*(1-1/√(N:ℝ)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · simp [he]
    rw [sum_Icc_succ_top (by omega)]
    have hh := log_tail_step (x:=↑(n+1:ℕ)) (by exact_mod_cast (by omega : 2 ≤ n+1))
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh ⊢
    linarith only [ih (by omega),hh]

theorem moment_all (hN : 0 < N) : moment (Nat.primesLE N) ≤ log N + 4 := by
  have ht : (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) ≤
      ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hp.two_le,h⟩
    · intro n hn _
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have he : moment (Nat.primesLE N) = (∑ p ∈ Nat.primesLE N, log p/(p:ℝ)) +
      (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) := by
    rw [moment, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := prime_one (all_prime N p hp)
    have h1 : (p:ℝ) ≠ 0 := by linarith
    have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hr : 0 ≤ 1 / √(N:ℝ) := by positivity
  rw [he]
  linarith only [ht,log_tail hN,prime_log_sum hN,h4,hr]

theorem product_all (hN : 0 < N) : D (Nat.primesLE N) ≤ 2*(log N + 5) := by
  linarith [D_moment (all_prime N), moment_all hN]

end Sun303516.Analytic
#print axioms Sun303516.Analytic.product_all
