import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Complex characters and two short geometric-sum estimates. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate

def phase (t : ℝ) : ℂ := Complex.exp ((↑(2*π*t) : ℂ)*Complex.I)
def F (A : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ A, (phase t)^n

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cast_sq (x : ℂ) : (↑(‖x‖^2) : ℂ) = x*conj x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem phase_conj (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [← cast_sq,norm_phase]; norm_num

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  calc
    _ = phase (s-t) * (phase t * conj (phase t)) := by rw [phase_conj,mul_one]
    _ = _ := by rw [← mul_assoc,← phase_add,sub_add_cancel]

theorem phase_nat (s : ℝ) (n : ℕ) : phase ((n:ℝ)*s) = phase s ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem phase_natCast (n : ℕ) : phase n = 1 := by
  have h : phase 1 = 1 := by
    unfold phase
    rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  simpa [h] using phase_nat 1 n

theorem phase_period (s : ℝ) (n : ℕ) : phase (s + n) = phase s := by
  rw [phase_add,phase_natCast,mul_one]

theorem phase_period_F (A : Finset ℕ) (s : ℝ) (n : ℕ) : F A (s + n) = F A s := by
  simp only [F,phase_period]

theorem phase_one_iff (s : ℝ) : phase s = 1 ↔ ∃ n : ℤ, s = n := by
  rw [phase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,he⟩
    refine ⟨n,?_⟩
    have hπ : (2:ℂ)*π*Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hπ ((by push_cast; ring : (s:ℂ)*(2*π*Complex.I) =
      (↑(2*π*s) : ℂ)*Complex.I).trans he)
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩

def geom (N : ℕ) (z : ℂ) := ∑ n ∈ range N, z^n

theorem norm_geom_one (N : ℕ) : ‖geom N 1‖ = (N:ℝ) := by simp [geom]

theorem norm_geom_neg (N : ℕ) (x y : ℝ) :
    ‖geom N (phase (x-y))‖ = ‖geom N (phase (y-x))‖ := by
  rw [← Complex.norm_conj (geom N (phase (y-x)))]
  unfold geom
  simp only [map_sum,map_pow,phase_sub,map_mul,starRingEnd_apply,star_star]
  simp only [← starRingEnd_apply, mul_comm (conj (phase y))]

theorem norm_geom_le (N : ℕ) (x : ℝ) (h : phase x ≠ 1) :
    ‖geom N (phase x)‖ ≤ 2 / ‖phase x-1‖ := by
  unfold geom
  rw [geom_sum_eq h,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_phase,norm_one]; norm_num)

theorem chord_sq (t : ℝ) : ‖phase t-1‖ ^ 2 = 4 * sin (π*t)^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub, Complex.normSq_eq_norm_sq,norm_phase,
      Complex.normSq_one, map_one,mul_one]
  have he : (phase t).re = cos (2*(π*t)) := by
    rw [phase,Complex.exp_mul_I,Complex.add_re,Complex.mul_I_re,Complex.cos_ofReal_re,
      Complex.sin_ofReal_im,mul_assoc]
    ring
  rw [he, cos_two_mul]
  linarith [sin_sq_add_cos_sq (π*t)]

theorem chord_lo (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1/2) : 4*t ≤ ‖phase t-1‖ := by
  have hπ := Real.pi_pos
  have hs := Real.mul_le_sin (x:=π*t) (by positivity) (by nlinarith)
  have he : 2/π * (π*t) = 2*t := by field_simp
  rw [he] at hs
  nlinarith only [ht,hs,chord_sq t,norm_nonneg (phase t-1)]

theorem chord_pos (t : ℝ) (ht : 0 ≤ t) (he : t ≤ 1) :
    4 * min t (1-t) ≤ ‖phase t - 1‖ := by
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]
    exact chord_lo t ht (by linarith)
  · rw [min_eq_right h]
    have hs : sin (π*(1-t)) = sin (π*t) := by rw [mul_sub,mul_one,sin_pi_sub]
    have hq := chord_sq (1-t)
    rw [hs,← chord_sq] at hq
    rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
    exact chord_lo _ (by linarith) (by linarith)

theorem chord_abs (t : ℝ) (he : |t| ≤ 1) :
    4*min |t| (1-|t|) ≤ ‖phase t-1‖ := by
  have hq := chord_sq |t|
  have hs : sin (π*|t|)^2 = sin (π*t)^2 := by
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,mul_neg,Real.sin_neg,neg_sq]
  rw [hs,← chord_sq] at hq
  rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
  exact chord_pos _ (abs_nonneg _) he

theorem complex_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2) * (∑ i ∈ s, ‖b i‖^2) := by
  have hi := norm_sum_le s (fun i => a i * b i)
  simp only [norm_mul] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

theorem complex_card {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖a i‖^2 := by
  simpa using complex_cauchy s (fun _ => 1) a

end Sun303516.Analytic
