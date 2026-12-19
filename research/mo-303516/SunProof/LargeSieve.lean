import SunProof.SieveRow

/-! A direct finite Fourier large sieve via a triangular majorant. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} {I : Finset ι} {z N : ℕ} {x : ι → ℝ}

def wave (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :=
  ∑ i ∈ I, w i * (phase (x i))^k * conj (phase (x i))^r

theorem wave_expand (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :
    (↑(‖wave I x w k r‖^2) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * phase (x i-x j)^k * phase (x j-x i)^r := by
  rw [cast_sq,wave,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,starRingEnd_apply,star_star,phase_sub,mul_pow]
  ring

theorem wave_sum (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (↑(∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) : ℂ) =
    ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
      geom M (phase (x i-x j)) * geom H (phase (x j-x i)) := by
  simp only [Complex.ofReal_sum,wave_expand]
  have ht (r : ℕ) :
      (∑ k ∈ range M, ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
        phase (x i-x j)^k * phase (x j-x i)^r) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * geom M (phase (x i-x j)) *
        phase (x j-x i)^r := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [geom,mul_sum,sum_mul]
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  rfl

theorem wave_bound (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) ≤
    ∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j) := by
  rw [← abs_of_nonneg (show 0 ≤ ∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2 by positivity),
    ← Real.norm_eq_abs,← Complex.norm_real,wave_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  simp only [norm_mul,Complex.norm_conj,kernelAbs,mul_assoc,le_refl]

theorem wave_diag (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j)) ≤
    ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
  have hswap : (∑ i ∈ I, ∑ j ∈ I, ‖w j‖^2 * kernelAbs M H (x i) (x j)) =
      ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
    rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [kernelAbs_symm]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (‖w i‖^2 * kernelAbs M H (x i) (x j) +
          ‖w j‖^2 * kernelAbs M H (x i) (x j))/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hk : 0 ≤ kernelAbs M H (x i) (x j) := by unfold kernelAbs; positivity
      nlinarith only [mul_nonneg (sq_nonneg (‖w i‖-‖w j‖)) hk]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [mul_sum]
      ring

theorem Spaced.wave_upper [DecidableEq ι] (h : Spaced I x z) (w : ι → ℂ) (N : ℕ) :
    (∑ r ∈ range (z^2), ∑ k ∈ range (N+z^2), ‖wave I x w k r‖^2) ≤
    (∑ i ∈ I, ‖w i‖^2) * (((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ))) := by
  apply (wave_bound ..).trans
  apply (wave_diag ..).trans
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.row N hi) (sq_nonneg _)

def wt (A : Finset ℕ) (x : ι → ℝ) (i : ι) := conj (F A (x i))

theorem wave_total (I : Finset ι) (x : ι → ℝ) (A : Finset ℕ) (r : ℕ) :
    (∑ n ∈ A, wave I x (wt A x) (n+r) r) =
    (↑(∑ i ∈ I, ‖F A (x i)‖^2) : ℂ) := by
  simp only [wave,wt,Complex.ofReal_sum,cast_sq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv => rhs; lhs; unfold F
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [pow_add,mul_assoc, mul_assoc,← mul_pow,phase_conj,one_pow,mul_one,mul_comm]

theorem wave_lower (I : Finset ι) (x : ι → ℝ) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {H r : ℕ} (hr : r ∈ range H) :
    (∑ i ∈ I, ‖F A (x i)‖^2)^2 ≤
    (A.card:ℝ) * ∑ k ∈ range (N+H), ‖wave I x (wt A x) k r‖^2 := by
  have hs := complex_card A (fun n => wave I x (wt A x) (n+r) r)
  rw [wave_total,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : A.image (fun n => n+r) ⊆ range (N+H) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (mem_Icc.mp (hA hm)).2 (mem_range.mp hr))
  have hq := sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖wave I x (wt A x) k r‖^2)
    hsub (fun k _ _ => sq_nonneg _)
  rw [sum_image (fun n hn m hm he => Nat.add_right_cancel he)] at hq
  exact hq

theorem Spaced.large_sieve [DecidableEq ι] (h : Spaced I x z) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (∑ i ∈ I, ‖F A (x i)‖^2) ≤ (A.card:ℝ) * ((N:ℝ)+3*(z:ℝ)^2) := by
  let T := ∑ i ∈ I, ‖F A (x i)‖^2
  rcases le_or_gt T 0 with hzero|hp
  · exact hzero.trans (by positivity)
  have hz := h.zpos
  have h1 := sum_le_sum (s:=range (z^2)) fun r hr => wave_lower I x hA hr
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.wave_upper (wt A x) N) (by positivity))
  simp only [wt,Complex.norm_conj,Nat.cast_pow] at h2
  apply le_of_mul_le_mul_left _ (show 0 < (z:ℝ)^2 * T by positivity)
  change (z:ℝ)^2 * T * T ≤ _ 
  calc
    _ = (z:ℝ)^2 * T^2 := by ring
    _ ≤ (A.card:ℝ) * (T * ((z:ℝ)^2 * (N+3*(z:ℝ)^2))) := h2
    _ = _ := by ring

end Sun303516.Analytic
