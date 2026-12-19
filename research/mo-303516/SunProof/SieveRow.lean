import SunProof.FourierBasic
import SunProof.Spacing

/-! Bounds for rows of the smoothed Gram matrix. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {z : ℕ} {x : ι → ℝ}

structure Spaced (I : Finset ι) (x : ι → ℝ) (z : ℕ) : Prop where
  zpos : 0 < z
  card_le : I.card ≤ z^2
  lo : ∀ i ∈ I, 0 ≤ x i
  hi : ∀ i ∈ I, x i ≤ 1 - 1/(z:ℝ)
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ ((z^2:ℕ):ℝ) * |x i - x j|

def kernelAbs (M H : ℕ) (s t : ℝ) :=
  ‖geom M (phase (s-t))‖ * ‖geom H (phase (t-s))‖

theorem kernelAbs_symm (M H : ℕ) (s t : ℝ) : kernelAbs M H s t = kernelAbs M H t s := by
  rw [kernelAbs,kernelAbs,norm_geom_neg M s t,norm_geom_neg H t s]

theorem kernelAbs_diag (M H : ℕ) (s : ℝ) :
    kernelAbs M H s s = (M:ℝ)*H := by simp [kernelAbs, phase_zero,norm_geom_one]

theorem kernelAbs_off (M H : ℕ) (s t : ℝ) (hz : 0 < z)
    (he : 0 < |s-t|) (hb : |s-t| ≤ 1 - 1/(z:ℝ)) :
    kernelAbs M H s t ≤ (1/|s-t|^2 + (z:ℝ)^2)/4 := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
  have hp : 0 < 1/(z:ℝ) := by positivity
  let d := min |s-t| (1-|s-t|)
  have hd : 0 < d := lt_min he (by linarith)
  have hl : 4*d ≤ ‖phase (s-t)-1‖ := chord_abs _ (by linarith)
  have hn : phase (s-t) ≠ 1 := by
    intro hh
    rw [hh,sub_self,norm_zero] at hl
    linarith
  have hrec : 1/d^2 ≤ 1/|s-t|^2 + (z:ℝ)^2 := by
    rcases le_total |s-t| (1-|s-t|) with h|h
    · rw [show d = |s-t| from min_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hv : 1/(z:ℝ) ≤ d := by rw [show d = 1-|s-t| from min_eq_right h]; linarith
      apply le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hv 2))
      rw [one_div, ← inv_pow, one_div, inv_inv]
      exact le_add_of_nonneg_left (by positivity)
  rw [kernelAbs,norm_geom_neg H t s]
  have hn' (J : ℕ) : ‖geom J (phase (s-t))‖ ≤ 2 / (4*d) :=
    (norm_geom_le J _ hn).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl)
  calc
    _ ≤ 2/(4*d)*(2/(4*d)) := mul_le_mul (hn' M) (hn' H) (norm_nonneg _) (by positivity)
    _ = (1/d^2)/4 := by field_simp; ring
    _ ≤ _ := by gcongr

omit [DecidableEq ι] in
theorem Spaced.diff (h : Spaced I x z) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    |x i-x j| ≤ 1 - 1/(z:ℝ) := by
  rw [abs_le]
  constructor <;> linarith [h.lo i hi,h.lo j hj,h.hi i hi,h.hi j hj]

theorem Spaced.row (h : Spaced I x z) (N : ℕ) {i : ι} (hi : i ∈ I) :
    (∑ j ∈ I, kernelAbs (N+z^2) (z^2) (x i) (x j)) ≤
    ((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ)) := by
  have hz := h.zpos
  have hv (j) (hj : j ∈ I.erase i) : 1 ≤ ((z^2:ℕ):ℝ) * |x j - x i| :=
    h.sep j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
  have hu (j) (hj : j ∈ I.erase i) := h.diff (mem_erase.mp hj).2 hi
  have hw (j) (hj : j ∈ I.erase i) : 0 < |x j - x i| := by
    apply lt_of_le_of_ne (abs_nonneg _) 
    intro he
    have hv' := hv j hj
    rw [← he,mul_zero] at hv'
    norm_num at hv'
  have ha := spacing_both (I:=I.erase i) (L:=z^2) (by positivity) x (x i) hv
      (fun j hj => (hu j hj).trans (sub_le_self _ (by positivity)))
      (fun j hj k hk => h.sep j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
  have hc : ((I.erase i).card:ℝ) ≤ (z:ℝ)^2 := by
    exact_mod_cast (card_le_card (erase_subset i I)).trans h.card_le
  rw [← sum_erase_add _ _ hi,kernelAbs_diag]
  refine le_trans (add_le_add_left (sum_le_sum (s:=I.erase i)
    (fun j hj => (kernelAbs_symm _ _ _ _).le.trans
      (kernelAbs_off _ _ _ _ hz (hw j hj) (hu j hj)))) _) ?_
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast at ha ⊢
  nlinarith only [ha,mul_le_mul_of_nonneg_right hc (sq_nonneg (z:ℝ)),sq_nonneg ((z:ℝ)^2)]

end Sun303516.Analytic
