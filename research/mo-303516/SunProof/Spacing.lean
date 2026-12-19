import SunProof.Harmonic

/-! Points on a real interval with separation 1/L. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real

theorem recip_sq_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, 1/(i:ℝ)^2) ≤ 2-2/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have h := Nat.cast_nonneg (α:=ℝ) n
    have hl : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1) - 2/(n+1+1:ℝ) := by
      field_simp
      nlinarith
    linarith

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {L : ℕ}

theorem spacing_sum (hL : 0 < L) (y : ι → ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * y i)
    (hi : ∀ i ∈ I, y i ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |y i - y j|) :
    (∑ i ∈ I, 1 / (y i)^2) ≤ 2*(L:ℝ)^2 := by
  let f (i : ι) := ⌊(L:ℝ)*y i⌋₊
  have hpos : (0:ℝ) < L := by positivity
  have yl (i : ι) (h : i ∈ I) : 0 ≤ (L:ℝ)*y i := le_trans zero_le_one (lo i h)
  have hinj : Set.InjOn f I := by
    intro i hi j hj heq
    by_contra hne
    have hge := dist i hi j hj hne
    rw [← abs_of_pos hpos,← abs_mul,mul_sub] at hge
    have ha : (f i:ℝ) ≤ (L:ℝ) * y i := Nat.floor_le (yl i hi)
    have hb : (L:ℝ) * y i < (f i:ℝ) + 1 := Nat.lt_floor_add_one _
    have hc : (f j:ℝ) ≤ (L:ℝ) * y j := Nat.floor_le (yl j hj)
    have hd : (L:ℝ) * y j < (f j:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at ha hb
    exact (not_lt_of_ge hge) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsub : I.image f ⊆ Icc 1 L := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    have hlo : (1:ℝ) ≤ (L:ℝ)*y i := lo i h
    have hu : (f i:ℝ) ≤ (L:ℝ) := (Nat.floor_le (yl i h)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hi i h) hpos.le)
    exact mem_Icc.mpr ⟨(Nat.le_floor_iff (yl i h)).mpr (by simpa using hlo),by exact_mod_cast hu⟩
  calc
    _ ≤ (L:ℝ)^2 * ∑ i ∈ I, 1/(f i:ℝ)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i h
      have hlo := (mem_Icc.mp (hsub (mem_image_of_mem f h))).1
      have hfi : 0 < (f i:ℝ) := by positivity
      have ht : (f i:ℝ) ≤ L*y i := Nat.floor_le (yl i h)
      have hy : 0 < y i := pos_of_mul_pos_right (hfi.trans_le ht) hpos.le
      have hh := pow_le_pow_left₀ hfi.le ht 2
      rw [mul_pow] at hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hh
    _ = (L:ℝ)^2 * ∑ n ∈ I.image f, 1/(n:ℝ)^2 := by rw [sum_image hinj]
    _ ≤ (L:ℝ)^2 * 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      exact (recip_sq_sum L).trans (sub_le_self _ (by positivity))
    _ = _ := mul_comm _ _

theorem spacing_both (hL : 0 < L) (x : ι → ℝ) (c : ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * |x i-c|)
    (hi : ∀ i ∈ I, |x i-c| ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |x i-x j|) :
    (∑ i ∈ I, 1/|x i-c|^2) ≤ 4*(L:ℝ)^2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => c ≤ x i)]
  rw [show 4*(L:ℝ)^2 = 2*(L:ℝ)^2 + 2*(L:ℝ)^2 by ring]
  refine add_le_add (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
    (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h2),sub_sub_sub_cancel_right]
    exact dist i hi j hj hne
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h1)),abs_of_neg (sub_neg.mpr (lt_of_not_ge h2)),
      neg_sub_neg,sub_sub_sub_cancel_right]
    exact dist j hj i hi hne.symm

end Sun303516.Analytic
