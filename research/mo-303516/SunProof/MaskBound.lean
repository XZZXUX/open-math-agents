import SunProof.MaskTags
import SunProof.Histogram

/-! Pass from the finite kernel calculation to a bound for any cyclic set. -/
noncomputable section
namespace Sun303516.Mask
open Finset Analytic Real
variable {S : Finset ℕ} {q : ℕ}

theorem collect (m : ℕ) :
    fastSum (fun i => if m &&& i = 0 then slot (block 18 0) i else 0) 256 =
      ∑ q ∈ range size, if m &&& tag q = 0 then tax q else 0 := by
  rw [fastSum_eq]
  have he (i : ℕ) : (if m &&& i = 0 then slot (block 18 0) i else 0) =
      ∑ q ∈ range size, if tag q = i then (if m &&& i = 0 then tax q else 0) else 0 := by
    by_cases h : m &&& i = 0
    · simp only [h,ite_true,slot_sum]
    · simp [h]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_ite_eq,if_pos (mem_range.mpr (show tag q < 256 from enc_bound _))]

theorem fee_zero (hq : size ≤ q) : fee q = 0 := by
  have hf : scale/(q-1) < 257 := by
    have hq' : 262144 ≤ q := hq
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    unfold scale
    omega
  have : 262144 ≤ q := hq
  unfold fee
  rw [if_neg (by omega)]
  omega

theorem fee_bound (h : CyclicSet S) :
    (∑ q ∈ S, fee q) + 36868*257 ≤ cost (block 18 0) (mask S) := by
  rw [cost,collect,fastSum_eq]
  apply Nat.add_le_add_right
  have hu : (∑ q ∈ S, fee q) = ∑ q ∈ S.filter (fun q => q < size), fee q := by
    symm
    exact sum_subset (filter_subset ..) (fun q hq he =>
      fee_zero (le_of_not_gt fun hh => he (mem_filter.mpr ⟨hq,hh⟩)))
  rw [hu,← sum_filter_add_sum_filter_not _ (fun q => q ≤ 23)]
  apply Nat.add_le_add
  · have hs : (S.filter (fun q => q < size)).filter (fun q => q ≤ 23) ⊆ range 24 := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
    refine le_trans ?_ (sum_le_sum_of_subset hs)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨he,hp'⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp he).1
    rw [small,if_neg (mark_small h hm hp'),if_pos (no_clash h hm)]
  · have hs : (S.filter (fun q => q < size)).filter (fun q => ¬ q ≤ 23) ⊆ range size := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp (mem_filter.mp hp).1).2
    refine le_trans ?_ (sum_le_sum_of_subset hs)
    refine sum_le_sum fun p hp => ?_
    obtain ⟨he,hp'⟩ := mem_filter.mp hp
    have hm := (mem_filter.mp he).1
    rw [if_pos (no_clash h hm),tax_prime (h.primes p hm) (lt_of_not_ge hp')]

theorem log_three : log ((3:ℝ)/(3-1)) ≤ 7/16 := by
  have h : log 3 ≤ 1+1/9 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    rw [exp_add]
    have hh : 27/10 < exp 1 := by linarith [exp_one_gt_d9]
    nlinarith only [mul_le_mul hh.le (add_one_le_exp (1/9)) (by norm_num) (exp_pos _).le]
  rw [show (3:ℝ)-1 = 2 by norm_num,log_div (by norm_num) (by norm_num)]
  linarith [log_two_gt_d9]

theorem log_fee (hp : q.Prime) :
    (scale:ℝ) * log ((q:ℝ)/(q-1:ℝ)) ≤ (fee q:ℝ)+257 := by
  by_cases he : q = 3
  · subst q
    norm_num [fee,scale]
    have h := log_three
    norm_num at h
    linarith
  have hq := prime_one hp
  have hq1 : 0 < (q:ℝ)-1 := by linarith
  have hlog : log ((q:ℝ)/(q-1:ℝ)) ≤ 1/((q:ℝ)-1) := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
  rw [mul_one_div,div_le_iff₀ hq1,fee,if_neg he]
  have hd : scale ≤ (scale/(q-1)-256+257)*(q-1) := by
    have hd := Nat.lt_div_mul_add (a:=scale) (show 0 < q-1 by have := hp.two_le; omega)
    have hl : scale/(q-1)+1 ≤ scale/(q-1)-256+257 := by omega
    apply le_trans _ (Nat.mul_le_mul_right _ hl)
    rw [add_mul,one_mul]
    exact hd.le
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hd
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hp.one_le,Nat.cast_one] at ht
  exact_mod_cast ht

theorem small_product (checked : Valid (block 18 0))
    (h : CyclicSet S) (hk : S.card < 36864+4) : D S < 4 := by
  have h0 := checked ⟨mask S,enc_bound _⟩
  change 100*cost (block 18 0) (mask S) ≤ 138*scale at h0
  have hs := fee_bound h
  have hn : 100*((∑ q ∈ S, fee q)+S.card*257) ≤ 138*scale := by omega
  have hr : (100:ℝ)*((∑ q ∈ S, (fee q:ℝ))+(S.card:ℝ)*257) ≤ 138*scale := by exact_mod_cast hn
  have hf : (scale:ℝ)*log (D S) ≤ (∑ q ∈ S, (fee q:ℝ))+(S.card:ℝ)*257 := by
    rw [D,log_prod,mul_sum]
    · have he := sum_le_sum (fun q hq => log_fee (h.primes q hq))
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
      exact he
    · intro p hp
      have h1 := prime_one (h.primes p hp)
      exact ne_of_gt (div_pos (by linarith) (by linarith))
  apply (log_lt_log_iff (D_pos h.primes) (by norm_num : (0:ℝ)<4)).mp
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num [scale] at hr hf ⊢
  linarith only [hr,hf,log_two_gt_d9]

end Sun303516.Mask
