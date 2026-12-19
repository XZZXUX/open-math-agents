import SunProof.HeightReal

/-! Majorize all three factors in the linear p-adic theorem. -/
noncomputable section
namespace Sun303516.Height
open Real Finset Analytic

variable {L u p b Ω : ℝ} {n : ℕ}

theorem exp_budget (hl : 28 ≤ L) (hn : (n:ℝ) ≤ L) {q : Fin n → ℕ}
    (hq : ∀ i, Nat.Prime (q i)) (hle : ∀ i, (q i:ℝ) ≤ 12*L) :
    0 ≤ (∏ i, log (q i:ℝ)) ∧ (∏ i, log (q i:ℝ)) ≤ exp (L * α L) := by
  have h0 (i : Fin n) : 0 ≤ log (q i:ℝ) := log_nonneg (prime_one (hq i)).le
  have hL : 0 < L := by linarith
  refine ⟨prod_nonneg (fun i _ => h0 i),?_⟩
  calc
    _ ≤ ∏ _ : Fin n, exp (α L) := prod_le_prod (fun i _ => h0 i) fun i _ =>
      (log_index hl (by exact_mod_cast (hq i).pos : (0:ℝ) < q i) (by linarith [hle i])).trans (d_exp hl)
    _ = exp (n * α L) := by rw [prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by unfold α; positivity))

theorem cap_weights (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    0 ≤ w + n*log ((n:ℝ)*w+2) ∧ w + n*log ((n:ℝ)*w+2) ≤ 2*u := by
  intro w
  have hL : 0 < L := by linarith
  have hu' := (guard_pos hl).trans_le hu
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hw : 0 ≤ w := by
    unfold w
    linarith only [log_nonneg (by linarith : 1 ≤ 2*b+2),log_nonneg (by linarith : 1 ≤ Ω+2),
      log_nonneg (by linarith : 1 ≤ p+2),log_nonneg (by linarith : 1 ≤ (n:ℝ)+2)]
  have he : (4:ℝ) ≤ exp 2 := by
    have hh := exp_nat_lower 2
    norm_num at hh
    linarith
  have hb1 : log (2*b+2) ≤ u+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp u := one_le_exp_iff.mpr hu'.le
    nlinarith only [hx,hb',he,mul_le_mul_of_nonneg_left he (exp_pos u).le]
  have hΩ1 : log (Ω+2) ≤ L*α L+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp (L*α L) := one_le_exp_iff.mpr (by unfold α; positivity)
    nlinarith only [hx,hΩ',mul_le_mul_of_nonneg_left he (exp_pos (L*α L)).le]
  have hp1 := log_index hl (by positivity : 0 < p+2) (by linarith)
  have hn1 := log_index hl (by positivity : 0 < (n:ℝ)+2) (by linarith)
  have hlog := log_nonneg (by nlinarith : 1 ≤ (n:ℝ)*w+2)
  refine ⟨by positivity,weight_star hl hu hn0 hn hw ?_⟩
  unfold w
  linarith

theorem power_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L))
    {W : ℝ} (hw : 0 ≤ W) (hw' : W ≤ 2*u) :
    (2:ℝ)^(54+24*n) * p * Ω * W^(5+n) ≤ exp (rate L u) := by
  have hu' := (guard_pos hl).trans_le hu
  have hL : 0 < L := by linarith
  have h1 : (2:ℝ)^(54+24*n) ≤ exp ((54+24*L)*(7/10)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    exact mul_le_mul (by linarith) (by linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) (by positivity)
  have h2 : p ≤ exp (d L) := by
    rcases hp.eq_or_lt with he|he
    · rw [← he]; positivity
    exact index_exp hl he (by linarith)
  have h3 : W^(5+n) ≤ exp ((5+L)*β L u) := by
    apply (pow_le_pow_left₀ hw hw' (5+n)).trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    have hh : 1 ≤ 2*u := by unfold guard at hu; nlinarith
    exact mul_le_mul (by linarith) (log_height hl hu) (log_nonneg hh) (by positivity)
  rw [rate,exp_add,exp_add,exp_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hp (by positivity)) hΩ' hΩ (by positivity))
    h3 (by positivity) (by positivity)

theorem full_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    (2:ℝ)^(54+24*n) * p * Ω * (w + n*log ((n:ℝ)*w+2))^(5+n) ≤ exp (rate L u) := by
  obtain ⟨h1,h2⟩ := cap_weights hl hu hn hp hp' hb hb' hΩ hΩ'
  exact power_cap hl hu hn hp hp' hΩ hΩ' h1 h2

theorem total_contra (hl : 28 ≤ L) (hu : guard L ≤ u) :
    2*(log 12 + 12*L * (exp (rate L u) * d L)) < exp u := by
  have hL : 0 < L := by linarith
  have hQ : 12*L ≤ exp (d L) := index_exp hl (by positivity) (by linarith)
  have hd : 0 < d L := by unfold d; positivity
  have he : 1 ≤ exp (rate L u) := one_le_exp_iff.mpr (rate_pos hl hu)
  have h1 : 1 ≤ exp (α L) := one_le_exp_iff.mpr (by unfold α; positivity)
  have h2 : 1 ≤ exp (d L) := one_le_exp_iff.mpr hd.le
  have hp := mul_le_mul hQ (mul_le_mul_of_nonneg_left (d_exp hl) (exp_pos (rate L u)).le)
    (by positivity) (exp_pos (d L)).le
  have h3 : 1 ≤ exp (d L) * (exp (rate L u) * exp (α L)) :=
    one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le he h1)
  have h4 : 24 ≤ exp 4 := by
    have hx := exp_nat_lower 4
    norm_num at hx
    linarith
  apply lt_of_le_of_lt _ (exp_lt_exp.mpr (rate_close hl hu))
  rw [show 4 + d L + α L + rate L u = 4 + (d L + (rate L u + α L)) by ring,
    exp_add,exp_add (d L),exp_add (rate L u)]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12),hp,h3,
    mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ exp (d L) * (exp (rate L u) * exp (α L)))]

end Sun303516.Height
