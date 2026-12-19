import SunProof.Abel

/-! Truncate an arbitrary finite cyclic set. There is no cutoff assumption
on the sizes of its primes, only on their count. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {P S : Finset ℕ} {T : ℝ}

theorem D_step (_h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    D (insert p S) - D S = D (insert p S) / p := by
  have hp' := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p-1 := by linarith
  rw [show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D]]
  field_simp
  ring

theorem D_tail (h : Primes S) (hs : P ⊆ S) :
    D S - D P ≤ D S * ∑ p ∈ S \ P, 1/(p:ℝ) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have : P = ∅ := subset_empty.mp hs
    simp [this]
  | @insert p S hn ih =>
    have hp := h p (mem_insert_self ..)
    have ho := h.sub (subset_insert p S)
    have hd := D_mono h (subset_insert p S)
    by_cases he : p ∈ P
    · let Q := P.erase p
      have hq : Q ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs (mem_erase.mp hh).2)).resolve_left (mem_erase.mp hh).1
      have hx : P = insert p Q := (insert_erase he).symm
      have heq : insert p S \ P = S \ Q := by
        ext a
        by_cases ha : a = p
        · simp [ha,hn,he]
        · simp [ha,Q]
      have hf := mul_le_mul_of_nonneg_left (ih ho hq)
        (by have := prime_one hp; have : 0 < (p:ℝ)-1 := by linarith
            positivity : 0 ≤ (p:ℝ)/(p-1:ℝ))
      rw [heq,hx,show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D],
        show D (insert p Q) = (p:ℝ)/(p-1:ℝ)*D Q by rw [D,prod_insert (notMem_erase _ _),D]]
      linarith only [hf]
    · have hq : P ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs hh)).resolve_left fun eq => he (eq ▸ hh)
      have heq : insert p S \ P = insert p (S \ P) := by
        ext a
        by_cases ha : a = p <;> simp [ha,he]
      have hf := (ih ho hq).trans (mul_le_mul_of_nonneg_right hd (by positivity))
      rw [heq,sum_insert (by simp [hn]),mul_add,mul_one_div]
      linarith only [hf,D_step ho hp hn]

theorem D_filter (h : Primes S) (f : ℕ → Prop) [DecidablePred f] (hT : 0 ≤ T)
    (hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ T) :
    D S * (1 - (S.card:ℝ)*T) ≤ D (S.filter f) := by
  have ha : S \ S.filter f ⊆ S := sdiff_subset
  have hh : (∑ p ∈ S \ S.filter f, 1/(p:ℝ)) ≤ (S.card:ℝ)*T := by
    refine (sum_le_sum (fun p hp => hf p (ha hp) (by
      intro he; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ha hp,he⟩)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ha) hT
  have hd := (D_tail h (filter_subset f S)).trans (mul_le_mul_of_nonneg_left hh (D_pos h).le)
  linarith

theorem CyclicSet.with_tail (h : CyclicSet S) (ht : 20 ≤ T)
    (hk : (S.card:ℝ) ≤ exp (T-10)) : 999/1000 * D S ≤ 37+17*log (T/15) := by
  let f := fun p : ℕ => log p ≤ T
  have hb := (h.sub (filter_subset f S)).product_le ht (fun p hp => (mem_filter.mp hp).2)
  have hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ exp (-T) := by
    intro p hp hh
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le hp0).mp (le_of_not_ge hh))
  have hd := (D_filter h.primes f (exp_pos (-T)).le hf).trans hb
  have hh : (S.card:ℝ) * exp (-T) ≤ 1/1000 := by
    apply le_trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    rw [← exp_add,show T-10 + -T = -10 by ring,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hx := exp_nat_lower 10
    norm_num at hx
    linarith
  rw [mul_comm (999/1000:ℝ)]
  exact (mul_le_mul_of_nonneg_left (show (999:ℝ)/1000 ≤ 1 - S.card * exp (-T) by linarith) (D_pos h.primes).le).trans hd

theorem CyclicSet.large_tail (h : CyclicSet S) (hu : 140 ≤ D S) :
    exp (3*(D S)^2/10-10) < (S.card:ℝ) := by
  let t := 3*(D S)^2/10
  have ht : 20 ≤ t := by unfold t; nlinarith
  by_contra! hs
  have hh := h.with_tail ht hs
  have hp := D_pos h.primes
  have hq : log (t/15) = log 392 + 2*log (D S/140) := by
    rw [show t/15 = 392 * (D S/140)^2 by unfold t; ring,
      log_mul (by norm_num) (by positivity),log_pow]
    norm_num
  have hlog : log 392 ≤ 6 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have hx := Real.exp_one_gt_d9
    have he : (271/100:ℝ)^6 ≤ exp (↑(6:ℕ)) := by
      rw [← mul_one (↑(6:ℕ):ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at he
    linarith
  rw [hq] at hh
  linarith [log_le_sub_one_of_pos (by positivity : 0 < D S/140)]

end Sun303516.Analytic
