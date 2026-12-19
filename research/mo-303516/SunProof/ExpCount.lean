import SunProof.Count

/-! Uniform upper estimates for the counting function, with explicit cutoffs. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S : Finset ℕ} {N z : ℕ} {t : ℝ}

theorem exp_nat_lower (n : ℕ) : (27/10:ℝ)^n ≤ exp n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

theorem exp_nat_upper (n : ℕ) : exp n ≤ (11/4:ℝ)^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

theorem CyclicSet.D_le (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N) (hN : 0 < N) :
    D S ≤ log N + 5 := by
  by_cases he : N < 2
  · have he' : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact (not_le.mpr he) ((h.primes p hp).two_le.trans (Nat.mem_primesLE.mp (hs hp)).1)
    rw [he',show N = 1 by omega]
    norm_num [D]
  have hsub : insert 2 S ⊆ Nat.primesLE N :=
    insert_subset (Nat.mem_primesLE.mpr ⟨le_of_not_gt he,Nat.prime_two⟩) hs
  have hd := (D_mono (all_prime N) hsub).trans (product_all hN)
  rw [show D (insert 2 S) = 2*D S by rw [D,prod_insert h.odd,D]; norm_num] at hd
  linarith

theorem CyclicSet.core_count (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N)
    (hz : 0 < z) (hzN : z ≤ N) :
    ((S.filter (fun n => z < n)).card:ℝ) * D S * (log z)^2 ≤
    4 * (log N + 5) * ((N:ℝ)+3*(z:ℝ)^2) := by
  have hN := hz.trans_le hzN
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  calc
    _ = ((S.filter (fun n => z < n)).card:ℝ) * ((log z)^2 * D S) := by ring
    _ ≤ ((S.filter (fun n => z < n)).card:ℝ) * (4*(log N + 5)*G S z) := by
      exact mul_le_mul_of_nonneg_left (G_lower hs h.odd hzN hN) (by positivity)
    _ = 4*(log N+5)*(((S.filter (fun n => z < n)).card:ℝ)*G S z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.sift hs hz) (by positivity)

def cutoff (t : ℝ) := ⌊exp t⌋₊

theorem cutoff_pos (ht : 0 ≤ t) : 0 < cutoff t :=
  (Nat.le_floor_iff (exp_pos t).le).mpr (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr ht)

theorem bounded_iff (h : Primes S) : S ⊆ Nat.primesLE (cutoff t) ↔ ∀ p ∈ S, log p ≤ t := by
  constructor
  · intro hs p hp
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mpr
      ((Nat.le_floor_iff (exp_pos t).le).mp (Nat.mem_primesLE.mp (hs hp)).1)
  · intro hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (exp_pos t).le).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mp (hs p hp)),h p hp⟩

theorem log_cutoff (ht : 0 ≤ t) : log (cutoff t) ≤ t := by
  have hn := cutoff_pos ht
  exact (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < cutoff t)).mpr (Nat.floor_le (exp_pos t).le)

theorem half_lb (ht : 20 ≤ t) : 10000 ≤ exp (t/2) := by
  apply le_trans _ (exp_le_exp.mpr (show (↑(10:ℕ):ℝ) ≤ t/2 by norm_num; linarith))
  exact le_trans (by norm_num) (exp_nat_lower 10)

theorem half_bound (ht : 20 ≤ t) : (t-5)^2 ≤ exp (t/2) := by
  have hh : (10000:ℝ) ≤ exp 10 := by
    convert half_lb (t:=20) (by norm_num) using 2; norm_num
  have hh' : (100:ℝ) ≤ exp 5 := by
    have he : exp 10 = exp 5 * exp 5 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 5]
  have hq := mul_le_mul hh' (Real.add_one_le_exp (t/4-5)) (by linarith) (exp_pos 5).le
  rw [← exp_add,show 5 + (t/4-5) = t/4 by ring] at hq
  have hq' : t-5 ≤ exp (t/4) := by linarith
  apply (pow_le_pow_left₀ (by linarith) hq' 2).trans
  rw [sq,← exp_add,show t/4+t/4=t/2 by ring]

theorem choose_z (ht : 20 ≤ t) : ∃ z : ℕ, 0 < z ∧ z ≤ cutoff t ∧
    (t-5)/2 ≤ log z ∧ (z:ℝ) ≤ exp (t/2)/10 := by
  let z := cutoff ((t-5)/2) + 1
  have hl : exp ((t-5)/2) ≤ (z:ℝ) := by
    unfold z cutoff
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hh : 11 ≤ exp (5/2) := by
    have h5 : (121:ℝ) ≤ exp (↑(5:ℕ)) := (by norm_num : (121:ℝ) ≤ (27/10:ℝ)^5).trans (exp_nat_lower 5)
    have he : exp (↑(5:ℕ)) = exp (5/2) * exp (5/2) := by rw [← exp_add]; norm_num
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [he] at h5
    rw [sq (exp _)]
    norm_num; exact h5
  have hu : (z:ℝ) ≤ exp (t/2)/10 := by
    have he : exp ((t-5)/2)*11 ≤ exp (t/2) := by
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← exp_add, show (t-5)/2+5/2=t/2 by ring]
    have hc : (z:ℝ) ≤ exp ((t-5)/2)+1 := by
      unfold z cutoff
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (exp_pos _).le) _
    linarith [half_lb ht]
  have hpos : 0 < z := Nat.succ_pos _
  refine ⟨z,hpos,(Nat.le_floor_iff (exp_pos t).le).mpr ?_,?_,hu⟩
  · linarith [exp_le_exp.mpr (show t/2 ≤ t by linarith),exp_pos t]
  · rw [← exp_le_exp,exp_log (by positivity)]; exact hl


theorem CyclicSet.count_bound (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ)*D S*(t-5)^2 ≤ 17*(t+5)*exp t := by
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨z,hz,hzN,hz1,hz2⟩ := choose_z ht
  have hn := cutoff_pos ht0
  have he : (cutoff t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hE : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hl := log_cutoff ht0
  have hd := D_pos h.primes
  have hs' := (bounded_iff h.primes).mpr hs
  have hD := (h.D_le hs' hn).trans (add_le_add_left hl 5)
  let B := S.filter fun n => z < n
  let C := S.filter fun n => ¬ z < n
  have hb : ((B.card:ℝ)*D S*((t-5)/2)^2) ≤ 4*(t+5)*(103/100*exp t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hz1 2)
      (by positivity)) ?_
    have hc := h.core_count hs' hz hzN
    refine hc.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    nlinarith only [he, hE, pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) hz2 2]
  have hC : C.card ≤ z := by
    have hsub : C ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(h.primes p hp).one_le,le_of_not_gt hq⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hc : (C.card:ℝ)*D S*(t-5)^2 ≤ (t+5)*exp t/10 := by
    have hc' : (C.card:ℝ) ≤ exp (t/2)/10 :=
      le_trans (by exact_mod_cast hC : (C.card:ℝ) ≤ z) hz2
    calc
      _ ≤ (exp (t/2)/10)*(t+5)*exp (t/2) :=
        mul_le_mul (mul_le_mul hc' hD hd.le (by positivity)) (half_bound ht)
          (sq_nonneg _) (by positivity)
      _ = (t+5)*(exp (t/2)*exp (t/2))/10 := by ring
      _ = _ := by rw [hE]
  have hsplit : S.card = B.card + C.card := (card_filter_add_card_filter_not (fun n => z < n)).symm
  rw [hsplit,Nat.cast_add]
  linarith only [hb,hc,show 0 ≤ (t+5)*exp t by positivity]

theorem CyclicSet.count_neg_exp (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ) * D S * exp (-t) ≤ 17*(t+5)/(t-5)^2 := by
  have h5 : 0 < t-5 := by linarith
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact h.count_bound ht hs

end Sun303516.Analytic
