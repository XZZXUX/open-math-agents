import SunProof.HeightSum
import SunProof.Reduce

/-! Three consecutive shifts give a primitive difference. The smaller
two smoothness cutoffs suffice on the inputs of the p-adic theorem. -/
noncomputable section
namespace Sun303516
open Finset Real Analytic Height

variable {B w J m g x y : ℕ} {L : ℝ}

theorem adjacent_coprime (hc : x.Coprime y) (hy : 2 ∣ y) :
    (x+y/2).Coprime (x+y) := by
  have hf : x.Coprime (y/2) := hc.of_dvd_right (Nat.div_dvd_of_dvd hy)
  have ht : y = y/2+y/2 := by omega
  have hu : x+y = y/2+(x+y/2) := by omega
  rw [hu,Nat.coprime_add_self_right,Nat.coprime_add_self_left]
  exact hf

theorem common_adjacent (hc : x.Coprime y) (hy : 2 ∣ y) :
    (3*(x+y/2)).gcd (x+y) ∣ 3 := by
  have hp := (adjacent_coprime hc hy).symm.of_dvd_left (Nat.gcd_dvd_right (3*(x+y/2)) (x+y))
  exact hp.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)

theorem odd_smooth_frame (c : Chain B 12 2 x y) (hb : 3 ≤ B) (hv : y ≤ x) :
    ∃ a b C : ℕ, 0 < a ∧ 0 < b ∧ 0 < C ∧ a-b = C ∧ a.Coprime b ∧
      a ≤ 12*C ∧ b ≤ 12*C ∧ x+y ≤ 12*C ∧
      a.primeFactors ⊆ Nat.primesLE (2*B) ∧ b.primeFactors ⊆ Nat.primesLE (2*B) ∧
      ∀ p ∈ C.primeFactors, p ≤ 4*B := by
  have hd : 4 ∣ y := (by decide : 4 ∣ 2^12).trans c.high
  have hy := c.pos
  have hx := c.odd.pos
  let d := (3*(x+y/2)).gcd (x+y)
  have hd3 : d ∣ 3 := common_adjacent c.cop (by omega)
  have hdp := Nat.pos_of_dvd_of_pos hd3 (by decide : 0 < 3)
  have hdl := Nat.le_of_dvd (by decide : 0 < 3) hd3
  obtain ⟨a,b,hcop,ha,hb'⟩ := Nat.exists_coprime (3*(x+y/2)) (x+y)
  change 3*(x+y/2) = a*d at ha
  change x+y = b*d at hb'
  have hne : b < a := Nat.lt_of_mul_lt_mul_right (show b*d < a*d by omega)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*d by omega)
  have ha0 := hb0.trans hne
  let C := a-b
  have hc0 : 0 < C := Nat.sub_pos_of_lt hne
  have he : 2*(x+y/4) = C*d := by
    unfold C
    rw [Nat.sub_mul]
    omega
  have h1 : 2*(x+y/4) ≤ C*3 := he.le.trans (Nat.mul_le_mul_left _ hdl)
  have h2 : a ≤ 3*(x+y/2) := by rw [ha]; exact Nat.le_mul_of_pos_right _ hdp
  have h3 : b ≤ x+y := by rw [hb']; exact Nat.le_mul_of_pos_right _ hdp
  refine ⟨a,b,C,ha0,hb0,hc0,rfl,hcop,by omega,by omega,by omega,?_,?_,?_⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show a ∣ 3*(x+y/2) from ⟨_,ha⟩)
    refine Nat.mem_primesLE.mpr ⟨?_,hp'⟩
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 3) hh).trans (by omega)
    · have ht := c.bounds 1 (by decide) p hp' (by simpa using hh)
      simp only [pow_one] at ht
      omega
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show b ∣ x+y from ⟨_,hb'⟩)
    have ht := c.bounds 0 (by decide) p hp' (by simpa using hp0)
    simp only [pow_zero,mul_one] at ht
    exact Nat.mem_primesLE.mpr ⟨by omega,hp'⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show C ∣ 2*(x+y/4) from ⟨_,he⟩)
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 2) hh).trans (by omega)
    · have ht := c.bounds 2 (by decide) p hp' (by norm_num; exact hh)
      norm_num at ht
      omega

theorem Setup.height (h : Setup m g x y) (est : Estimate)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L) :
    ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧ Height.bound C < Height.guard L := by
  have c := h.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)
  obtain ⟨a,b,C,ha,hb',hc,he,hcop,ha',hb'',hx,hA,hB',hC⟩ :=
    odd_smooth_frame c hb h.y_le
  refine ⟨C,hc,hx,primitive_difference est hl (by omega) hp
    (by push_cast; linarith) ha hb' hc he hcop ha' hb'' hA hB' ?_⟩
  intro p hp'
  exact le_trans (by exact_mod_cast hC p hp' : (p:ℝ) ≤ 4*B) hn

theorem height_card {C : ℕ} (hc : 0 < C) (hx : 0 < x) (hxy : x+y ≤ 12*C) :
    (x.primeFactors.card:ℝ) ≤ exp (Height.bound C) := by
  have hh : 2^x.primeFactors.card ≤ x := by
    have h1 : (∏ _p ∈ x.primeFactors, 2) ≤ ∏ p ∈ x.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [prod_const] at h1
    exact h1.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  have he : (2:ℝ)^x.primeFactors.card ≤ 12*(C:ℝ) := by
    exact_mod_cast (show 2^x.primeFactors.card ≤ 12*C by omega)
  have ht := log_le_log (by positivity) he
  rw [exp_bound hc]
  rw [log_pow] at ht
  have hi : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [ht,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) x.primeFactors.card)]

end Sun303516
