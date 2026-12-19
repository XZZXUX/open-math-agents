import SunProof.FourierBasic
import SunProof.Weights

/-! The one-prime step: lose residue 0, and also residue 1 for p in S. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate

variable {A S : Finset ℕ} {p n : ℕ}

def unitsPrime (p : ℕ) := (range p).erase 0

theorem frac_mod (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/p = (↑(n%p):ℝ)/p + (↑(n/p):ℝ) := by
  have hh : (n:ℝ) = ↑(n%p) + p * (↑(n/p):ℝ) := by exact_mod_cast (Nat.mod_add_div n p).symm
  have hp' : 0 < (p:ℝ) := by positivity
  field_simp
  linarith

theorem phase_frac_ne (hp : 0 < p) (h : ¬ p ∣ n) : phase ((n:ℝ)/p) ≠ 1 := by
  rw [frac_mod n p hp,phase_period,ne_eq,phase_one_iff]
  have hm : 0 < n%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have hp' : 0 < (p:ℝ) := by positivity
  rintro ⟨u,he⟩
  have he1 : (0:ℝ) < u := by rw [← he]; positivity
  have he2 : (u:ℝ) < 1 := by
    rw [← he,div_lt_one hp']; exact_mod_cast Nat.mod_lt n hp
  have : (0:ℤ) < u := by exact_mod_cast he1
  have : u < (1:ℤ) := by exact_mod_cast he2
  omega

theorem frac_zero (hp : 0 < p) (h : ¬ p ∣ n) :
    ∑ b ∈ range p, phase ((n:ℝ)*b/p) = 0 := by
  have hp' : 0 < (p:ℝ) := by positivity
  have he (b : ℕ) : phase ((n:ℝ)*b/p) = phase ((n:ℝ)/p)^b := by
    rw [← phase_nat]; congr 1; ring
  simp_rw [he]
  rw [geom_sum_eq (phase_frac_ne hp h),← phase_nat, mul_div_cancel₀ _ hp'.ne',
    phase_natCast,sub_self,zero_div]

theorem F_avoid (t : ℝ) (hp : 0 < p) (r : ℕ)
    (ha : ∀ n ∈ A, r ≤ n ∧ ¬ p ∣ n-r) :
    ∑ b ∈ range p, F A (t+(b:ℝ)/p) * conj (phase ((r:ℝ)*b/p)) = 0 := by
  simp only [F,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hne,hnd⟩ := ha n hn
  have he (b : ℕ) :
      phase (t+(b:ℝ)/p)^n * conj (phase ((r:ℝ)*b/p)) =
      phase t ^n * phase ((↑(n-r):ℝ)*b/p) := by
    rw [← phase_nat,← phase_sub,← phase_nat,← phase_add,Nat.cast_sub hne]
    congr 1
    ring
  simp_rw [he]
  rw [← mul_sum,frac_zero hp hnd,mul_zero]

theorem F_avoid_zero (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, ¬ p ∣ n) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p)) = - F A t := by
  have he := F_avoid (A:=A) t hp 0 (fun n hn => ⟨Nat.zero_le _,by simpa using ha n hn⟩)
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_zero,zero_mul,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem F_avoid_one (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p) * conj (phase ((b:ℝ)/p))) = - F A t := by
  have he := F_avoid t hp 1 ha
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem mass (hp : Nat.Prime p) :
    (∑ b ∈ unitsPrime p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*((p:ℝ)-2) := by
  have he := frac_zero hp.pos (show ¬ p ∣ 1 from hp.not_dvd_one)
  simp only [Nat.cast_one,one_mul] at he
  have hre := congrArg Complex.re he
  rw [Complex.re_sum,Complex.zero_re] at hre
  have ha (b : ℕ) : ‖1+conj (phase ((b:ℝ)/p))‖^2 = 2+2*(phase ((b:ℝ)/p)).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,Complex.norm_conj,norm_phase,one_mul]
    simp only [starRingEnd_apply,star_star]
    ring
  have hb : (∑ b ∈ range p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*(p:ℝ) := by
    simp_rw [ha]
    rw [sum_add_distrib,← mul_sum,hre,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [← sum_erase_add _ _ (mem_range.mpr hp.pos),ha] at hb
  simp only [Nat.cast_zero,zero_div,phase_zero,Complex.one_re] at hb
  unfold unitsPrime
  linarith

theorem local_sieve (t : ℝ) (hp : Nat.Prime p) (h2 : 2 ∉ S)
    (ha : ∀ n ∈ A, ¬ p ∣ n)
    (hb : p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    factor S p * ‖F A t‖^2 ≤ ∑ b ∈ unitsPrime p, ‖F A (t+(b:ℝ)/p)‖^2 := by
  have hz := F_avoid_zero t hp.pos ha
  rw [factor]
  split_ifs with hs
  · have hp2 : (2:ℝ) < p := by
      exact_mod_cast (lt_of_le_of_ne hp.two_le (by rintro rfl; contradiction))
    have h := complex_cauchy (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
      (fun b => 1+conj (phase ((b:ℝ)/p)))
    simp only [mass hp,mul_add,mul_one,sum_add_distrib,hz,F_avoid_one t hp.pos (hb hs)] at h
    rw [← neg_add,← two_mul,norm_neg,norm_mul,Complex.norm_ofNat] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  · have h := complex_card (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
    rw [hz,norm_neg,unitsPrime,card_erase_of_mem (mem_range.mpr hp.pos),card_range,
      Nat.cast_sub hp.one_le,Nat.cast_one] at h
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (sub_pos.mpr (prime_one hp)),mul_comm]
    exact h

end Sun303516.Analytic
