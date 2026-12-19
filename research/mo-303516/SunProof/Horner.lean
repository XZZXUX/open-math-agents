import SunProof.Binomial

/-! Horner evaluation starting at low precision. If 2^d divides T,
each step gains d bits. Only the first R coefficients are needed. -/
namespace Sun303516.Dyadic
open Finset

def horner (F T d R : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let M := 2^(d*(i+1))
    (F/(R-i) + T%M * horner F T d R i) % M

def segment (F T a i : ℕ) := ∑ j ∈ range i, F/(a+j+1)*T^j

theorem segment_succ (F T a i : ℕ) :
    segment F T a (i+1) = F/(a+1)+T*segment F T (a+1) i := by
  rw [segment,segment,sum_range_succ',mul_sum,add_comm]
  simp only [Nat.add_zero,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show a+(j+1)=a+1+j by omega,pow_succ T j]
  ring

variable {N d R J T i : ℕ}

theorem lift_mod {x y n t m : ℕ} (ht : t ∣ T) (he : x ≡ y [MOD n])
    (hm : m ∣ t*n) : T*x ≡ T*y [MOD m] :=
  (he.mul_left' T).of_dvd (hm.trans (Nat.mul_dvd_mul ht (dvd_refl n)))

theorem horner_correct (F : ℕ) (ht : 2^d ∣ T) (hi : i ≤ R) :
    horner F T d R i ≡ segment F T (R-i) i [MOD 2^(d*i)] := by
  induction i with
  | zero => simp [segment,horner,Nat.ModEq]
  | succ i ih =>
    have hl : T*horner F T d R i ≡ T*segment F T (R-i) i [MOD 2^(d*(i+1))] :=
      lift_mod ht (ih (by omega)) (by rw [← pow_add,show d*(i+1)=d+d*i by ring])
    rw [horner,segment_succ,show R-(i+1)+1=R-i by omega]
    exact (Nat.mod_modEq ..).trans
      (Nat.ModEq.add_left _ (((Nat.mod_modEq ..).mul_right _).trans hl))

theorem horner_reduce (ht : 2^d ∣ T) (hr : N ∣ 2^(d*R)) (hj : R ≤ J) :
    horner J.factorial T d R R ≡ polynomial J T [MOD N] := by
  have h1 := (horner_correct J.factorial ht (le_refl R)).of_dvd hr
  simp only [Nat.sub_self,segment,zero_add] at h1
  have h2 (j : ℕ) : J.factorial/(R+j+1)*T^(R+j) ≡ 0 [MOD N] := by
    rw [Nat.modEq_zero_iff_dvd]
    apply dvd_mul_of_dvd_right
    have hn : N ∣ T^R := hr.trans (by
      obtain ⟨a,ha⟩ := ht
      rw [ha,pow_mul,mul_pow]
      exact dvd_mul_right _ _)
    exact hn.trans (Nat.pow_dvd_pow T (Nat.le_add_right R j))
  have h3 := sum_modeq (range (J-R)) (fun j _ => h2 j)
  have h4 : polynomial J T = (∑ j ∈ range R, J.factorial/(j+1)*T^j) +
      ∑ j ∈ range (J-R), J.factorial/(R+j+1)*T^(R+j) := by
    rw [polynomial,← sum_range_add,Nat.add_sub_of_le hj]
  rw [h4]
  simpa using h1.add h3.symm

end Sun303516.Dyadic
