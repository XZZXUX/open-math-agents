import SunProof.HeightReal
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Finite prime supports, estimates for valuations, and a problem-independent
interface to the explicit linear-forms theorem. -/
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic

def Estimate : Prop := ∀ {L u : ℝ} {n p B : ℕ} {q a b : Fin n → ℕ},
  28 ≤ L → guard L ≤ u → 2 ≤ n → (n:ℝ) ≤ L →
  p.Prime → (p:ℝ) ≤ 12*L → Function.Injective q → (∀ i, (q i).Prime) →
  (∀ i, (q i:ℝ) ≤ 12*L) → (∀ i, ¬ p ∣ q i) → 2 ≤ B → (B:ℝ) ≤ exp u →
  (∀ i, a i ≤ B) → (∀ i, b i ≤ B) → (∏ i, q i ^ a i) ≠ (∏ i, q i ^ b i) →
  (padicValInt p ((∏ i, (q i:ℤ) ^ a i) - ∏ i, (q i:ℤ) ^ b i):ℝ) ≤ exp (rate L u)

variable {x y p C : ℕ} {L u : ℝ} {S : Finset ℕ}

theorem factorization_eq (hx : 0 < x) :
    x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
  rw [← prod_attach]
  exact Nat.prod_primeFactors_coe_pow_factorization hx.ne'

theorem product_on (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    (∏ p ∈ S, p ^ x.factorization p) = x := by
  apply Eq.trans _ (factorization_eq hx).symm
  symm
  refine prod_subset hs ?_
  intro p _ he
  rw [show x.factorization p = 0 by
    by_cases hp : p.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => he (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩))
    · exact Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]

theorem exponent_le (hp : p.Prime) (hx : 0 < x) (hc : x ≤ 12*C) :
    (x.factorization p:ℝ) ≤ 2*log (12*(C:ℝ)) := by
  have he : 2^x.factorization p ≤ 12*C :=
    (Nat.pow_le_pow_left hp.two_le _).trans ((Nat.le_of_dvd hx (Nat.ordProj_dvd x p)).trans hc)
  have hh := log_le_log (by positivity : (0:ℝ) < 2^x.factorization p) (by exact_mod_cast he :
    (2:ℝ)^x.factorization p ≤ 12*C)
  rw [log_pow] at hh
  have hk : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [hh,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) (x.factorization p))]

def bound (C : ℕ) := log (2*log (12*(C:ℝ)))

theorem two_height (hc : 0 < C) : 2 ≤ 2*log (12*(C:ℝ)) := by
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hh : 1 ≤ log (12*(C:ℝ)) := (le_log_iff_exp_le (by positivity)).mpr
    (by linarith [exp_one_lt_d9])
  linarith

theorem exp_bound (hc : 0 < C) : exp (bound C) = 2*log (12*(C:ℝ)) :=
  exp_log (by linarith [two_height hc])

theorem factor_sum (hc : 0 < C) :
    log (C:ℝ) = ∑ p ∈ C.primeFactors, (C.factorization p:ℝ) * log (p:ℝ) := by
  have he : (C:ℝ) = ∏ p ∈ C.primeFactors, (p:ℝ)^C.factorization p := by
    exact_mod_cast factorization_eq hc
  rw [he,log_prod]
  · simp only [log_pow]
  · intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

theorem fin_product (hx : 0 < x) (hs : x.primeFactors ⊆ S) :
    (∏ i : Fin S.card, ((S.equivFin.symm i).val)^x.factorization ((S.equivFin.symm i).val)) = x := by
  refine Eq.trans ?_ (product_on hx hs)
  rw [← prod_attach S]
  exact Fintype.prod_equiv S.equivFin.symm _ (fun p : S => p.val ^ x.factorization p.val)
    (fun _ => rfl)

theorem factor_bound (est : Estimate)
    (hl : 28 ≤ L) (hu : guard L ≤ bound C)
    (hc : 0 < C) (hp : p.Prime) (hp' : (p:ℝ) ≤ 12*L)
    (hx : 0 < x) (hy : 0 < y) (hxy : x-y = C) (hx' : x ≤ 12*C) (hy' : y ≤ 12*C)
    (hs : Primes S) (hS : ∀ q ∈ S, (q:ℝ) ≤ 12*L) (hpS : p ∉ S)
    (hcard : 2 ≤ S.card) (hcard' : (S.card:ℝ) ≤ L)
    (hxS : x.primeFactors ⊆ S) (hyS : y.primeFactors ⊆ S) :
    (C.factorization p:ℝ) ≤ exp (rate L (bound C)) := by
  let q : Fin S.card → ℕ := fun i => (S.equivFin.symm i).val
  let a := fun i => x.factorization (q i)
  let b := fun i => y.factorization (q i)
  have hqi : Function.Injective q := Subtype.val_injective.comp S.equivFin.symm.injective
  have hmem (i) : q i ∈ S := (S.equivFin.symm i).property
  have hq (i) := hs _ (hmem i)
  have hne (i) : ¬p ∣ q i := by
    intro hd
    have he := ((hq i).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    exact hpS (he.symm ▸ hmem i)
  let B := ⌊2*log (12*(C:ℝ))⌋₊
  have hB : 2 ≤ B := Nat.le_floor (by push_cast; exact two_height hc)
  have hB' : (B:ℝ) ≤ exp (bound C) := by
    rw [exp_bound hc]
    exact Nat.floor_le (by linarith [two_height hc])
  have ha (i) : a i ≤ B := Nat.le_floor (exponent_le (hq i) hx hx')
  have hb (i) : b i ≤ B := Nat.le_floor (exponent_le (hq i) hy hy')
  have h1 : (∏ i, q i ^ a i) = x := fin_product hx hxS
  have h2 : (∏ i, q i ^ b i) = y := fin_product hy hyS
  have h3 := est hl hu hcard hcard' hp hp' hqi hq (fun i => hS _ (hmem i)) hne hB hB' ha hb
    (by rw [h1,h2]; omega)
  have h4 : ((∏ i, (q i:ℤ)^a i) - ∏ i, (q i:ℤ)^b i) = (C:ℤ) := by
    have he : (∏ i, q i ^ a i) - (∏ i, q i ^ b i) = C := by rw [h1,h2,hxy]
    have hle : (∏ i, q i ^ b i) ≤ (∏ i, q i ^ a i) := by rw [h1,h2]; omega
    exact_mod_cast (by rw [← Int.natCast_sub hle,he] :
      ((∏ i, q i ^ a i : ℕ):ℤ) - ((∏ i, q i ^ b i : ℕ):ℤ) = (C:ℤ))
  rw [h4,padicValInt.of_nat,← Nat.factorization_def C hp] at h3
  exact h3

end Sun303516.Height
