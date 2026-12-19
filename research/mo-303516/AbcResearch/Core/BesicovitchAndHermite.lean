import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Star
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic
/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/

/-!
# 모듈 25A: 임의 차원 $n$ Baker 정리의 3대 핵심 엔진 (Siegel · Besicovitch · Real Hermite)

이 모듈은 임의의 $n \ge 2$개의 서로 다른 소수 $q_1, \dots, q_n$에 대한 **무조건부 Baker $n$-로그 정리**
(`ArchimedeanNLogBaker`)를 복소해석학·대수군·Kummer 이론 없이 순수 실해석학과 초등 대수학만으로
증명하기 위한 3가지 독립 엔진을 `sorry` 없이 완벽히 형식화한다:

1. **Siegel 보조정리 (`siegel_lemma_int`)**:
   $E \times N$ 정수 행렬 ($1 \le E$, $2E \le N$, 항목 절댓값 $\le M$)에 대해 비자명 정수해
   $p \neq 0$, $|p_j| \le 2 N M$의 존재를 순수 비둘기집 원리(`Fintype.exists_ne_map_eq_of_card_lt`)로 증명.

2. **Besicovitch 제곱근 선형독립성 및 정수 노름 엔진 (`besicovitch_linear_indep`, `besicovitch_norm_ge_one`)**:
   서로 다른 소수 $q_0, \dots, q_{n-1}$에 대해 합성곱 환 $\mathbb{Z}[\sqrt{q_0}, \dots, \sqrt{q_{n-1}}]$를
   구체적 함수 공간 `(Fin n → Bool) → ℤ`로 직접 구성하고:
   - 부호 반전 곱에 의한 귀납법으로 노름이 정확히 정수임을 증명 (`besicovitch_norm_is_int`),
   - 홀수 소수 $q_k$에 대한 reduced 2차 확대 환(4줄 nilpotent-free 귀납법)과 무한강하법으로
     $\{\sqrt{\prod q_i^{\varepsilon_i}}\}_{\varepsilon}$의 $\mathbb{Z}$-선형독립성을 증명 (`besicovitch_linear_indep`),
   - 비자명 원소의 $2^n$개 켤레 곱 절댓값이 $\ge 1$임을 도출 (`besicovitch_norm_ge_one`).

3. **순수 실해석학 1차원 Hermite 보간 및 Rolle 나머지 엔진 (`hermite_interp_bound`)**:
   - 중복도 합 $\ge N + 1$인 영점들로부터 `iteratedDeriv N g ξ = 0`을 뽑는 일반화 Rolle 정리
     (`exists_iteratedDeriv_eq_zero_of_mult_zeros`),
   - 명시적 Hermite-Lagrange 다항식 $Q(t) = \sum_{i=0}^{h-1} L_i(t)^\Delta T_i(t)$와 $\ell^1$ 계수 노름을
     통한 순수 실수 보간 오차 상계:
     $$|f(x)| \le \frac{(2h)^S}{S!} \sup_{\xi \in [0, 2h]} |f^{(S)}(\xi)|
       + (4h)^{S + 2} \max_{i, s} |f^{(s)}(x_i)|.$$
-/

namespace AbcResearch

open Finset

/-! ## 1. 비둘기집 Siegel 보조정리 (`siegel_lemma_int`) -/

/-- **정리 25A.1 (정수 Siegel 보조정리)**:
`E × N` 정수 행렬 `A` (`1 ≤ E`, `2 * E ≤ N`, `∀ i j, |A i j| ≤ M`, `1 ≤ M`)에 대해
`∃ p : Fin N → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ 2 * N * M) ∧ (∀ i, ∑ j, A i j * p j = 0)`. -/
theorem siegel_lemma_int {E N : ℕ} (A : Fin E → Fin N → ℤ) {M : ℕ}
    (hE : 1 ≤ E) (hEN : 2 * E ≤ N) (hM : 1 ≤ M)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ)) :
    ∃ p : Fin N → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ (2 * N * M : ℤ)) ∧
      (∀ i, ∑ j : Fin N, A i j * p j = 0) := by
  have hN_pos : 1 ≤ N := by omega
  set H : ℕ := 2 * N * M
  have hH_pos : 1 ≤ H := by
    have : 1 ≤ N * M := Nat.mul_pos hN_pos hM
    dsimp [H]; nlinarith
  set Bsum : ℕ := N * H * M
  -- 각 행의 합은 [-Bsum, Bsum] 에 속하므로 쉬프트 + Bsum 하여 Fin (2 * Bsum + 1) 로 보낸다
  have hsum_bound : ∀ (x : Fin N → Fin (H + 1)) (i : Fin E),
      |∑ j : Fin N, A i j * ((x j).val : ℤ)| ≤ (Bsum : ℤ) := by
    intro x i
    calc
      |∑ j : Fin N, A i j * ((x j).val : ℤ)|
          ≤ ∑ j : Fin N, |A i j * ((x j).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, ((M : ℤ) * (H : ℤ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (x j).val)]
          have hx_le : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
          exact mul_le_mul (hA i j) hx_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℤ) * ((M : ℤ) * (H : ℤ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (Bsum : ℤ) := by dsimp [Bsum]; push_cast; ring
  let Φ : (Fin N → Fin (H + 1)) → (Fin E → Fin (2 * Bsum + 1)) := fun x i =>
    ⟨((∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ)).toNat, by
      have hb := hsum_bound x i
      have hlo : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
        linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      have hhi : (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) ≤ (2 * Bsum : ℤ) := by
        linarith [le_abs_self (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      omega⟩
  have hcard_lt : Fintype.card (Fin E → Fin (2 * Bsum + 1)) <
      Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have hbase : 2 * Bsum + 1 < (H + 1) ^ 2 := by
      have heq : 2 * Bsum = H * H := by dsimp [Bsum, H]; ring
      nlinarith only [heq, hH_pos]
    calc
      (2 * Bsum + 1) ^ E < ((H + 1) ^ 2) ^ E := Nat.pow_lt_pow_left hbase (by omega)
      _ = (H + 1) ^ (2 * E) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hEN
  rcases Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt with ⟨x, y, hxy_ne, hΦ_eq⟩
  refine ⟨fun j => ((x j).val : ℤ) - ((y j).val : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hxy_ne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    have hx : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
    have hy : ((y j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
    have hH_eq : (H : ℤ) = (2 * N * M : ℤ) := by dsimp [H]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (x j).val, Nat.cast_nonneg (α := ℤ) (y j).val]
  · intro i
    have hi : (Φ x i).val = (Φ y i).val := congrArg (fun f => (f i).val) hΦ_eq
    dsimp only [Φ] at hi
    have hbx := hsum_bound x i
    have hby := hsum_bound y i
    have hnnx : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
    have hnny : 0 ≤ (∑ j : Fin N, A i j * ((y j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((y j).val : ℤ))]
    have hsum_eq : ∑ j : Fin N, A i j * ((x j).val : ℤ) =
        ∑ j : Fin N, A i j * ((y j).val : ℤ) := by omega
    calc
      ∑ j : Fin N, A i j * (((x j).val : ℤ) - ((y j).val : ℤ))
          = (∑ j : Fin N, A i j * ((x j).val : ℤ)) -
            (∑ j : Fin N, A i j * ((y j).val : ℤ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := sub_eq_zero.mpr hsum_eq

/-! ## 2. Besicovitch 제곱근 환 `SqAlg` · 선형독립성 · 정수 노름 엔진 -/

section Besicovitch

/-- 원소 `c : (Fin n → Bool) → ℝ`의 `σ`-켤레 실수 평가:
`∑ ε, c ε * ∏ i, (if ε i then (if σ i then -√(q i) else √(q i)) else 1)`. -/
noncomputable def sqEvalConj {n : ℕ} (q : Fin n → ℕ)
    (c : (Fin n → Bool) → ℤ) (σ : Fin n → Bool) : ℝ :=
  ∑ ε : Fin n → Bool, (c ε : ℝ) *
    ∏ i : Fin n, if ε i then (if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)) else 1

/-- 일반 가환환 `R` 위의 `n`-변수 제곱근 합성곱 곱셈:
`√(q_i) * √(q_i) = q_i` 규칙에 따른 `(Fin n → Bool) → R` 상의 곱. -/
def sqMul {R : Type*} [CommRing R] {n : ℕ} (q : Fin n → R)
    (f g : (Fin n → Bool) → R) : (Fin n → Bool) → R :=
  fun δ => ∑ ε : Fin n → Bool,
    f ε * g (fun i => xor (ε i) (δ i)) *
      ∏ i : Fin n, if (ε i && xor (ε i) (δ i)) then q i else 1

/-- `n + 1`개 변수에서 마지막 좌표를 분리하기 위한 `Fin.snoc` 동치. -/
def boolSnocEquiv (n : ℕ) : ((Fin n → Bool) × Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

/-- `sqEvalConj`는 `sqMul`을 실수 곱셈으로 보존한다 (환 준동형)! -/
lemma sqEvalConj_mul {n : ℕ} (q : Fin n → ℕ) (f g : (Fin n → Bool) → ℤ) (σ : Fin n → Bool) :
    sqEvalConj q (sqMul (fun i => (q i : ℤ)) f g) σ =
      sqEvalConj q f σ * sqEvalConj q g σ := by
  let s : Fin n → ℝ := fun i => if σ i then -Real.sqrt (q i : ℝ) else Real.sqrt (q i : ℝ)
  have hs_sq : ∀ i : Fin n, s i * s i = (q i : ℝ) := by
    intro i
    dsimp [s]
    cases σ i <;> simp [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (q i))]
  have hbasis_mul : ∀ ε₁ ε₂ : Fin n → Bool,
      (∏ i : Fin n, if ε₁ i then s i else 1) * (∏ i : Fin n, if ε₂ i then s i else 1) =
        (∏ i : Fin n, if (ε₁ i && ε₂ i) then (q i : ℝ) else 1) *
          (∏ i : Fin n, if xor (ε₁ i) (ε₂ i) then s i else 1) := by
    intro ε₁ ε₂
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ε₁ i <;> cases ε₂ i <;> simp [hs_sq i]
  -- 양변을 이중합으로 전개하고 ε₂ = xor ε₁ δ 치환!
  unfold sqEvalConj sqMul
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₁ _ => ?_
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun δ i => xor (ε₁ i) (δ i)
      invFun := fun ε₂ i => xor (ε₁ i) (ε₂ i)
      left_inv := fun δ => by funext i; dsimp only; cases ε₁ i <;> cases δ i <;> rfl
      right_inv := fun ε₂ => by funext i; dsimp only; cases ε₁ i <;> cases ε₂ i <;> rfl }
  refine Finset.sum_equiv e (fun _ => by simp) (fun δ _ => ?_)
  simp only [e, Equiv.coe_fn_mk]
  have hxor_inv : ∀ i : Fin n, xor (ε₁ i) (xor (ε₁ i) (δ i)) = δ i := fun i => by
    cases ε₁ i <;> cases δ i <;> rfl
  have hbm := hbasis_mul ε₁ (fun i => xor (ε₁ i) (δ i))
  simp_rw [hxor_inv] at hbm
  have hprod_cast : (∏ i : Fin n, (((if (ε₁ i && xor (ε₁ i) (δ i)) = true then (q i : ℤ) else 1) : ℤ) : ℝ)) =
      ∏ i : Fin n, if (ε₁ i && xor (ε₁ i) (δ i)) = true then (q i : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hprod_cast]
  calc
    (f ε₁ : ℝ) * (g (fun i => xor (ε₁ i) (δ i)) : ℝ) *
        (∏ i : Fin n, if (ε₁ i && xor (ε₁ i) (δ i)) = true then (q i : ℝ) else 1) *
        (∏ i : Fin n, if δ i = true then s i else 1)
        = (f ε₁ : ℝ) * (g (fun i => xor (ε₁ i) (δ i)) : ℝ) *
          ((∏ i : Fin n, if (ε₁ i && xor (ε₁ i) (δ i)) = true then (q i : ℝ) else 1) *
           (∏ i : Fin n, if δ i = true then s i else 1)) := by ring
    _ = (f ε₁ : ℝ) * (g (fun i => xor (ε₁ i) (δ i)) : ℝ) *
          ((∏ i : Fin n, if ε₁ i = true then s i else 1) *
           (∏ i : Fin n, if xor (ε₁ i) (δ i) = true then s i else 1)) := by rw [← hbm]
    _ = (f ε₁ : ℝ) * (∏ i : Fin n, if ε₁ i = true then s i else 1) *
          ((g (fun i => xor (ε₁ i) (δ i)) : ℝ) *
           (∏ i : Fin n, if xor (ε₁ i) (δ i) = true then s i else 1)) := by ring

/-- `sqEvalConj` 선형 결합 보조정리 (`A - q * B`). -/
lemma sqEvalConj_sub_smul {n : ℕ} (q : Fin n → ℕ) (a b : (Fin n → Bool) → ℤ) (k : ℤ)
    (σ : Fin n → Bool) :
    sqEvalConj q (fun ε => a ε - k * b ε) σ = sqEvalConj q a σ - (k : ℝ) * sqEvalConj q b σ := by
  unfold sqEvalConj
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  push_cast; ring

/-- `n + 1`개 변수의 `sqEvalConj`를 마지막 좌표 `Fin.last n`에 대해 `A + (±√q_n) * B`로 분해한다. -/
lemma sqEvalConj_succ {n : ℕ} (q : Fin (n + 1) → ℕ) (c : (Fin (n + 1) → Bool) → ℤ)
    (σ' : Fin n → Bool) (b : Bool) :
    sqEvalConj q c (Fin.snoc σ' b) =
      sqEvalConj (Fin.init q) (fun ε => c (Fin.snoc ε false)) σ' +
        (if b then -Real.sqrt (q (Fin.last n) : ℝ) else Real.sqrt (q (Fin.last n) : ℝ)) *
          sqEvalConj (Fin.init q) (fun ε => c (Fin.snoc ε true)) σ' := by
  unfold sqEvalConj
  rw [← Equiv.sum_comp (boolSnocEquiv n), Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [boolSnocEquiv, Equiv.coe_fn_mk]
  rw [add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, mul_one, Fin.init]
  · refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, Fin.init]
    ring

/-- **정리 25A.2 (정수 노름 정리)**:
임의의 `q : Fin n → ℕ`와 `c : (Fin n → Bool) → ℤ`에 대해,
모든 $2^n$개 켤레 `sqEvalConj q c σ`의 곱은 **정수**이다! -/
theorem besicovitch_norm_is_int : ∀ {n : ℕ} (q : Fin n → ℕ) (c : (Fin n → Bool) → ℤ),
    ∃ N : ℤ, (N : ℝ) = ∏ σ : Fin n → Bool, sqEvalConj q c σ := by
  intro n
  induction n with
  | zero =>
    intro q c
    refine ⟨c (fun i => i.elim0), ?_⟩
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
      ext g
      exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
    unfold sqEvalConj
    rw [huniq, Finset.prod_singleton, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro q c
    let c₀ : (Fin n → Bool) → ℤ := fun ε => c (Fin.snoc ε false)
    let c₁ : (Fin n → Bool) → ℤ := fun ε => c (Fin.snoc ε true)
    let q' : Fin n → ℕ := Fin.init q
    let d : (Fin n → Bool) → ℤ := fun ε =>
      sqMul (fun i => (q' i : ℤ)) c₀ c₀ ε - (q (Fin.last n) : ℤ) * sqMul (fun i => (q' i : ℤ)) c₁ c₁ ε
    rcases ih q' d with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [hN, ← Equiv.prod_comp (boolSnocEquiv n), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun σ' _ => ?_
    rw [Fintype.prod_bool]
    simp only [boolSnocEquiv, Equiv.coe_fn_mk]
    rw [sqEvalConj_succ q c σ' true, sqEvalConj_succ q c σ' false]
    rw [sqEvalConj_sub_smul, sqEvalConj_mul, sqEvalConj_mul]
    have hsq : Real.sqrt (q (Fin.last n) : ℝ) * Real.sqrt (q (Fin.last n) : ℝ) = (q (Fin.last n) : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp only [↓reduceIte, Bool.false_eq_true]
    push_cast
    linear_combination (sqEvalConj q' c₁ σ') ^ 2 * hsq

/-- 체 `F` (`2 ≠ 0`, `∀ i, q i ≠ 0`) 위에서 합성곱 환 `((Fin n → Bool) → F, sqMul)`는
0이 아닌 멱영원(nilpotent)을 가지지 않는다: `sqMul q f f = 0 → f = 0`! (4줄 초등 귀납법!) -/
private lemma sqMul_self_eq_zero_imp {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ∀ {n : ℕ} (q : Fin n → F), (∀ i, q i ≠ 0) →
      ∀ f : (Fin n → Bool) → F, sqMul q f f = 0 → f = 0 := by
  -- 더 강한 일반화: 임의의 축약 가환환(reduced: x^2 = 0 → x = 0) 위에서 2가 가역이면 성립!
  -- 여기서는 Field F 위의 유한 2차 확대 체인을 직접 귀납한다.
  -- 보조: `sqMul`은 가환·결합적이다 — 사실 `sqMul q f g`를 `n`에 대한 귀납으로 `A + B x` 꼴로 쪼개면
  -- `n`차원에서 `sqMul`의 제곱이 0 ⇒ `A^2 + q_n B^2 = 0 ∧ 2 A B = 0`!
  -- 그런데 `A^2 + q_n B^2 = 0`에서 `A * B = 0`이면 `(A^2)^2 = A^2 * (-q_n B^2) = -q_n (AB)^2 = 0`!
  -- 따라서 `sqMul`의 결합·가환성만 증명하면 4줄 귀납법이 100% 완성된다!
  have hmul_comm : ∀ {m : ℕ} (q : Fin m → F) (u v : (Fin m → Bool) → F),
      sqMul q u v = sqMul q v u := by
    intro m q u v
    funext δ
    unfold sqMul
    let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun ε i => xor (ε i) (δ i)
        invFun := fun ε i => xor (ε i) (δ i)
        left_inv := fun ε => by funext i; dsimp only; cases ε i <;> cases δ i <;> rfl
        right_inv := fun ε => by funext i; dsimp only; cases ε i <;> cases δ i <;> rfl }
    refine Finset.sum_equiv e (fun _ => by simp) (fun ε _ => ?_)
    simp only [e, Equiv.coe_fn_mk]
    have h1' : ∀ i : Fin m, xor (xor (ε i) (δ i)) (δ i) = ε i := fun i => by
      cases ε i <;> cases δ i <;> rfl
    have h1 : (fun i => xor (xor (ε i) (δ i)) (δ i)) = ε := funext h1'
    have h2' : ∀ i : Fin m, (ε i && xor (ε i) (δ i)) = (xor (ε i) (δ i) && ε i) := fun i =>
      Bool.and_comm _ _
    simp_rw [h1, h1', h2']; ring
  have hmul_assoc : ∀ {m : ℕ} (q : Fin m → F) (u v w : (Fin m → Bool) → F),
      sqMul q (sqMul q u v) w = sqMul q u (sqMul q v w) := by
    intro m q u v w
    funext δ
    unfold sqMul
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun b i => xor (a i) (b i)
        invFun := fun c i => xor (a i) (c i)
        left_inv := fun b => by funext i; dsimp only; cases a i <;> cases b i <;> rfl
        right_inv := fun c => by funext i; dsimp only; cases a i <;> cases c i <;> rfl }
    refine Finset.sum_equiv e (fun _ => by simp) (fun b _ => ?_)
    simp only [e, Equiv.coe_fn_mk]
    have hx3' : ∀ i : Fin m, xor (xor (a i) (b i)) (xor (a i) (δ i)) = xor (b i) (δ i) := fun i => by
      cases a i <;> cases b i <;> cases δ i <;> rfl
    have hx3 : (fun i => xor (xor (a i) (b i)) (xor (a i) (δ i))) = (fun i => xor (b i) (δ i)) :=
      funext hx3'
    simp_rw [hx3, hx3']
    have hprod_eq :
        (∏ i : Fin m, if (a i && xor (a i) (b i)) = true then q i else 1) *
        (∏ i : Fin m, if (b i && xor (b i) (δ i)) = true then q i else 1) =
        (∏ i : Fin m, if (xor (a i) (b i) && xor (b i) (δ i)) = true then q i else 1) *
        (∏ i : Fin m, if (a i && xor (a i) (δ i)) = true then q i else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases a i <;> cases b i <;> cases δ i <;> simp [mul_comm]
    calc
      u a * v (fun i => xor (a i) (b i)) *
          (∏ i : Fin m, if (a i && xor (a i) (b i)) = true then q i else 1) *
          w (fun i => xor (b i) (δ i)) *
          (∏ i : Fin m, if (b i && xor (b i) (δ i)) = true then q i else 1)
          = u a * v (fun i => xor (a i) (b i)) * w (fun i => xor (b i) (δ i)) *
            ((∏ i : Fin m, if (a i && xor (a i) (b i)) = true then q i else 1) *
             (∏ i : Fin m, if (b i && xor (b i) (δ i)) = true then q i else 1)) := by ring
      _ = u a * v (fun i => xor (a i) (b i)) * w (fun i => xor (b i) (δ i)) *
            ((∏ i : Fin m, if (xor (a i) (b i) && xor (b i) (δ i)) = true then q i else 1) *
             (∏ i : Fin m, if (a i && xor (a i) (δ i)) = true then q i else 1)) := by rw [hprod_eq]
      _ = u a * (v (fun i => xor (a i) (b i)) * w (fun i => xor (b i) (δ i)) *
            (∏ i : Fin m, if (xor (a i) (b i) && xor (b i) (δ i)) = true then q i else 1)) *
            (∏ i : Fin m, if (a i && xor (a i) (δ i)) = true then q i else 1) := by ring
  have hmul_zero : ∀ {m : ℕ} (q : Fin m → F) (u : (Fin m → Bool) → F), sqMul q u 0 = 0 := by
    intro m q u; funext δ; unfold sqMul; simp
  have hmul_smul : ∀ {m : ℕ} (q : Fin m → F) (c : F) (u v : (Fin m → Bool) → F),
      sqMul q u (fun ε => c * v ε) = fun ε => c * sqMul q u v ε := by
    intro m q c u v; funext δ; unfold sqMul
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ => by ring
  -- 이제 n 에 대한 귀납!
  intro n
  induction n with
  | zero =>
    intro q _ f hf
    funext ε
    have h0 := congrFun hf ε
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {ε} := by
      ext g
      exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
    unfold sqMul at h0
    rw [huniq, Finset.sum_singleton] at h0
    have heq : (fun i : Fin 0 => xor (ε i) (ε i)) = ε := by funext i; exact i.elim0
    rw [heq] at h0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    exact mul_self_eq_zero.mp h0
  | succ n ih =>
    intro q hq f hf
    let q' : Fin n → F := Fin.init q
    have hq' : ∀ i : Fin n, q' i ≠ 0 := fun i => hq i.castSucc
    let snocB : (Fin n → Bool) → Bool → (Fin (n + 1) → Bool) := fun a b => Fin.snoc a b
    let u : (Fin n → Bool) → F := fun ε => f (snocB ε false)
    let v : (Fin n → Bool) → F := fun ε => f (snocB ε true)
    let c : F := q (Fin.last n)
    have hc : c ≠ 0 := hq (Fin.last n)
    -- hf를 마지막 좌표 false / true 로 분해!
    have hfalse : ∀ δ : Fin n → Bool,
        sqMul q' u u δ + c * sqMul q' v v δ = 0 := by
      intro δ
      have h0 := congrFun hf (snocB δ false)
      unfold sqMul at h0 ⊢
      rw [← Equiv.sum_comp (boolSnocEquiv n), Fintype.sum_prod_type_right, Fintype.sum_bool] at h0
      simp only [boolSnocEquiv, Equiv.coe_fn_mk] at h0
      rw [add_comm] at h0
      rw [Finset.mul_sum]
      simp only [Pi.zero_apply] at h0
      convert h0 using 2
      · refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hx : (fun i : Fin (n + 1) => xor (snocB ε false i) (snocB δ false i)) =
            snocB (fun i => xor (ε i) (δ i)) false := by
          funext i; dsimp only [snocB]; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        change f (snocB ε false) * f (snocB (fun i => xor (ε i) (δ i)) false) *
            (∏ i : Fin n, if (ε i && xor (ε i) (δ i)) = true then q' i else 1) =
          f (snocB ε false) * f (fun i => xor (snocB ε false i) (snocB δ false i)) *
            ((∏ i : Fin n, if (snocB ε false i.castSucc &&
                xor (snocB ε false i.castSucc) (snocB δ false i.castSucc)) = true then q i.castSucc else 1) *
             (if (snocB ε false (Fin.last n) &&
                xor (snocB ε false (Fin.last n)) (snocB δ false (Fin.last n))) = true then q (Fin.last n) else 1))
        rw [hx]
        simp [snocB, q', Fin.init]
      · refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hx : (fun i : Fin (n + 1) => xor (snocB ε true i) (snocB δ false i)) =
            snocB (fun i => xor (ε i) (δ i)) true := by
          funext i; dsimp only [snocB]; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        change c * (f (snocB ε true) * f (snocB (fun i => xor (ε i) (δ i)) true) *
            (∏ i : Fin n, if (ε i && xor (ε i) (δ i)) = true then q' i else 1)) =
          f (snocB ε true) * f (fun i => xor (snocB ε true i) (snocB δ false i)) *
            ((∏ i : Fin n, if (snocB ε true i.castSucc &&
                xor (snocB ε true i.castSucc) (snocB δ false i.castSucc)) = true then q i.castSucc else 1) *
             (if (snocB ε true (Fin.last n) &&
                xor (snocB ε true (Fin.last n)) (snocB δ false (Fin.last n))) = true then q (Fin.last n) else 1))
        rw [hx]
        simp only [snocB, Fin.snoc_castSucc, Fin.snoc_last, Bool.bne_false, Bool.and_self, ↓reduceIte,
          q', c, Fin.init]
        ring
    have htrue : ∀ δ : Fin n → Bool,
        2 * sqMul q' u v δ = 0 := by
      intro δ
      have h0 := congrFun hf (snocB δ true)
      unfold sqMul at h0
      rw [← Equiv.sum_comp (boolSnocEquiv n), Fintype.sum_prod_type_right, Fintype.sum_bool] at h0
      simp only [boolSnocEquiv, Equiv.coe_fn_mk] at h0
      have hcomm_δ := congrFun (hmul_comm q' u v) δ
      have hpart0 : (∑ ε : Fin n → Bool, f (snocB ε false) *
          f (fun i => xor (snocB ε false i) (snocB δ true i)) *
          ∏ i : Fin (n + 1),
            (if (snocB ε false i && xor (snocB ε false i) (snocB δ true i)) = true then q i else 1)) =
          sqMul q' u v δ := by
        unfold sqMul
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hx : (fun i : Fin (n + 1) => xor (snocB ε false i) (snocB δ true i)) =
            snocB (fun i => xor (ε i) (δ i)) true := by
          funext i; dsimp only [snocB]; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [hx]
        simp [snocB, u, v, q', Fin.init]
      have hpart1 : (∑ ε : Fin n → Bool, f (snocB ε true) *
          f (fun i => xor (snocB ε true i) (snocB δ true i)) *
          ∏ i : Fin (n + 1),
            (if (snocB ε true i && xor (snocB ε true i) (snocB δ true i)) = true then q i else 1)) =
          sqMul q' v u δ := by
        unfold sqMul
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hx : (fun i : Fin (n + 1) => xor (snocB ε true i) (snocB δ true i)) =
            snocB (fun i => xor (ε i) (δ i)) false := by
          funext i; dsimp only [snocB]; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        rw [hx]
        simp [snocB, u, v, q', Fin.init]
      change (∑ ε : Fin n → Bool, f (snocB ε true) *
          f (fun i => xor (snocB ε true i) (snocB δ true i)) *
          ∏ i : Fin (n + 1),
            (if (snocB ε true i && xor (snocB ε true i) (snocB δ true i)) = true then q i else 1)) +
        (∑ ε : Fin n → Bool, f (snocB ε false) *
          f (fun i => xor (snocB ε false i) (snocB δ true i)) *
          ∏ i : Fin (n + 1),
            (if (snocB ε false i && xor (snocB ε false i) (snocB δ true i)) = true then q i else 1)) = 0 at h0
      rw [hpart1, hpart0, ← hcomm_δ] at h0
      linear_combination h0
    -- 이제 4줄 nilpotent-free 대수!
    -- 1) 2 * (u * v) = 0 ⇒ u * v = 0
    have huv : sqMul q' u v = 0 := by
      funext δ
      exact (mul_eq_zero.mp (htrue δ)).resolve_left h2
    -- 2) u^2 = -c * v^2
    have hu2_eq : sqMul q' u u = fun δ => (-c) * sqMul q' v v δ := by
      funext δ
      have h := hfalse δ
      linear_combination h
    -- 3) (u^2)^2 = u^2 * (-c * v^2) = -c * (u * v) * (u * v) = 0!
    have hu4 : sqMul q' (sqMul q' u u) (sqMul q' u u) = 0 := by
      have h1 : sqMul q' (sqMul q' u u) (sqMul q' v v) = 0 := by
        calc sqMul q' (sqMul q' u u) (sqMul q' v v)
            = sqMul q' (sqMul q' (sqMul q' u u) v) v := (hmul_assoc q' (sqMul q' u u) v v).symm
          _ = sqMul q' (sqMul q' u (sqMul q' u v)) v := by rw [hmul_assoc q' u u v]
          _ = sqMul q' (sqMul q' u 0) v := by rw [huv]
          _ = sqMul q' 0 v := by rw [hmul_zero]
          _ = sqMul q' v 0 := hmul_comm q' _ _
          _ = 0 := hmul_zero q' _
      calc sqMul q' (sqMul q' u u) (sqMul q' u u)
          = sqMul q' (sqMul q' u u) (fun δ => (-c) * sqMul q' v v δ) := by rw [hu2_eq]
        _ = fun δ => (-c) * sqMul q' (sqMul q' u u) (sqMul q' v v) δ := hmul_smul q' (-c) _ _
        _ = 0 := by rw [h1]; funext δ; simp
    -- 4) IH 적용: u^2 = 0 ⇒ u = 0 ⇒ c * v^2 = 0 ⇒ v^2 = 0 ⇒ v = 0!
    have hu2_zero : sqMul q' u u = 0 := ih q' hq' (sqMul q' u u) hu4
    have hu_zero : u = 0 := ih q' hq' u hu2_zero
    have hv2_zero : sqMul q' v v = 0 := by
      funext δ
      have h := hfalse δ
      rw [hu2_zero] at h
      simp only [Pi.zero_apply, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hc
    have hv_zero : v = 0 := ih q' hq' v hv2_zero
    funext ε
    have heq := Fin.snoc_init_self ε
    rw [← heq]
    cases hlast : ε (Fin.last n)
    · exact congrFun hu_zero (Fin.init ε)
    · exact congrFun hv_zero (Fin.init ε)

/-- `sqMul` 정수→`ZMod p` 환원 보조정리. -/
private lemma sqMul_cast_zmod {n p : ℕ} (q : Fin n → ℕ) (f g : (Fin n → Bool) → ℤ) (δ : Fin n → Bool) :
    ((sqMul (fun i => (q i : ℤ)) f g δ : ℤ) : ZMod p) =
      sqMul (fun i => (q i : ZMod p)) (fun ε => (f ε : ZMod p)) (fun ε => (g ε : ZMod p)) δ := by
  unfold sqMul
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, apply_ite (Int.cast (R := ZMod p)),
    Int.cast_natCast, Int.cast_one]

private lemma poly_contDiff (P : Polynomial ℝ) : ContDiff ℝ ⊤ (fun t => P.eval t) :=
  Polynomial.contDiff_aeval P ⊤

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-- **보조정리 25A.3 (정렬된 소수 배열에 대한 Besicovitch 선형독립성)**:
`q : Fin n → ℕ`이 `StrictMono`이고 모든 `q i`가 소수이면,
`sqEvalConj q c (fun _ => false) = 0 → ∀ ε, c ε = 0`! -/
private lemma besicovitch_linear_indep_strictMono :
    ∀ {n : ℕ} (q : Fin n → ℕ), StrictMono q → (∀ i, (q i).Prime) →
      ∀ c : (Fin n → Bool) → ℤ, sqEvalConj q c (fun _ => false) = 0 → ∀ ε, c ε = 0 := by
  intro n
  induction n with
  | zero =>
    intro q _ _ c hc ε
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {ε} := by
      ext g
      exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
    unfold sqEvalConj at hc
    rw [huniq, Finset.sum_singleton] at hc
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Int.cast_eq_zero] at hc
    exact hc
  | succ n ih =>
    intro q hmono hprime c hc
    cases n with
    | zero =>
      -- n = 1: c₀ + c₁ * √(q 0) = 0 ⇒ c₀ = c₁ = 0!
      have hc' := sqEvalConj_succ q c (fun i => i.elim0) false
      have hsnoc : Fin.snoc (fun i : Fin 0 => i.elim0) false = (fun _ : Fin 1 => false) := by
        funext i; fin_cases i; rfl
      rw [hsnoc, hc] at hc'
      have huniq0 : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
        ext g
        exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ => Finset.mem_univ _⟩
      unfold sqEvalConj at hc'
      simp only [huniq0, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one, Bool.false_eq_true, ↓reduceIte] at hc'
      set a : ℤ := c (Fin.snoc (fun i => i.elim0) false)
      set b : ℤ := c (Fin.snoc (fun i => i.elim0) true)
      have hab : (a : ℝ) + Real.sqrt (q 0 : ℝ) * (b : ℝ) = 0 := hc'.symm
      have hb0 : b = 0 := by
        by_contra hbne
        have hirr : Irrational (Real.sqrt (q 0 : ℝ)) :=
          Nat.Prime.irrational_sqrt (hprime 0)
        have hrat : Real.sqrt (q 0 : ℝ) = (((-a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
          push_cast
          have hbr : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hbne
          field_simp [hbr]; linarith only [hab]
        exact hirr ⟨(-a : ℚ) / (b : ℚ), hrat.symm⟩
      have ha0 : a = 0 := by
        rw [hb0, Int.cast_zero, mul_zero, add_zero, Int.cast_eq_zero] at hab; exact hab
      intro ε
      have h0 : ε = Fin.snoc (fun i => i.elim0) (ε 0) := by
        funext i; fin_cases i; rfl
      rw [h0]
      cases ε 0
      · exact ha0
      · exact hb0
    | succ m =>
      -- n + 1 = m + 2 ≥ 2 이므로 마지막 소수 p := q (Fin.last (m + 1)) 는 홀수 소수 (≥ 3)!
      set p : ℕ := q (Fin.last (m + 1))
      have hp : p.Prime := hprime (Fin.last (m + 1))
      have hp_gt2 : 2 < p := by
        have hlt : q 0 < q (Fin.last (m + 1)) := hmono (Fin.pos_of_ne_zero (Fin.last_pos.ne'))
        have hge2 : 2 ≤ q 0 := (hprime 0).two_le
        omega
      have hp_odd : p ≠ 2 := by omega
      haveI : Fact p.Prime := ⟨hp⟩
      let q' : Fin (m + 1) → ℕ := Fin.init q
      have hmono' : StrictMono q' := fun i j hij => hmono (Fin.castSucc_lt_castSucc_iff.mpr hij)
      have hprime' : ∀ i, (q' i).Prime := fun i => hprime i.castSucc
      have hq'_ne0_mod : ∀ i : Fin (m + 1), (q' i : ZMod p) ≠ 0 := by
        intro i h0
        have hdvd : p ∣ q' i := (ZMod.natCast_eq_zero_iff (q' i) p).mp h0
        have heq := (hprime' i).dvd_iff_eq hp.ne_one |>.mp hdvd
        have hlt : q' i < p := hmono (Fin.castSucc_lt_last i)
        omega
      have h2_ne0_mod : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have heq := Nat.prime_two.dvd_iff_eq hp.ne_one |>.mp hdvd
        omega
      -- 무한강하법: 모든 계수 절댓값 합 ∑ |c ε| 에 대한 강한 귀납법!
      have hdescent : ∀ (S : ℕ) (c : (Fin (m + 2) → Bool) → ℤ),
          (∑ ε : Fin (m + 2) → Bool, (c ε).natAbs) ≤ S →
          sqEvalConj q c (fun _ => false) = 0 → ∀ ε, c ε = 0 := by
        intro S
        induction S using Nat.strong_induction_on with
        | h S ihS =>
          intro c hsum hc
          by_cases hall0 : ∀ ε, c ε = 0
          · exact hall0
          · push Not at hall0
            rcases hall0 with ⟨ε₀, hε₀_ne⟩
            let c₀ : (Fin (m + 1) → Bool) → ℤ := fun ε => c (Fin.snoc ε false)
            let c₁ : (Fin (m + 1) → Bool) → ℤ := fun ε => c (Fin.snoc ε true)
            -- A + √p * B = 0 ⇒ A^2 - p * B^2 = 0
            have hc_split := sqEvalConj_succ q c (fun _ => false) false
            have hsnoc_f : Fin.snoc (fun _ : Fin (m + 1) => false) false =
                (fun _ : Fin (m + 2) => false) := by
              funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
            rw [hsnoc_f, hc] at hc_split
            simp only [Bool.false_eq_true, ↓reduceIte] at hc_split
            set A : ℝ := sqEvalConj q' c₀ (fun _ => false)
            set B : ℝ := sqEvalConj q' c₁ (fun _ => false)
            have hAB : A + Real.sqrt (p : ℝ) * B = 0 := hc_split.symm
            have hA2_pB2 : A * A - (p : ℝ) * (B * B) = 0 := by
              have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) :=
                Real.mul_self_sqrt (Nat.cast_nonneg p)
              linear_combination (A - Real.sqrt (p : ℝ) * B) * hAB + B ^ 2 * hsq
            -- A^2 - p * B^2 = sqEvalConj q' (c₀^2 - p * c₁^2) false = 0
            let diff : (Fin (m + 1) → Bool) → ℤ := fun ε =>
              sqMul (fun i => (q' i : ℤ)) c₀ c₀ ε - (p : ℤ) * sqMul (fun i => (q' i : ℤ)) c₁ c₁ ε
            have hdiff_eval : sqEvalConj q' diff (fun _ => false) = 0 := by
              dsimp [diff]
              rw [sqEvalConj_sub_smul, sqEvalConj_mul, sqEvalConj_mul]
              push_cast; exact hA2_pB2
            -- IH (n = m + 1) 적용 ⇒ diff ε = 0 for all ε!
            have hdiff_zero : ∀ ε, diff ε = 0 := ih q' hmono' hprime' diff hdiff_eval
            -- mod p 환원 ⇒ (c₀ mod p)^2 = 0 ⇒ c₀ ≡ 0 (mod p)!
            have hc0_mod0 : sqMul (fun i => (q' i : ZMod p))
                (fun ε => (c₀ ε : ZMod p)) (fun ε => (c₀ ε : ZMod p)) = 0 := by
              funext δ
              have h := congrArg (fun x : ℤ => (x : ZMod p)) (hdiff_zero δ)
              dsimp [diff] at h
              push_cast at h
              rw [ZMod.natCast_self, zero_mul, sub_zero, sqMul_cast_zmod] at h
              exact h
            have hc0_zmod := sqMul_self_eq_zero_imp h2_ne0_mod (fun i => (q' i : ZMod p))
              hq'_ne0_mod (fun ε => (c₀ ε : ZMod p)) hc0_mod0
            have hc0_dvd : ∀ ε, (p : ℤ) ∣ c₀ ε := fun ε =>
              (ZMod.intCast_zmod_eq_zero_iff_dvd (c₀ ε) p).mp (congrFun hc0_zmod ε)
            -- c₀ = p * c₀' ⇒ p^2 * c₀'^2 = p * c₁^2 ⇒ c₁^2 = p * c₀'^2 ⇒ c₁ ≡ 0 (mod p)!
            let c₀' : (Fin (m + 1) → Bool) → ℤ := fun ε => c₀ ε / (p : ℤ)
            have hc0_eq : ∀ ε, c₀ ε = (p : ℤ) * c₀' ε := fun ε =>
              (Int.mul_ediv_cancel' (hc0_dvd ε)).symm
            have hsq_c0 : ∀ δ, sqMul (fun i => (q' i : ℤ)) c₀ c₀ δ =
                (p : ℤ) * ((p : ℤ) * sqMul (fun i => (q' i : ℤ)) c₀' c₀' δ) := by
              intro δ
              unfold sqMul
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε _ => ?_
              rw [hc0_eq ε, hc0_eq (fun i => xor (ε i) (δ i))]; ring
            have hc1_mod0 : sqMul (fun i => (q' i : ZMod p))
                (fun ε => (c₁ ε : ZMod p)) (fun ε => (c₁ ε : ZMod p)) = 0 := by
              funext δ
              have h := hdiff_zero δ
              dsimp [diff] at h
              rw [hsq_c0 δ] at h
              have hp_ne_z : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
              have hcancel : (p : ℤ) * sqMul (fun i => (q' i : ℤ)) c₀' c₀' δ -
                  sqMul (fun i => (q' i : ℤ)) c₁ c₁ δ = 0 := by
                have hfac : (p : ℤ) * ((p : ℤ) * sqMul (fun i => (q' i : ℤ)) c₀' c₀' δ -
                    sqMul (fun i => (q' i : ℤ)) c₁ c₁ δ) = 0 := by linear_combination h
                exact (mul_eq_zero.mp hfac).resolve_left hp_ne_z
              have hmod := congrArg (fun x : ℤ => (x : ZMod p)) hcancel
              push_cast at hmod
              rw [ZMod.natCast_self, zero_mul, zero_sub, neg_eq_zero, sqMul_cast_zmod] at hmod
              exact hmod
            have hc1_zmod := sqMul_self_eq_zero_imp h2_ne0_mod (fun i => (q' i : ZMod p))
              hq'_ne0_mod (fun ε => (c₁ ε : ZMod p)) hc1_mod0
            have hc1_dvd : ∀ ε, (p : ℤ) ∣ c₁ ε := fun ε =>
              (ZMod.intCast_zmod_eq_zero_iff_dvd (c₁ ε) p).mp (congrFun hc1_zmod ε)
            -- 모든 c ε 가 p 의 배수! c' = c / p 는 합이 엄밀히 작다!
            have hc_dvd : ∀ ε : Fin (m + 2) → Bool, (p : ℤ) ∣ c ε := by
              intro ε
              have heq := Fin.snoc_init_self ε
              rw [← heq]
              cases ε (Fin.last (m + 1))
              · exact hc0_dvd (Fin.init ε)
              · exact hc1_dvd (Fin.init ε)
            let c' : (Fin (m + 2) → Bool) → ℤ := fun ε => c ε / (p : ℤ)
            have hc_eq : ∀ ε, c ε = (p : ℤ) * c' ε := fun ε =>
              (Int.mul_ediv_cancel' (hc_dvd ε)).symm
            have hc'_eval : sqEvalConj q c' (fun _ => false) = 0 := by
              have hmul_p : (p : ℝ) * sqEvalConj q c' (fun _ => false) =
                  sqEvalConj q c (fun _ => false) := by
                unfold sqEvalConj
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ε _ => ?_
                rw [hc_eq ε]; push_cast; ring
              rw [hc] at hmul_p
              exact (mul_eq_zero.mp hmul_p).resolve_left (by exact_mod_cast hp.ne_zero)
            have hsum_lt : (∑ ε : Fin (m + 2) → Bool, (c' ε).natAbs) < S := by
              have hsum_pos : 0 < ∑ ε : Fin (m + 2) → Bool, (c' ε).natAbs := by
                have hc'0_ne : c' ε₀ ≠ 0 := by
                  intro h0; apply hε₀_ne; rw [hc_eq ε₀, h0, mul_zero]
                exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
                  ⟨ε₀, Finset.mem_univ _, Int.natAbs_pos.mpr hc'0_ne⟩
              have hsum_mul : ∑ ε : Fin (m + 2) → Bool, (c ε).natAbs =
                  p * ∑ ε : Fin (m + 2) → Bool, (c' ε).natAbs := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ε _ => ?_
                rw [hc_eq ε, Int.natAbs_mul, Int.natAbs_natCast]
              nlinarith only [hsum, hsum_mul, hsum_pos, hp_gt2]
            have hc'_zero := ihS _ hsum_lt c' le_rfl hc'_eval
            intro ε; rw [hc_eq ε, hc'_zero ε, mul_zero]
      exact hdescent _ c le_rfl hc

/-- **정리 25A.4 (임의 순서 서로 다른 소수에 대한 Besicovitch 선형독립성)**:
`q : Fin n → ℕ`이 쌍마다 서로 다른 소수(`Function.Injective q ∧ ∀ i, (q i).Prime`)이면,
임의의 부호 벡터 `σ`에 대해 `sqEvalConj q c σ = 0 → ∀ ε, c ε = 0`! -/
theorem besicovitch_linear_indep {n : ℕ} {q : Fin n → ℕ}
    (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {c : (Fin n → Bool) → ℤ} {σ : Fin n → Bool}
    (h0 : sqEvalConj q c σ = 0) : ∀ ε, c ε = 0 := by
  -- 1) 부호 σ 를 계수 c 로 흡수하여 σ = (fun _ => false) 로 환원!
  let sgn : (Fin n → Bool) → ℤ := fun ε =>
    ∏ i : Fin n, if (ε i && σ i) then (-1 : ℤ) else 1
  let c' : (Fin n → Bool) → ℤ := fun ε => sgn ε * c ε
  have hc'_eval : sqEvalConj q c' (fun _ => false) = 0 := by
    rw [← h0]
    unfold sqEvalConj
    refine Finset.sum_congr rfl fun ε _ => ?_
    dsimp only [c', sgn]
    push_cast
    rw [mul_assoc, mul_left_comm (∏ i : Fin n, _)]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases ε i <;> cases σ i <;> simp
  -- 2) q 를 오름차순으로 정렬하는 순열 e : Fin n ≃ Fin n 추출!
  let s : Finset ℕ := Finset.univ.image q
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let iso := s.orderIsoOfFin hcard
  let q_ord : Fin n → ℕ := fun i => (iso i).val
  have hmono : StrictMono q_ord := fun i j hij => iso.strictMono hij
  have hprime_ord : ∀ i, (q_ord i).Prime := by
    intro i
    have hmem : q_ord i ∈ s := (iso i).property
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    rw [← hj]; exact hprime j
  -- 순열 e : Fin n ≃ Fin n with q (e i) = q_ord i!
  have hex : ∀ i : Fin n, ∃ j : Fin n, q j = q_ord i := fun i => by
    rcases Finset.mem_image.mp (iso i).property with ⟨j, _, hj⟩; exact ⟨j, hj⟩
  let efun : Fin n → Fin n := fun i => Classical.choose (hex i)
  have hefun_eq : ∀ i, q (efun i) = q_ord i := fun i => Classical.choose_spec (hex i)
  have hefun_inj : Function.Injective efun := fun i₁ i₂ h => by
    apply hmono.injective; rw [← hefun_eq, ← hefun_eq, h]
  let e : Fin n ≃ Fin n := Equiv.ofBijective efun (Finite.injective_iff_bijective.mp hefun_inj)
  let c_ord : (Fin n → Bool) → ℤ := fun ε => c' (fun j => ε (e.symm j))
  have hc_ord_eval : sqEvalConj q_ord c_ord (fun _ => false) = 0 := by
    rw [← hc'_eval]
    unfold sqEvalConj
    let eBool : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
    refine Finset.sum_equiv eBool (by simp) (fun ε _ => ?_)
    have heB : eBool ε = fun j => ε (e.symm j) := rfl
    dsimp only [c_ord]
    rw [heB]
    congr 1
    refine Finset.prod_equiv e (fun _ => by simp) (fun i _ => ?_)
    have he_eq : q (e i) = q_ord i := hefun_eq i
    simp only [he_eq, Equiv.symm_apply_apply]
  have hc_ord_zero := besicovitch_linear_indep_strictMono q_ord hmono hprime_ord c_ord hc_ord_eval
  intro ε
  have h1 : c' ε = 0 := by
    have h2 := hc_ord_zero (fun i => ε (e i))
    dsimp only [c_ord] at h2
    have h3 : (fun j => ε (e (e.symm j))) = ε := by funext j; simp
    rwa [h3] at h2
  dsimp only [c'] at h1
  have hsgn_ne : sgn ε ≠ 0 := by
    dsimp only [sgn]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
  exact (mul_eq_zero.mp h1).resolve_left hsgn_ne

/-- **정리 25A.5 (Besicovitch 정수 노름 하계)**:
서로 다른 소수 `q : Fin n → ℕ`에 대해 `c : (Fin n → Bool) → ℤ`가 비자명(`∃ ε, c ε ≠ 0`)이면,
모든 $2^n$개 켤레 절댓값의 곱은 `≥ 1`이다!
  `1 ≤ ∏ σ : Fin n → Bool, |sqEvalConj q c σ|`! -/
theorem besicovitch_norm_ge_one {n : ℕ} {q : Fin n → ℕ}
    (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {c : (Fin n → Bool) → ℤ} (hne : ∃ ε, c ε ≠ 0) :
    (1 : ℝ) ≤ ∏ σ : Fin n → Bool, |sqEvalConj q c σ| := by
  rcases besicovitch_norm_is_int q c with ⟨N, hN⟩
  have hN_ne : N ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hN
    rcases Finset.prod_eq_zero_iff.mp hN.symm with ⟨σ, _, hσ0⟩
    rcases hne with ⟨ε, hε⟩
    exact hε (besicovitch_linear_indep hinj hprime hσ0 ε)
  have habs_N : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast h1
  rw [hN, Finset.abs_prod] at habs_N
  exact habs_N

end Besicovitch

/-! ## 3. 순수 실해석학 1차원 Hermite 보간 및 일반화 Rolle 나머지 엔진 -/

section Hermite

/-- 다항식 `p : Polynomial ℝ`의 `ℓ¹` 계수 노름: `∑ k ∈ p.support, |p.coeff k|`. -/
noncomputable def polyL1Norm (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ p.support, |p.coeff k|

lemma polyL1Norm_nonneg (p : Polynomial ℝ) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma polyL1Norm_eq_sum_range {p : Polynomial ℝ} {N : ℕ} (hdeg : ∀ k, N ≤ k → p.coeff k = 0) :
    polyL1Norm p = ∑ k ∈ Finset.range N, |p.coeff k| := by
  unfold polyL1Norm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    exact (Polynomial.mem_support_iff.mp hk) (hdeg k hge)
  · intro k _ hk_ns
    rw [Polynomial.notMem_support_iff.mp hk_ns, abs_zero]

lemma polyL1Norm_mul_le (p q : Polynomial ℝ) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  let N := p.natDegree + q.natDegree + 2
  have hdeg_pq : ∀ k, N ≤ k → (p * q).coeff k = 0 := fun k hk => by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := Polynomial.natDegree_mul_le (p := p) (q := q)
    omega
  have hdeg_p : ∀ k, N ≤ k → p.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hdeg_q : ∀ k, N ≤ k → q.coeff k = 0 := fun k hk =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [polyL1Norm_eq_sum_range hdeg_pq, polyL1Norm_eq_sum_range hdeg_p,
      polyL1Norm_eq_sum_range hdeg_q]
  calc
    ∑ k ∈ Finset.range N, |(p * q).coeff k|
        ≤ ∑ k ∈ Finset.range N, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |p.coeff x.1| * |q.coeff x.2| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Polynomial.coeff_mul]
          calc
            |∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, p.coeff x.1 * q.coeff x.2|
                ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |p.coeff x.1 * q.coeff x.2| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, |p.coeff x.1| * |q.coeff x.2| :=
                  Finset.sum_congr rfl fun x _ => abs_mul _ _
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, |p.coeff i| * |q.coeff j| := by
          -- 각 (k, (i, j)) with k < N, i + j = k 를 (i, j) ∈ range N ×ˢ range N 으로 단사 사상!
          rw [Finset.sum_sigma', ← Finset.sum_product']
          let f : (Σ _k : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x => x.2
          have hinj : Set.InjOn f (Finset.range N |>.sigma Finset.HasAntidiagonal.antidiagonal) := by
            intro x₁ hx₁ x₂ hx₂ heq
            rcases Finset.mem_sigma.mp hx₁ with ⟨_, h1⟩
            rcases Finset.mem_sigma.mp hx₂ with ⟨_, h2⟩
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
            cases x₁; cases x₂
            dsimp only [f] at heq; subst heq
            have hk_eq : _ = _ := h1.symm.trans h2
            subst hk_eq; rfl
          have hsub : (Finset.range N |>.sigma Finset.HasAntidiagonal.antidiagonal).image f ⊆
              Finset.range N ×ˢ Finset.range N := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            rcases Finset.mem_sigma.mp hx with ⟨hk, hij⟩
            rw [Finset.mem_range] at hk
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            dsimp only [f]; omega
          calc ∑ x ∈ (Finset.range N).sigma Finset.HasAntidiagonal.antidiagonal,
                  |p.coeff x.2.1| * |q.coeff x.2.2|
              = ∑ y ∈ ((Finset.range N).sigma Finset.HasAntidiagonal.antidiagonal).image f,
                  |p.coeff y.1| * |q.coeff y.2| :=
                (Finset.sum_image (f := fun y : ℕ × ℕ => |p.coeff y.1| * |q.coeff y.2|) (g := f) hinj).symm
            _ ≤ ∑ y ∈ Finset.range N ×ˢ Finset.range N, |p.coeff y.1| * |q.coeff y.2| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ i ∈ Finset.range N, |p.coeff i|) * (∑ j ∈ Finset.range N, |q.coeff j|) := by
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]

lemma polyL1Norm_one : polyL1Norm (1 : Polynomial ℝ) = 1 := by
  have hdeg : ∀ k, 1 ≤ k → (1 : Polynomial ℝ).coeff k = 0 := fun k hk => by
    rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
  rw [polyL1Norm_eq_sum_range hdeg, Finset.sum_range_one, Polynomial.coeff_one_zero, abs_one]

lemma polyL1Norm_pow_le (p : Polynomial ℝ) : ∀ m : ℕ, polyL1Norm (p ^ m) ≤ polyL1Norm p ^ m := by
  intro m
  induction m with
  | zero => simp [polyL1Norm_one]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (polyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_right ih (polyL1Norm_nonneg p))

lemma polyL1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyL1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (polyL1Norm_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (polyL1Norm_nonneg _))

lemma abs_eval_le_polyL1Norm_mul_pow {p : Polynomial ℝ} {R : ℝ} {D : ℕ}
    (hR : 1 ≤ R) (hdeg : ∀ k, D ≤ k → p.coeff k = 0) {u : ℝ} (hu : |u| ≤ R) :
    |p.eval u| ≤ polyL1Norm p * R ^ D := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    |∑ k ∈ p.support, p.coeff k * u ^ k|
        ≤ ∑ k ∈ p.support, |p.coeff k * u ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ p.support, |p.coeff k| * R ^ D := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_pow]
        have hk_lt : k < D := by
          by_contra hge; push Not at hge
          exact (Polynomial.mem_support_iff.mp hk) (hdeg k hge)
        have h1 : |u| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg u) hu k
        have h2 : R ^ k ≤ R ^ D := pow_le_pow_right₀ hR hk_lt.le
        exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (abs_nonneg _)
    _ = polyL1Norm p * R ^ D := by
        rw [← Finset.sum_mul]; rfl

/-- **보조정리 25A.6 (일반화 Rolle 정리 — 중복도 있는 영점들)**:
`g : ℝ → ℝ`이 `ContDiff ℝ ⊤ g`이고, `[a, b]` 안의 엄밀 증가 점열 `pts : List (ℝ × ℕ)`에서
각 `(x, m) ∈ pts`가 `m ≥ 1`이며 `∀ s < m, iteratedDeriv s g x = 0`이고
중복도 총합 `(pts.map Prod.snd).sum ≥ N + 1`이면,
`∃ ξ ∈ Set.Icc a b, iteratedDeriv N g ξ = 0`! -/
theorem exists_iteratedDeriv_eq_zero_of_mult_zeros :
    ∀ (N : ℕ) (a b : ℝ) (g : ℝ → ℝ),
      ContDiff ℝ ⊤ g →
      ∀ (pts : List (ℝ × ℕ)),
        (pts.map Prod.fst).Pairwise (· < ·) →
        (∀ p ∈ pts, a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2) →
        (∀ p ∈ pts, ∀ s < p.2, iteratedDeriv s g p.1 = 0) →
        N + 1 ≤ (pts.map Prod.snd).sum →
        ∃ ξ ∈ Set.Icc a b, iteratedDeriv N g ξ = 0 := by
  -- 보조: 한 번 미분(Rolle 1스텝)하여 중복도 합이 1 줄어든 영점 리스트를 구성한다!
  have hstep_list : ∀ (a b : ℝ) (g : ℝ → ℝ), ContDiff ℝ ⊤ g →
      ∀ (pts : List (ℝ × ℕ)) (hne : pts ≠ []),
        (pts.map Prod.fst).Pairwise (· < ·) →
        (∀ p ∈ pts, a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2) →
        (∀ p ∈ pts, ∀ s < p.2, iteratedDeriv s g p.1 = 0) →
        ∃ pts' : List (ℝ × ℕ),
          (pts'.map Prod.fst).Pairwise (· < ·) ∧
          (∀ p ∈ pts', (pts.head hne).1 ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2) ∧
          (∀ p ∈ pts', ∀ s < p.2, iteratedDeriv s (deriv g) p.1 = 0) ∧
          (pts.map Prod.snd).sum - 1 ≤ (pts'.map Prod.snd).sum := by
    intro a b g hg pts
    induction pts with
    | nil => intro hne; exact absurd rfl hne
    | cons hd tl ih =>
      intro _ hpair hmem hzero
      rcases hd with ⟨x₁, m₁⟩
      have hhd_mem := hmem (x₁, m₁) (by simp)
      cases tl with
      | nil =>
        -- 단일 점 [(x₁, m₁)]: m₁ ≥ 2 이면 [(x₁, m₁ - 1)], m₁ = 1 이면 []!
        by_cases hm1 : 2 ≤ m₁
        · refine ⟨[(x₁, m₁ - 1)], by simp, ?_, ?_, by simp⟩
          · intro p hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨le_rfl, hhd_mem.2.1, by omega⟩
          · intro p hp s hs; simp only [List.mem_singleton] at hp; subst hp
            rw [← iteratedDeriv_succ']
            exact hzero (x₁, m₁) (by simp) (s + 1) (by omega)
        · refine ⟨[], by simp, by simp, by simp, ?_⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          omega
      | cons hd₂ tl₂ =>
        rcases hd₂ with ⟨x₂, m₂⟩
        have htl_ne : (x₂, m₂) :: tl₂ ≠ [] := List.cons_ne_nil _ _
        have hpair_tl : (((x₂, m₂) :: tl₂).map Prod.fst).Pairwise (· < ·) :=
          (List.pairwise_cons.mp hpair).2
        have hx1_lt_x2 : x₁ < x₂ := (List.pairwise_cons.mp hpair).1 x₂ (by simp)
        have hmem_tl : ∀ p ∈ (x₂, m₂) :: tl₂, a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2 :=
          fun p hp => hmem p (List.mem_cons_of_mem _ hp)
        have hzero_tl : ∀ p ∈ (x₂, m₂) :: tl₂, ∀ s < p.2, iteratedDeriv s g p.1 = 0 :=
          fun p hp => hzero p (List.mem_cons_of_mem _ hp)
        rcases ih htl_ne hpair_tl hmem_tl hzero_tl with ⟨tail', htp, htmem, htzero, htsum⟩
        -- Rolle 정리: g x₁ = 0 = g x₂ 이므로 ∃ c ∈ (x₁, x₂), deriv g c = 0!
        have hgx1 : g x₁ = 0 := by
          simpa [iteratedDeriv_zero] using hzero (x₁, m₁) (by simp) 0 (by omega)
        have hgx2 : g x₂ = 0 := by
          have hm2 := (hmem (x₂, m₂) (by simp)).2.2
          simpa [iteratedDeriv_zero] using hzero (x₂, m₂) (by simp) 0 (by omega)
        have hcont : ContinuousOn g (Set.Icc x₁ x₂) := hg.continuous.continuousOn
        have hdiff : DifferentiableOn ℝ g (Set.Ioo x₁ x₂) :=
          (hg.differentiable (by simp)).differentiableOn
        rcases exists_deriv_eq_zero hx1_lt_x2 hcont (hgx1.trans hgx2.symm) with ⟨c, hc_mem, hgc⟩
        have hc_lt_tail : ∀ y ∈ tail'.map Prod.fst, c < y := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
          have hp_ge : x₂ ≤ p.1 := (htmem p hp).1
          exact lt_of_lt_of_le hc_mem.2 hp_ge
        have hx1_lt_tail : ∀ y ∈ tail'.map Prod.fst, x₁ < y := fun y hy =>
          lt_trans hc_mem.1 (hc_lt_tail y hy)
        have hc_le_b : c ≤ b := le_trans hc_mem.2.le (hmem (x₂, m₂) (by simp)).2.1
        by_cases hm1 : 2 ≤ m₁
        · refine ⟨(x₁, m₁ - 1) :: (c, 1) :: tail', ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
            refine ⟨fun y hy => ?_, fun y hy => hc_lt_tail y hy, htp⟩
            rcases hy with rfl | hy
            · exact hc_mem.1
            · exact hx1_lt_tail y hy
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨le_rfl, hhd_mem.2.1, by omega⟩
            · exact ⟨hc_mem.1.le, hc_le_b, le_rfl⟩
            · exact ⟨le_trans hx1_lt_x2.le (htmem p hp).1, (htmem p hp).2.1, (htmem p hp).2.2⟩
          · intro p hp s hs
            simp only [List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · rw [← iteratedDeriv_succ']
              exact hzero (x₁, m₁) (by simp) (s + 1) (by omega)
            · have hs0 : s = 0 := by omega
              subst hs0; simpa [iteratedDeriv_zero] using hgc
            · exact htzero p hp s hs
          · simp only [List.map_cons, List.sum_cons] at htsum ⊢
            omega
        · refine ⟨(c, 1) :: tail', ?_, ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.pairwise_cons]
            exact ⟨fun y hy => hc_lt_tail y hy, htp⟩
          · intro p hp
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · exact ⟨hc_mem.1.le, hc_le_b, le_rfl⟩
            · exact ⟨le_trans hx1_lt_x2.le (htmem p hp).1, (htmem p hp).2.1, (htmem p hp).2.2⟩
          · intro p hp s hs
            simp only [List.mem_cons] at hp
            rcases hp with rfl | hp
            · have hs0 : s = 0 := by omega
              subst hs0; simpa [iteratedDeriv_zero] using hgc
            · exact htzero p hp s hs
          · simp only [List.map_cons, List.sum_cons] at htsum ⊢
            omega
  -- 이제 N 에 대한 귀납법!
  intro N
  induction N with
  | zero =>
    intro a b g _ pts _ hmem hzero hsum
    cases pts with
    | nil => simp at hsum
    | cons p tl =>
      have hp := hmem p (by simp)
      refine ⟨p.1, ⟨hp.1, hp.2.1⟩, ?_⟩
      exact hzero p (by simp) 0 (by omega)
  | succ N ih =>
    intro a b g hg pts hpair hmem hzero hsum
    have hne : pts ≠ [] := by
      intro h0; subst h0; simp at hsum
    rcases hstep_list a b g hg pts hne hpair hmem hzero with ⟨pts', hpair', hmem', hzero', hsum'⟩
    have hhead_ge : a ≤ (pts.head hne).1 := (hmem (pts.head hne) (List.head_mem hne)).1
    have hmem'_a : ∀ p ∈ pts', a ≤ p.1 ∧ p.1 ≤ b ∧ 1 ≤ p.2 := fun p hp =>
      ⟨le_trans hhead_ge (hmem' p hp).1, (hmem' p hp).2.1, (hmem' p hp).2.2⟩
    have hdg : ContDiff ℝ ⊤ (deriv g) :=
      ((contDiff_succ_iff_deriv (n := (⊤ : WithTop ℕ∞))).mp (by simpa using hg)).2.2
    rcases ih a b (deriv g) hdg pts' hpair' hmem'_a hzero' (by omega) with ⟨ξ, hξ, hval⟩
    refine ⟨ξ, hξ, ?_⟩
    rw [iteratedDeriv_succ']
    exact hval

/-- 다항식 `P`가 `(X - C x₀)^k ∣ P`이면 모든 `s < k`에 대해 `iteratedDeriv s P.eval x₀ = 0`! -/
private lemma iteratedDeriv_eval_eq_zero_of_dvd_pow {P : Polynomial ℝ} {x₀ : ℝ} :
    ∀ {k s : ℕ}, (Polynomial.X - Polynomial.C x₀) ^ k ∣ P → s < k →
      iteratedDeriv s (fun t => P.eval t) x₀ = 0 := by
  intro k
  induction k generalizing P with
  | zero => intro s _ hs; omega
  | succ k ih =>
    intro s hdvd hs
    rcases hdvd with ⟨Q, hQ⟩
    cases s with
    | zero =>
      simp only [iteratedDeriv_zero, hQ, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_pow (Nat.succ_ne_zero k), zero_mul]
    | succ s =>
      rw [iteratedDeriv_succ']
      have hderiv_eq : deriv (fun t => P.eval t) = fun t => (Polynomial.derivative P).eval t := by
        funext t; exact P.deriv
      rw [hderiv_eq]
      have hdvd' : (Polynomial.X - Polynomial.C x₀) ^ k ∣ Polynomial.derivative P := by
        rw [hQ, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
        refine dvd_add ?_ ?_
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
        · rw [pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact ih hdvd' (by omega)

/-- 다항식의 차수가 `< S`이면 `iteratedDeriv S P.eval = 0`! -/
private lemma iteratedDeriv_poly_eq_zero_of_natDegree_lt {P : Polynomial ℝ} :
    ∀ {S : ℕ}, (∀ k, S ≤ k → P.coeff k = 0) → ∀ t : ℝ, iteratedDeriv S (fun u => P.eval u) t = 0 := by
  intro S
  induction S generalizing P with
  | zero =>
    intro hdeg t
    have hP0 : P = 0 := by
      ext k; exact hdeg k (Nat.zero_le k)
    simp [hP0, iteratedDeriv_zero]
  | succ S ih =>
    intro hdeg t
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun u => P.eval u) = fun u => (Polynomial.derivative P).eval u := by
      funext u; exact P.deriv
    rw [hderiv_eq]
    refine ih (fun k hk => ?_) t
    rw [Polynomial.coeff_derivative, hdeg (k + 1) (by omega), zero_mul]

/-- 모닉 차수 `S` 다항식 `ω(X) = ∏_{i < h} (X - C (x i))^Δ`의 `S`계 도함수는 상수 `S!`이다! -/
private lemma iteratedDeriv_monic_pow_eq_factorial :
    ∀ (S : ℕ) (P : Polynomial ℝ), P.natDegree = S → P.Monic →
      ∀ t : ℝ, iteratedDeriv S (fun u => P.eval u) t = (S.factorial : ℝ) := by
  intro S
  induction S with
  | zero =>
    intro P hdeg hmon t
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
    simp [hP1, iteratedDeriv_zero]
  | succ S ih =>
    intro P hdeg hmon t
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun u => P.eval u) = fun u => (Polynomial.derivative P).eval u := by
      funext u; exact P.deriv
    rw [hderiv_eq]
    -- derivative P = (S + 1) * Q where Q is monic of degree S!
    let Q : Polynomial ℝ := Polynomial.C (((S + 1 : ℕ) : ℝ)⁻¹) * Polynomial.derivative P
    have hS1_ne : ((S + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hP'_eq : Polynomial.derivative P = Polynomial.C ((S + 1 : ℕ) : ℝ) * Q := by
      dsimp [Q]; rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hS1_ne, Polynomial.C_1, one_mul]
    have hQ_deg : Q.natDegree = S := by
      have h1 : (Polynomial.derivative P).natDegree = S := by
        have hlc : (Polynomial.derivative P).coeff S ≠ 0 := by
          rw [Polynomial.coeff_derivative, ← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff, one_mul]
          exact_mod_cast hS1_ne
        have hle := Polynomial.natDegree_derivative_le P
        have hge := Polynomial.le_natDegree_of_ne_zero hlc
        omega
      dsimp [Q]
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hS1_ne), h1]
    have hQ_monic : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_deg]
      dsimp [Q]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, ← hdeg, Polynomial.coeff_natDegree,
          hmon.leadingCoeff, one_mul, hdeg]
      have hS1_eq : (S : ℝ) + 1 = ((S + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hS1_eq, inv_mul_cancel₀ hS1_ne]
    have hfn : (fun u => (Polynomial.derivative P).eval u) =
        fun u => ((S + 1 : ℕ) : ℝ) * Q.eval u := by
      funext u; rw [hP'_eq, Polynomial.eval_mul, Polynomial.eval_C]
    rw [hfn, iteratedDeriv_const_mul_field, ih Q hQ_deg hQ_monic t, Nat.factorial_succ]
    push_cast; ring

/-- 테일러 다항식 `T(X) = ∑_{s < Δ} C(a s / s!) * (X - C x₀)^s`의 `x₀`에서의 `s`계 도함수는 `a s`! -/
private lemma iteratedDeriv_taylor_poly {Δ : ℕ} (a : ℕ → ℝ) (x₀ : ℝ) :
    ∀ s < Δ,
      iteratedDeriv s (fun t =>
        (∑ r ∈ Finset.range Δ,
          Polynomial.C (a r / (r.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ r).eval t) x₀ =
      a s := by
  intro s hs
  -- 각 항 r 에 대해 선형성으로 쪼개면: r < s ⇒ 도함수 0, r > s ⇒ (X - x₀)^{r-s} 인수로 0, r = s ⇒ a s!
  let term : ℕ → Polynomial ℝ := fun r =>
    Polynomial.C (a r / (r.factorial : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ r
  have hsum_eval : (fun t => (∑ r ∈ Finset.range Δ, term r).eval t) =
      fun t => ∑ r ∈ Finset.range Δ, (term r).eval t := by
    funext t; exact poly_eval_finset_sum _ _ _
  have hderiv_sum : ∀ (m : ℕ) (S_set : Finset ℕ) (g : ℕ → ℝ → ℝ),
      (∀ r ∈ S_set, ContDiff ℝ ⊤ (g r)) →
      iteratedDeriv m (fun t => ∑ r ∈ S_set, g r t) x₀ =
        ∑ r ∈ S_set, iteratedDeriv m (g r) x₀ := by
    intro m S_set g hg
    classical
    induction S_set using Finset.induction_on generalizing m with
    | empty =>
      simp only [Finset.sum_empty]
      exact iteratedDeriv_const_zero (x := x₀)
    | insert r S_set hr ih =>
      have hfn : (fun t => ∑ k ∈ insert r S_set, g k t) =
          (fun t => g r t) + (fun t => ∑ k ∈ S_set, g k t) := by
        funext t; exact Finset.sum_insert hr
      rw [hfn, Finset.sum_insert hr, iteratedDeriv_add]
      · rw [ih m (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
      · exact (hg r (Finset.mem_insert_self _ _)).contDiffAt.of_le (by simp)
      · have hcd : ContDiff ℝ ⊤ (fun t => ∑ k ∈ S_set, g k t) :=
          ContDiff.sum fun k hk => hg k (Finset.mem_insert_of_mem hk)
        exact hcd.contDiffAt.of_le (by simp)
  rw [hsum_eval, hderiv_sum s (Finset.range Δ) (fun r t => (term r).eval t)
      (fun r _ => poly_contDiff (term r))]
  rw [Finset.sum_eq_single s]
  · -- r = s: C(a s / s!) * (X - C x₀)^s 의 s계 도함수 = (a s / s!) * s! = a s!
    dsimp [term]
    have hfn : (fun t => (Polynomial.C (a s / (s.factorial : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ s).eval t) =
        fun t => (a s / (s.factorial : ℝ)) * ((Polynomial.X - Polynomial.C x₀) ^ s).eval t := by
      funext t; simp [Polynomial.eval_mul, Polynomial.eval_C]
    rw [hfn, iteratedDeriv_const_mul_field]
    have hmon : ((Polynomial.X - Polynomial.C x₀) ^ s).Monic := (Polynomial.monic_X_sub_C x₀).pow s
    have hdeg : ((Polynomial.X - Polynomial.C x₀) ^ s).natDegree = s := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [iteratedDeriv_monic_pow_eq_factorial s _ hdeg hmon x₀]
    have hfac_ne : (s.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac_ne]
  · intro r hr hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- r < s: natDegree (term r) ≤ r < s ⇒ iteratedDeriv s = 0!
      refine iteratedDeriv_poly_eq_zero_of_natDegree_lt (fun k hk => ?_) x₀
      dsimp [term]
      rw [Polynomial.coeff_C_mul]
      have hdeg : ((Polynomial.X - Polynomial.C x₀) ^ r).natDegree ≤ r := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : ((Polynomial.X - Polynomial.C x₀) ^ r).natDegree < k),
          mul_zero]
    · -- s < r: (X - C x₀)^r ∣ term r ⇒ iteratedDeriv s = 0!
      exact iteratedDeriv_eval_eq_zero_of_dvd_pow (k := r) (dvd_mul_left _ _) hgt
  · intro hns; exact absurd (Finset.mem_range.mpr hs) hns

set_option maxHeartbeats 800000 in
/-- **정리 25A.7 (순수 실해석학 1차원 Hermite 보간 상계)**:
`h ≥ 1`, `Δ ≥ 1`, `S = h * Δ`이고 `f : ℝ → ℝ`이 `ContDiff ℝ ⊤ f`일 때,
노드 `x_i = 2 * i + 1` (`i : Fin h`, 모두 `[1, 2h - 1] ⊆ [0, 2h]`)에 대해
- `∀ ξ ∈ Set.Icc 0 (2 * h), |iteratedDeriv S f ξ| ≤ M_S`
- `∀ i : Fin h, ∀ s < Δ, |iteratedDeriv s f (2 * i.val + 1)| ≤ M_d`
이면, 임의의 `x ∈ Set.Icc (0 : ℝ) (2 * (h : ℝ))`에 대해:
  `|f x| ≤ ((2 * h : ℝ) ^ S / (S.factorial : ℝ)) * M_S + (4 * (h : ℝ)) ^ (S + 2) * M_d`! -/
theorem hermite_interp_bound {h Δ : ℕ} (hh : 1 ≤ h) (hΔ : 1 ≤ Δ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) {M_S M_d : ℝ} (hMS : 0 ≤ M_S) (hMd : 0 ≤ M_d)
    (hfS : ∀ ξ ∈ Set.Icc (0 : ℝ) (2 * (h : ℝ)), |iteratedDeriv (h * Δ) f ξ| ≤ M_S)
    (hfd : ∀ i : Fin h, ∀ s < Δ, |iteratedDeriv s f ((2 * i.val + 1 : ℕ) : ℝ)| ≤ M_d)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (2 * (h : ℝ))) :
    |f x| ≤ ((2 * (h : ℝ)) ^ (h * Δ) / ((h * Δ).factorial : ℝ)) * M_S +
      (4 * (h : ℝ)) ^ (h * Δ + 2) * M_d := by
  set S : ℕ := h * Δ
  have hS_pos : 1 ≤ S := Nat.mul_pos hh hΔ
  let node : Fin h → ℝ := fun i => ((2 * i.val + 1 : ℕ) : ℝ)
  have hnode_in : ∀ i : Fin h, node i ∈ Set.Icc (0 : ℝ) (2 * (h : ℝ)) := by
    intro i; dsimp [node]
    have hi := i.isLt
    constructor
    · positivity
    · exact_mod_cast (show 2 * i.val + 1 ≤ 2 * h by omega)
  have hnode_sep : ∀ i j : Fin h, i ≠ j → (2 : ℝ) ≤ |node i - node j| := by
    intro i j hij
    dsimp [node]
    have hne : i.val ≠ j.val := fun h' => hij (Fin.ext h')
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg (by push_cast; linarith [show (i.val : ℝ) + 1 ≤ (j.val : ℝ) by exact_mod_cast hlt])]
      push_cast; linarith [show (i.val : ℝ) + 1 ≤ (j.val : ℝ) by exact_mod_cast hlt]
    · rw [abs_of_pos (by push_cast; linarith [show (j.val : ℝ) + 1 ≤ (i.val : ℝ) by exact_mod_cast hgt])]
      push_cast; linarith [show (j.val : ℝ) + 1 ≤ (i.val : ℝ) by exact_mod_cast hgt]
  -- 1) 명시적 Lagrange 기저 L_i 와 절단 역다항식 invPoly_i 로 Hermite 다항식 Q 구성!
  let L : Fin h → Polynomial ℝ := fun i =>
    ∏ j ∈ Finset.univ.erase i, Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))
  let geomTrunc : ℝ → Polynomial ℝ := fun c =>
    ∑ k ∈ Finset.range Δ, Polynomial.C ((-c) ^ k) * Polynomial.X ^ k
  let invPoly : Fin h → Polynomial ℝ := fun i =>
    (∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹)) ^ Δ
  let fTaylor : Fin h → Polynomial ℝ := fun i =>
    ∑ s ∈ Finset.range Δ, Polynomial.C (iteratedDeriv s f (node i) / (s.factorial : ℝ)) * Polynomial.X ^ s
  let T_u : Fin h → Polynomial ℝ := fun i =>
    ∑ r ∈ Finset.range Δ, Polynomial.C ((fTaylor i * invPoly i).coeff r) * Polynomial.X ^ r
  let T : Fin h → Polynomial ℝ := fun i => (T_u i).comp (Polynomial.X - Polynomial.C (node i))
  let Q : Polynomial ℝ := ∑ i : Fin h, (L i ^ Δ) * T i
  -- 2) Q 의 차수 < S = h * Δ
  have hQ_deg : ∀ k, S ≤ k → Q.coeff k = 0 := by
    intro k hk
    dsimp only [Q]
    rw [poly_coeff_finset_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hL_deg : (L i).natDegree ≤ h - 1 := by
      dsimp only [L]
      calc Polynomial.natDegree (∏ j ∈ Finset.univ.erase i,
              Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j)))
          ≤ ∑ j ∈ Finset.univ.erase i,
              (Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact le_trans Polynomial.natDegree_mul_le (by simp)
        _ = (Finset.univ.erase i).card := by simp
        _ = h - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hT_deg : (T i).natDegree ≤ Δ - 1 := by
      dsimp only [T]
      have hTu_deg : (T_u i).natDegree ≤ Δ - 1 := by
        dsimp only [T_u]
        refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun r hr => ?_⟩
        have hr_lt := Finset.mem_range.mp hr
        exact le_trans Polynomial.natDegree_mul_le (by simp; omega)
      calc ((T_u i).comp (Polynomial.X - Polynomial.C (node i))).natDegree
          ≤ (T_u i).natDegree * (Polynomial.X - Polynomial.C (node i)).natDegree :=
            Polynomial.natDegree_comp_le
        _ ≤ Δ - 1 := by rw [Polynomial.natDegree_X_sub_C, mul_one]; exact hTu_deg
    have hprod_deg : (L i ^ Δ * T i).natDegree ≤ (h - 1) * Δ + (Δ - 1) := by
      calc (L i ^ Δ * T i).natDegree
          ≤ (L i ^ Δ).natDegree + (T i).natDegree := Polynomial.natDegree_mul_le
        _ ≤ Δ * (L i).natDegree + (Δ - 1) := add_le_add Polynomial.natDegree_pow_le hT_deg
        _ ≤ Δ * (h - 1) + (Δ - 1) := add_le_add (Nat.mul_le_mul_left Δ hL_deg) le_rfl
        _ = (h - 1) * Δ + (Δ - 1) := by ring
    have hlt_S : (h - 1) * Δ + (Δ - 1) < S := by
      have : (h - 1) * Δ + Δ = h * Δ := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hh]
      dsimp [S]; omega
    omega
  -- 3) Hermite 보간 조건: ∀ j : Fin h, ∀ s < Δ, iteratedDeriv s Q.eval (node j) = iteratedDeriv s f (node j)!
  have hQ_interp : ∀ j : Fin h, ∀ s < Δ,
      iteratedDeriv s (fun t => Q.eval t) (node j) = iteratedDeriv s f (node j) := by
    intro j s hs
    -- 각 항 i ≠ j 는 (X - C (node j))^Δ 로 나누어 떨어짐; i = j 항은 fTaylor j (X - node j) 와 mod (X - node j)^Δ 합동!
    have hL_shift : ∀ i : Fin h,
        (L i).comp (Polynomial.X + Polynomial.C (node i)) =
          ∏ k ∈ Finset.univ.erase i, (1 + Polynomial.C ((node i - node k)⁻¹) * Polynomial.X) := by
      intro i
      dsimp only [L]
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne_ik : node i - node k ≠ 0 := by
        have := hnode_sep i k (Finset.ne_of_mem_erase hk).symm
        intro h0; rw [h0, abs_zero] at this; linarith
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hring : Polynomial.C ((node i - node k)⁻¹) * (Polynomial.X + Polynomial.C (node i) - Polynomial.C (node k)) =
          Polynomial.C ((node i - node k)⁻¹ * (node i - node k)) +
            Polynomial.C ((node i - node k)⁻¹) * Polynomial.X := by
        rw [Polynomial.C_mul, Polynomial.C_sub]; ring
      rw [hring, inv_mul_cancel₀ hne_ik, Polynomial.C_1]
    have hgeom_inv : ∀ c : ℝ,
        Polynomial.X ^ Δ ∣ (1 + Polynomial.C c * Polynomial.X) * geomTrunc c - 1 := by
      intro c
      have htel : (1 + Polynomial.C c * Polynomial.X) * geomTrunc c =
          1 - Polynomial.C ((-c) ^ Δ) * Polynomial.X ^ Δ := by
        dsimp only [geomTrunc]
        rw [add_mul, one_mul, Finset.mul_sum]
        have hshift : ∑ k ∈ Finset.range Δ,
            Polynomial.C c * Polynomial.X * (Polynomial.C ((-c) ^ k) * Polynomial.X ^ k) =
            ∑ k ∈ Finset.range Δ, -(Polynomial.C ((-c) ^ (k + 1)) * Polynomial.X ^ (k + 1)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ, pow_succ, Polynomial.C_mul, Polynomial.C_neg]; ring
        rw [hshift, Finset.sum_neg_distrib, ← sub_eq_add_neg]
        -- 망원합: ∑_{k < Δ} a_k - ∑_{k < Δ} a_{k+1} = a_0 - a_Δ!
        let a : ℕ → Polynomial ℝ := fun k => Polynomial.C ((-c) ^ k) * Polynomial.X ^ k
        have htele : ∑ k ∈ Finset.range Δ, a k - ∑ k ∈ Finset.range Δ, a (k + 1) = a 0 - a Δ := by
          rw [← Finset.sum_sub_distrib]
          have h := Finset.sum_range_sub' a Δ
          exact h
        have ha0 : a 0 = 1 := by simp [a]
        simpa [a, ha0] using htele
      rw [htel]
      refine ⟨-Polynomial.C ((-c) ^ Δ), by ring⟩
    -- 곱의 mod X^Δ 합동: ∏ (1 + c_k X) * ∏ geomTrunc c_k ≡ 1 (mod X^Δ)!
    have hprod_inv : Polynomial.X ^ Δ ∣
        ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * invPoly j - 1 := by
      have h1 : ∀ (s_set : Finset (Fin h)) (A B : Fin h → Polynomial ℝ),
          (∀ k ∈ s_set, Polynomial.X ^ Δ ∣ A k * B k - 1) →
          Polynomial.X ^ Δ ∣ (∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k) - 1 := by
        intro s_set A B hAB
        classical
        induction s_set using Finset.induction_on with
        | empty => simp
        | insert a s_set ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h1 := hAB a (Finset.mem_insert_self _ _)
          have h2 := ih (fun k hk => hAB k (Finset.mem_insert_of_mem hk))
          have hid : (A a * ∏ k ∈ s_set, A k) * (B a * ∏ k ∈ s_set, B k) - 1 =
              (A a * B a - 1) * ((∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k)) +
              ((∏ k ∈ s_set, A k) * (∏ k ∈ s_set, B k) - 1) := by ring
          rw [hid]
          exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
      have hbase := h1 (Finset.univ.erase j)
        (fun k => 1 + Polynomial.C ((node j - node k)⁻¹) * Polynomial.X)
        (fun k => geomTrunc ((node j - node k)⁻¹))
        (fun k _ => hgeom_inv _)
      rw [← hL_shift j] at hbase
      -- P * Q - 1 ≡ 0 ⇒ P^Δ * Q^Δ - 1 = (P*Q - 1) * ∑ (PQ)^r ≡ 0!
      have hpow : Polynomial.X ^ Δ ∣
          ((L j).comp (Polynomial.X + Polynomial.C (node j)) *
            ∏ k ∈ Finset.univ.erase j, geomTrunc ((node j - node k)⁻¹)) ^ Δ - 1 ^ Δ := by
        exact dvd_trans hbase (sub_dvd_pow_sub_pow _ 1 Δ)
      rw [mul_pow, one_pow] at hpow
      exact hpow
    -- T_u j ≡ fTaylor j * invPoly j (mod X^Δ)!
    have hTu_mod : Polynomial.X ^ Δ ∣ fTaylor j * invPoly j - T_u j := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub]
      dsimp only [T_u]
      rw [poly_coeff_finset_sum, Finset.sum_eq_single d]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, sub_self]
      · intro r _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnd; exact absurd (Finset.mem_range.mpr hd) hnd
    -- 따라서 L_j^Δ * T_j - (fTaylor j).comp (X - node j) 는 (X - node j)^Δ 로 나누어 떨어짐!
    have hdiag_dvd : (Polynomial.X - Polynomial.C (node j)) ^ Δ ∣
        (L j ^ Δ) * T j - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) := by
      have h_u : Polynomial.X ^ Δ ∣
          ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * T_u j - fTaylor j := by
        have hid : ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * T_u j - fTaylor j =
            fTaylor j * (((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * invPoly j - 1) -
            ((L j).comp (Polynomial.X + Polynomial.C (node j))) ^ Δ * (fTaylor j * invPoly j - T_u j) := by
          ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hprod_inv _) (dvd_mul_of_dvd_right hTu_mod _)
      rcases h_u with ⟨W, hW⟩
      refine ⟨W.comp (Polynomial.X - Polynomial.C (node j)), ?_⟩
      have hcomp := congrArg (fun P => P.comp (Polynomial.X - Polynomial.C (node j))) hW
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
      have hcancel : (L j).comp ((Polynomial.X + Polynomial.C (node j)).comp
          (Polynomial.X - Polynomial.C (node j))) = L j := by
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X]
      rw [Polynomial.comp_assoc, hcancel] at hcomp
      exact hcomp
    -- 이제 Q - (fTaylor j).comp (X - node j) 가 (X - node j)^Δ 로 나누어 떨어짐!
    have hQ_sub_dvd : (Polynomial.X - Polynomial.C (node j)) ^ Δ ∣
        Q - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) := by
      have hsplit : Q = (L j ^ Δ) * T j + ∑ i ∈ Finset.univ.erase j, (L i ^ Δ) * T i := by
        dsimp only [Q]
        exact (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      rw [hsplit, add_sub_right_comm]
      refine dvd_add hdiag_dvd (Finset.dvd_sum fun i hi => ?_)
      have hj_in : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩
      have hfactor : Polynomial.X - Polynomial.C (node j) ∣ L i := by
        dsimp only [L]
        exact dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hj_in)
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hfactor Δ) _
    have hdiff_zero := iteratedDeriv_eval_eq_zero_of_dvd_pow hQ_sub_dvd hs
    have hfn_sub : (fun t => (Q - (fTaylor j).comp (Polynomial.X - Polynomial.C (node j))).eval t) =
        (fun t => Q.eval t) - (fun t => ((fTaylor j).comp (Polynomial.X - Polynomial.C (node j))).eval t) := by
      funext t; simp [Polynomial.eval_sub]
    rw [hfn_sub, iteratedDeriv_sub ((poly_contDiff Q).contDiffAt.of_le (by simp))
        ((poly_contDiff ((fTaylor j).comp (Polynomial.X - Polynomial.C (node j)))).contDiffAt.of_le (by simp))] at hdiff_zero
    have heq_t : iteratedDeriv s (fun t => Q.eval t) (node j) =
        iteratedDeriv s (fun t => ((fTaylor j).comp (Polynomial.X - Polynomial.C (node j))).eval t) (node j) :=
      sub_eq_zero.mp hdiff_zero
    rw [heq_t]
    have hcomp_taylor : (fTaylor j).comp (Polynomial.X - Polynomial.C (node j)) =
        ∑ r ∈ Finset.range Δ,
          Polynomial.C (iteratedDeriv r f (node j) / (r.factorial : ℝ)) *
            (Polynomial.X - Polynomial.C (node j)) ^ r := by
      dsimp only [fTaylor]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hcomp_taylor]
    exact iteratedDeriv_taylor_poly (fun r => iteratedDeriv r f (node j)) (node j) s hs
  -- 4) Q(x) 의 ℓ¹ 노름 상계: |Q.eval x| ≤ (4 * h)^(S + 2) * M_d!
  have hQ_bound : |Q.eval x| ≤ (4 * (h : ℝ)) ^ (S + 2) * M_d := by
    have h2h_ge1 : (1 : ℝ) ≤ 2 * (h : ℝ) := by
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith only [this]
    have hL_eval : ∀ i : Fin h, |(L i).eval x| ≤ (h : ℝ) ^ (h - 1) := by
      intro i
      dsimp only [L]
      rw [Polynomial.eval_prod, Finset.abs_prod]
      calc ∏ j ∈ Finset.univ.erase i,
            |(Polynomial.C ((node i - node j)⁻¹) * (Polynomial.X - Polynomial.C (node j))).eval x|
          ≤ ∏ _j ∈ Finset.univ.erase i, (h : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j hj => ?_
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
              abs_mul, abs_inv]
            have hsep : (2 : ℝ) ≤ |node i - node j| := hnode_sep i j (Finset.ne_of_mem_erase hj).symm
            have hnum : |x - node j| ≤ 2 * (h : ℝ) := by
              have hnj := hnode_in j
              rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hnj.1, hnj.2]
            rw [inv_mul_eq_div, div_le_iff₀ (by linarith only [hsep])]
            have hh_nn : (0 : ℝ) ≤ (h : ℝ) := by positivity
            nlinarith only [hsep, hnum, hh_nn]
        _ = (h : ℝ) ^ (h - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin]
    have hgeom_l1 : ∀ c : ℝ, |c| ≤ 1 / 2 → polyL1Norm (geomTrunc c) ≤ 2 := by
      intro c hc
      have hdeg : ∀ k, Δ ≤ k → (geomTrunc c).coeff k = 0 := fun k hk => by
        dsimp only [geomTrunc]
        rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt := Finset.mem_range.mp hr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [polyL1Norm_eq_sum_range hdeg]
      calc ∑ k ∈ Finset.range Δ, |(geomTrunc c).coeff k|
          ≤ ∑ k ∈ Finset.range Δ, (1 / 2 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k hk => ?_
            dsimp only [geomTrunc]
            rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, abs_pow, abs_neg]
              exact pow_le_pow_left₀ (abs_nonneg c) hc k
            · intro r _ hne
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
            · intro hnk; exact absurd hk hnk
        _ ≤ 2 := by
            have hgeom := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) Δ
            rw [hgeom]
            have hrew : ((1 / 2 : ℝ) ^ Δ - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ Δ := by ring
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ Δ := by positivity
            linarith only [hrew, hnn]
    have hinv_l1 : ∀ i : Fin h, polyL1Norm (invPoly i) ≤ (2 : ℝ) ^ ((h - 1) * Δ) := by
      intro i
      dsimp only [invPoly]
      calc polyL1Norm ((∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹)) ^ Δ)
          ≤ (polyL1Norm (∏ j ∈ Finset.univ.erase i, geomTrunc ((node i - node j)⁻¹))) ^ Δ :=
            polyL1Norm_pow_le _ Δ
        _ ≤ (∏ j ∈ Finset.univ.erase i, polyL1Norm (geomTrunc ((node i - node j)⁻¹))) ^ Δ :=
            pow_le_pow_left₀ (polyL1Norm_nonneg _) (polyL1Norm_prod_le _ _) Δ
        _ ≤ (∏ _j ∈ Finset.univ.erase i, (2 : ℝ)) ^ Δ := by
            refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => polyL1Norm_nonneg _) ?_ Δ
            refine Finset.prod_le_prod (fun _ _ => polyL1Norm_nonneg _) fun j hj => ?_
            refine hgeom_l1 _ ?_
            rw [abs_inv]
            have hsep := hnode_sep i j (Finset.ne_of_mem_erase hj).symm
            rw [one_div, inv_le_inv₀ (by linarith only [hsep]) (by norm_num)]
            exact hsep
        _ = (2 : ℝ) ^ ((h - 1) * Δ) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hfT_l1 : ∀ i : Fin h, polyL1Norm (fTaylor i) ≤ (Δ : ℝ) * M_d := by
      intro i
      have hdeg : ∀ k, Δ ≤ k → (fTaylor i).coeff k = 0 := fun k hk => by
        dsimp only [fTaylor]
        rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt := Finset.mem_range.mp hr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      rw [polyL1Norm_eq_sum_range hdeg]
      calc ∑ k ∈ Finset.range Δ, |(fTaylor i).coeff k|
          ≤ ∑ _k ∈ Finset.range Δ, M_d := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_lt := Finset.mem_range.mp hk
            dsimp only [fTaylor]
            rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, abs_div,
                  abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
              have hfac_ge1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
              calc |iteratedDeriv k f (node i)| / (k.factorial : ℝ)
                  ≤ |iteratedDeriv k f (node i)| / 1 :=
                    div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hfac_ge1
                _ = |iteratedDeriv k f (node i)| := div_one _
                _ ≤ M_d := hfd i k hk_lt
            · intro r _ hne
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
            · intro hnk; exact absurd hk hnk
        _ = (Δ : ℝ) * M_d := by simp
    have hTu_l1 : ∀ i : Fin h, polyL1Norm (T_u i) ≤ (Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d := by
      intro i
      have hdeg : ∀ k, Δ ≤ k → (T_u i).coeff k = 0 := fun k hk => by
        dsimp only [T_u]
        rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt := Finset.mem_range.mp hr
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
      have hle_prod : polyL1Norm (T_u i) ≤ polyL1Norm (fTaylor i * invPoly i) := by
        rw [polyL1Norm_eq_sum_range hdeg]
        calc ∑ k ∈ Finset.range Δ, |(T_u i).coeff k|
            = ∑ k ∈ Finset.range Δ, |(fTaylor i * invPoly i).coeff k| := by
              refine Finset.sum_congr rfl fun k hk => ?_
              dsimp only [T_u]
              rw [poly_coeff_finset_sum, Finset.sum_eq_single k]
              · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
              · intro r _ hne
                rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
              · intro hnk; exact absurd hk hnk
          _ ≤ ∑ k ∈ Finset.range (max Δ ((fTaylor i * invPoly i).natDegree + 1)),
                |(fTaylor i * invPoly i).coeff k| :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (le_max_left _ _)) (fun _ _ _ => abs_nonneg _)
          _ = polyL1Norm (fTaylor i * invPoly i) :=
              (polyL1Norm_eq_sum_range fun k hk =>
                Polynomial.coeff_eq_zero_of_natDegree_lt
                  (by have := le_max_right Δ ((fTaylor i * invPoly i).natDegree + 1); omega)).symm
      calc polyL1Norm (T_u i)
          ≤ polyL1Norm (fTaylor i * invPoly i) := hle_prod
        _ ≤ polyL1Norm (fTaylor i) * polyL1Norm (invPoly i) := polyL1Norm_mul_le _ _
        _ ≤ ((Δ : ℝ) * M_d) * (2 : ℝ) ^ ((h - 1) * Δ) :=
            mul_le_mul (hfT_l1 i) (hinv_l1 i) (polyL1Norm_nonneg _) (by positivity)
        _ = (Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d := by ring
    dsimp only [Q]
    rw [poly_eval_finset_sum]
    calc |∑ i : Fin h, ((L i ^ Δ) * T i).eval x|
        ≤ ∑ i : Fin h, |((L i ^ Δ) * T i).eval x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin h, ((Δ : ℝ) * (2 * (h : ℝ)) ^ S * M_d) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_pow, abs_mul, abs_pow]
          have h1 : |(L i).eval x| ^ Δ ≤ ((h : ℝ) ^ (h - 1)) ^ Δ :=
            pow_le_pow_left₀ (abs_nonneg _) (hL_eval i) Δ
          have h2 : |(T i).eval x| ≤ polyL1Norm (T_u i) * (2 * (h : ℝ)) ^ Δ := by
            dsimp only [T]
            rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            refine abs_eval_le_polyL1Norm_mul_pow h2h_ge1 (fun k hk => ?_) ?_
            · dsimp only [T_u]
              rw [poly_coeff_finset_sum]
              refine Finset.sum_eq_zero fun r hr => ?_
              have hr_lt := Finset.mem_range.mp hr
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
            · have hni := hnode_in i
              rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hni.1, hni.2]
          have h2' : |(T i).eval x| ≤ ((Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d) * (2 * (h : ℝ)) ^ Δ :=
            le_trans h2 (mul_le_mul_of_nonneg_right (hTu_l1 i) (by positivity))
          calc |(L i).eval x| ^ Δ * |(T i).eval x|
              ≤ ((h : ℝ) ^ (h - 1)) ^ Δ * (((Δ : ℝ) * (2 : ℝ) ^ ((h - 1) * Δ) * M_d) * (2 * (h : ℝ)) ^ Δ) :=
                mul_le_mul h1 h2' (abs_nonneg _) (by positivity)
            _ = (Δ : ℝ) * (((2 * (h : ℝ)) ^ ((h - 1) * Δ)) * (2 * (h : ℝ)) ^ Δ) * M_d := by
                rw [← pow_mul, mul_pow]; ring
            _ = (Δ : ℝ) * (2 * (h : ℝ)) ^ S * M_d := by
                rw [← pow_add]
                have hexp : (h - 1) * Δ + Δ = S := by
                  dsimp [S]; rw [← Nat.add_one_mul, Nat.sub_add_cancel hh]
                rw [hexp]
      _ = (h : ℝ) * (Δ : ℝ) * (2 * (h : ℝ)) ^ S * M_d := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ (4 * (h : ℝ)) ^ (S + 2) * M_d := by
          -- h * Δ = S ≤ 2^S ≤ 2^(S + 2) ⇒ S * (2h)^S ≤ 2^S * (2h)^S = (4h)^S ≤ (4h)^(S+2)!
          have hS_le_2S : (h : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ S := by
            have hnat : h * Δ ≤ 2 ^ (h * Δ) := (Nat.lt_two_pow_self).le
            exact_mod_cast hnat
          have h4h_ge1 : (1 : ℝ) ≤ 4 * (h : ℝ) := by
            have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
            linarith only [this]
          have hpow_le : (4 * (h : ℝ)) ^ S ≤ (4 * (h : ℝ)) ^ (S + 2) :=
            pow_le_pow_right₀ h4h_ge1 (by omega)
          have hmul_le : (h : ℝ) * (Δ : ℝ) * (2 * (h : ℝ)) ^ S ≤ (4 * (h : ℝ)) ^ (S + 2) := by
            calc (h : ℝ) * (Δ : ℝ) * (2 * (h : ℝ)) ^ S
                ≤ (2 : ℝ) ^ S * (2 * (h : ℝ)) ^ S :=
                  mul_le_mul_of_nonneg_right hS_le_2S (by positivity)
              _ = (4 * (h : ℝ)) ^ S := by rw [← mul_pow]; ring_nf
              _ ≤ (4 * (h : ℝ)) ^ (S + 2) := hpow_le
          exact mul_le_mul_of_nonneg_right hmul_le hMd
  -- 5) 일반화 Rolle 로 나머지 |f x - Q.eval x| ≤ ((2h)^S / S!) * M_S 증명!
  have hrem : |f x - Q.eval x| ≤ ((2 * (h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S := by
    by_cases hx_node : ∃ i : Fin h, x = node i
    · rcases hx_node with ⟨i, rfl⟩
      have h0 := hQ_interp i 0 (by omega)
      simp only [iteratedDeriv_zero] at h0
      rw [h0, sub_self, abs_zero]
      positivity
    · push Not at hx_node
      let ω : Polynomial ℝ := ∏ i : Fin h, (Polynomial.X - Polynomial.C (node i)) ^ Δ
      have hω_eval : ∀ t, ω.eval t = ∏ i : Fin h, (t - node i) ^ Δ := fun t => by
        dsimp only [ω]
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      have hω_ne : ω.eval x ≠ 0 := by
        rw [hω_eval]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero Δ (sub_ne_zero.mpr (hx_node i))
      have hω_abs : |ω.eval x| ≤ (2 * (h : ℝ)) ^ S := by
        rw [hω_eval, Finset.abs_prod]
        calc ∏ i : Fin h, |(x - node i) ^ Δ|
            ≤ ∏ _i : Fin h, (2 * (h : ℝ)) ^ Δ := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
              rw [abs_pow]
              have hni := hnode_in i
              have habs : |x - node i| ≤ 2 * (h : ℝ) := by
                rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hni.1, hni.2]
              exact pow_le_pow_left₀ (abs_nonneg _) habs Δ
          _ = (2 * (h : ℝ)) ^ S := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm Δ h]
      have hω_monic : ω.Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (node i)).pow Δ
      have hω_deg : ω.natDegree = S := by
        dsimp only [ω]
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (node i)).pow Δ]
        simp [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, S]
      let c_ratio : ℝ := (f x - Q.eval x) / ω.eval x
      let φ : ℝ → ℝ := fun t => f t - Q.eval t - c_ratio * ω.eval t
      have hφ_cd : ContDiff ℝ ⊤ φ :=
        (hf.sub (poly_contDiff Q)).sub (contDiff_const.mul (poly_contDiff ω))
      -- φ 는 모든 node i 에서 중복도 Δ, 그리고 x 에서 중복도 1 의 영점을 가진다!
      -- 정렬된 리스트 pts_all 구성: x 를 정렬된 node 리스트에 삽입!
      let baseList : List (ℝ × ℕ) := (List.finRange h).map fun i => (node i, Δ)
      let pts_all : List (ℝ × ℕ) :=
        baseList.filter (fun p => p.1 < x) ++ [(x, 1)] ++ baseList.filter (fun p => x < p.1)
      have hbase_pair : (baseList.map Prod.fst).Pairwise (· < ·) := by
        dsimp only [baseList]
        rw [List.map_map, List.pairwise_map]
        have hfr : (List.finRange h).Pairwise (· < ·) := List.pairwise_lt_finRange h
        refine hfr.imp fun {i j} hij => ?_
        dsimp only [Function.comp_apply, node]
        exact_mod_cast (show 2 * i.val + 1 < 2 * j.val + 1 by omega)
      have hbase_disj : ∀ p ∈ baseList, p.1 < x ∨ x < p.1 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        exact lt_or_gt_of_ne (hx_node i).symm
      have hpts_pair : (pts_all.map Prod.fst).Pairwise (· < ·) := by
        dsimp only [pts_all]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append, List.pairwise_append]
        refine ⟨⟨?_, by simp, ?_⟩, ?_, ?_⟩
        · exact hbase_pair.sublist (List.Sublist.map Prod.fst (List.filter_sublist))
        · intro a ha b hb
          simp only [List.mem_singleton] at hb; subst hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
          exact of_decide_eq_true (List.mem_filter.mp hp).2
        · exact hbase_pair.sublist (List.Sublist.map Prod.fst (List.filter_sublist))
        · intro a ha b hb
          rcases List.mem_map.mp hb with ⟨q, hq, rfl⟩
          have hxq : x < q.1 := of_decide_eq_true (List.mem_filter.mp hq).2
          rcases List.mem_append.mp ha with ha1 | ha2
          · rcases List.mem_map.mp ha1 with ⟨p, hp, rfl⟩
            exact lt_trans (of_decide_eq_true (List.mem_filter.mp hp).2) hxq
          · simp only [List.mem_singleton] at ha2; subst ha2; exact hxq
      have hpts_mem : ∀ p ∈ pts_all, (0 : ℝ) ≤ p.1 ∧ p.1 ≤ 2 * (h : ℝ) ∧ 1 ≤ p.2 := by
        intro p hp
        dsimp only [pts_all] at hp
        simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hp
        rcases hp with (⟨hp, _⟩ | rfl) | ⟨hp, _⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          exact ⟨(hnode_in i).1, (hnode_in i).2, hΔ⟩
        · exact ⟨hx.1, hx.2, le_rfl⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          exact ⟨(hnode_in i).1, (hnode_in i).2, hΔ⟩
      have hpts_zero : ∀ p ∈ pts_all, ∀ s < p.2, iteratedDeriv s φ p.1 = 0 := by
        intro p hp s hs
        dsimp only [pts_all] at hp
        simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hp
        rcases hp with (⟨hp, _⟩ | rfl) | ⟨hp, _⟩
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          have h1 : iteratedDeriv s φ (node i) =
              iteratedDeriv s f (node i) - iteratedDeriv s (fun t => Q.eval t) (node i) -
              c_ratio * iteratedDeriv s (fun t => ω.eval t) (node i) := by
            dsimp only [φ]
            have hcd_f : ContDiffAt ℝ s f (node i) := hf.contDiffAt.of_le (by simp)
            have hcd_Q : ContDiffAt ℝ s (fun t => Q.eval t) (node i) := (poly_contDiff Q).contDiffAt.of_le (by simp)
            have hcd_ω : ContDiffAt ℝ s (fun t => c_ratio * ω.eval t) (node i) :=
              (contDiff_const.mul (poly_contDiff ω)).contDiffAt.of_le (by simp)
            have h1_s : iteratedDeriv s ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) (node i) =
                iteratedDeriv s (fun t => f t - Q.eval t) (node i) -
                  iteratedDeriv s (fun t => c_ratio * ω.eval t) (node i) :=
              iteratedDeriv_sub (hcd_f.sub hcd_Q) hcd_ω
            have h2_s : iteratedDeriv s (f - fun t => Q.eval t) (node i) =
                iteratedDeriv s f (node i) - iteratedDeriv s (fun t => Q.eval t) (node i) :=
              iteratedDeriv_sub hcd_f hcd_Q
            change iteratedDeriv s ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) (node i) = _
            rw [h1_s, show (fun t => f t - Q.eval t) = f - (fun t => Q.eval t) from rfl, h2_s,
                iteratedDeriv_const_mul_field]
          rw [h1, hQ_interp i s hs, sub_self, zero_sub]
          have hω_dvd : (Polynomial.X - Polynomial.C (node i)) ^ Δ ∣ ω :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          rw [iteratedDeriv_eval_eq_zero_of_dvd_pow hω_dvd hs, mul_zero, neg_zero]
        · have hs0 : s = 0 := by omega
          subst hs0
          simp only [iteratedDeriv_zero, φ, c_ratio]
          rw [div_mul_cancel₀ _ hω_ne, sub_self]
        · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          have h1 : iteratedDeriv s φ (node i) =
              iteratedDeriv s f (node i) - iteratedDeriv s (fun t => Q.eval t) (node i) -
              c_ratio * iteratedDeriv s (fun t => ω.eval t) (node i) := by
            dsimp only [φ]
            have hcd_f : ContDiffAt ℝ s f (node i) := hf.contDiffAt.of_le (by simp)
            have hcd_Q : ContDiffAt ℝ s (fun t => Q.eval t) (node i) := (poly_contDiff Q).contDiffAt.of_le (by simp)
            have hcd_ω : ContDiffAt ℝ s (fun t => c_ratio * ω.eval t) (node i) :=
              (contDiff_const.mul (poly_contDiff ω)).contDiffAt.of_le (by simp)
            have h1_s : iteratedDeriv s ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) (node i) =
                iteratedDeriv s (fun t => f t - Q.eval t) (node i) -
                  iteratedDeriv s (fun t => c_ratio * ω.eval t) (node i) :=
              iteratedDeriv_sub (hcd_f.sub hcd_Q) hcd_ω
            have h2_s : iteratedDeriv s (f - fun t => Q.eval t) (node i) =
                iteratedDeriv s f (node i) - iteratedDeriv s (fun t => Q.eval t) (node i) :=
              iteratedDeriv_sub hcd_f hcd_Q
            change iteratedDeriv s ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) (node i) = _
            rw [h1_s, show (fun t => f t - Q.eval t) = f - (fun t => Q.eval t) from rfl, h2_s,
                iteratedDeriv_const_mul_field]
          rw [h1, hQ_interp i s hs, sub_self, zero_sub]
          have hω_dvd : (Polynomial.X - Polynomial.C (node i)) ^ Δ ∣ ω :=
            Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          rw [iteratedDeriv_eval_eq_zero_of_dvd_pow hω_dvd hs, mul_zero, neg_zero]
      have hpts_sum : S + 1 ≤ (pts_all.map Prod.snd).sum := by
        -- baseList 의 모든 원소는 p.1 < x 또는 x < p.1 중 정확히 하나!
        have hpart : ((baseList.filter (fun p => p.1 < x)).map Prod.snd).sum +
            ((baseList.filter (fun p => x < p.1)).map Prod.snd).sum = (baseList.map Prod.snd).sum := by
          have haux : ∀ L : List (ℝ × ℕ), (∀ p ∈ L, p.1 < x ∨ x < p.1) →
              ((L.filter (fun p => p.1 < x)).map Prod.snd).sum +
              ((L.filter (fun p => x < p.1)).map Prod.snd).sum = (L.map Prod.snd).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons p tl ih =>
              intro hall
              have hp_or := hall p (by simp)
              have ih_tl := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
              rcases hp_or with hlt | hgt
              · have hnot : ¬ x < p.1 := not_lt.mpr hlt.le
                simp only [List.filter_cons, decide_eq_true hlt, decide_eq_false hnot,
                  Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
                omega
              · have hnot : ¬ p.1 < x := not_lt.mpr hgt.le
                simp only [List.filter_cons, decide_eq_false hnot, decide_eq_true hgt,
                  Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
                omega
          exact haux baseList hbase_disj
        have hbase_sum : (baseList.map Prod.snd).sum = S := by
          dsimp only [baseList]
          rw [List.map_map]
          have hmap : ((Prod.snd ∘ fun i : Fin h => (node i, Δ))) = fun _ => Δ := rfl
          rw [hmap, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
        dsimp only [pts_all]
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil, add_zero]
        omega
      rcases exists_iteratedDeriv_eq_zero_of_mult_zeros S 0 (2 * (h : ℝ)) φ hφ_cd
          pts_all hpts_pair hpts_mem hpts_zero hpts_sum with ⟨ξ, hξ, hφS⟩
      -- φ^(S)(ξ) = f^(S)(ξ) - 0 - c_ratio * S! = 0 ⇒ f x - Q.eval x = (ω.eval x / S!) * f^(S)(ξ)!
      have hφS_exp : iteratedDeriv S φ ξ =
          iteratedDeriv S f ξ - iteratedDeriv S (fun t => Q.eval t) ξ -
          c_ratio * iteratedDeriv S (fun t => ω.eval t) ξ := by
        dsimp only [φ]
        have hcd_f : ContDiffAt ℝ S f ξ := hf.contDiffAt.of_le (by simp)
        have hcd_Q : ContDiffAt ℝ S (fun t => Q.eval t) ξ := (poly_contDiff Q).contDiffAt.of_le (by simp)
        have hcd_ω : ContDiffAt ℝ S (fun t => c_ratio * ω.eval t) ξ :=
          (contDiff_const.mul (poly_contDiff ω)).contDiffAt.of_le (by simp)
        have h1_s : iteratedDeriv S ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) ξ =
            iteratedDeriv S (fun t => f t - Q.eval t) ξ -
              iteratedDeriv S (fun t => c_ratio * ω.eval t) ξ :=
          iteratedDeriv_sub (hcd_f.sub hcd_Q) hcd_ω
        have h2_s : iteratedDeriv S (f - fun t => Q.eval t) ξ =
            iteratedDeriv S f ξ - iteratedDeriv S (fun t => Q.eval t) ξ :=
          iteratedDeriv_sub hcd_f hcd_Q
        change iteratedDeriv S ((fun t => f t - Q.eval t) - (fun t => c_ratio * ω.eval t)) ξ = _
        rw [h1_s, show (fun t => f t - Q.eval t) = f - (fun t => Q.eval t) from rfl, h2_s,
            iteratedDeriv_const_mul_field]
      rw [hφS_exp, iteratedDeriv_poly_eq_zero_of_natDegree_lt hQ_deg ξ, sub_zero,
          iteratedDeriv_monic_pow_eq_factorial S ω hω_deg hω_monic ξ] at hφS
      have hfac_pos : (0 : ℝ) < (S.factorial : ℝ) := by positivity
      have hrem_eq : f x - Q.eval x = (ω.eval x / (S.factorial : ℝ)) * iteratedDeriv S f ξ := by
        have hc_eq : c_ratio * (S.factorial : ℝ) = iteratedDeriv S f ξ := by linarith only [hφS]
        dsimp only [c_ratio] at hc_eq
        field_simp [hω_ne, hfac_pos.ne'] at hc_eq ⊢
        linarith only [hc_eq]
      rw [hrem_eq, abs_mul, abs_div, abs_of_pos hfac_pos]
      exact mul_le_mul (div_le_div_of_nonneg_right hω_abs hfac_pos.le) (hfS ξ hξ) (abs_nonneg _) (by positivity)
  -- 6) 삼각부등식: |f x| ≤ |f x - Q x| + |Q x|!
  calc |f x| = |(f x - Q.eval x) + Q.eval x| := by ring_nf
    _ ≤ |f x - Q.eval x| + |Q.eval x| := abs_add_le _ _
    _ ≤ ((2 * (h : ℝ)) ^ S / (S.factorial : ℝ)) * M_S + (4 * (h : ℝ)) ^ (S + 2) * M_d :=
        add_le_add hrem hQ_bound

end Hermite

end AbcResearch
