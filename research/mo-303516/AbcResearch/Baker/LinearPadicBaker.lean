/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Core.SignedPadicPhases

/-!
# 모듈 32B2: 선형-지수 $p$-진 $n$-로그 Baker 정리 (`LinearPadicBaker`)

## 수학적 돌파구: `7 + ε` → `1 + ε` 선형 장벽 돌파의 핵심 엔진!
기존 `SingleExpPadicBaker` (`7 + ε`) 대비 4가지 시너지 최적화로 지수 $p^3 \to p^1$, $n^{4n} \to n^n$,
$W^{2n} \to (W_1 + n \log(n W_1 + 2))^n$, $\ell_p^n \to 1$을 달성한다:

1. **고정 $\ell$ 분할 (소수 장벽 $\ell_p^n$ 완전 제거)**:
   - $p \ge 5$: `SignedPadicPhases`의 고정 $\ell = 2$ + `Zsqrtd g` 이차 리프팅 + $2^{n+1} \times 2^{n+1}$ 부호 행렬
   - $p \in \{2, 3\}$: `SingleExpPadicBaker`의 고정 $\ell = 5$ ($5 \nmid p(p-1)$)
2. **선형 $\bmod p$ 코셋 ($p^3 \to p^1$)**:
   - $p \ge 5$에서 `p`개 코셋 + `ValGe p 1` $p$-진 지수/로그 + `p^(h Δ / 4)` 임계값
   - $p \in \{2, 3\}$에서 $p^3 \le 27 \le 14 p$
3. **단체(Simplex) Siegel 카운팅 (`simplexFinset`)**:
   - $|\{\tau : \sum \tau_j \le T_0\}| = \binom{T_0 + d}{d} \le \left(\frac{8(T_0 + d)}{d+1}\right)^d$로 $n^n$ 1승 상쇄!
4. **기하급수적 도함수 예산 분배 (Geometric-Decay Derivative Budget)**:
   - 각 반감 단계 $j < K$에서 박스 차수가 $2^{-j}$로, 배가 단계 $k < R$에서 노드 수가 $2^k h_0$로 변하므로
     $\delta_{j, k} \approx \frac{8 A_0}{2^k h_0} + \frac{16 n U}{2^j}$를 사용하면
     $\sum_{j < K, k < R} \delta_{j, k} \le \frac{16 K A_0}{h_0} + 32 R n U + K R$로 **덧셈 $(K + R)$** 만 남는다!

## 주 정리
- `linear_padic_n_log_baker`:
  $$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} - \prod_{i=0}^{n-1} q_i^{v_i}\right)
    \le 2^{24 n + 54} \cdot p \cdot \Omega \cdot \big(W_1 + n \log(n W_1 + 2)\big)^{n + 5}$$
- `linear_padic_n_log_baker_sum`: 합 $\prod q_i^{u_i} + \prod q_i^{v_i}$ 버전!
-/

namespace AbcResearch

open Finset

/-! ## 1. 단체(Simplex) 카운팅: `simplexFinset` -/

/-- 차원 `d`, 총차수 상한 `T`의 단체 격자점 집합 $\{\tau : \text{Fin } d \to \mathbb{N} \mid \sum \tau_j \le T\}$. -/
def simplexFinset (d T : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (T + 1)).filter
    (fun τ => ∑ j : Fin d, τ j ≤ T)

lemma mem_simplexFinset {d T : ℕ} {τ : Fin d → ℕ} :
    τ ∈ simplexFinset d T ↔ ∑ j : Fin d, τ j ≤ T := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hj : τ j ≤ ∑ i : Fin d, τ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- 파스칼 합 항등식: $\sum_{m=0}^{T} \binom{m + d}{d} = \binom{T + d + 1}{d + 1}$. -/
private lemma sum_range_add_choose_eq (d T : ℕ) :
    ∑ m ∈ Finset.range (T + 1), (m + d).choose d = (T + d + 1).choose (d + 1) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
    have h2 : k + 1 + d = k + d + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + d + 1) d, Nat.succ_eq_add_one]
    omega

/-- **정리 32B2.1 (`card_simplexFinset`)**:
$\#(\text{simplexFinset } d\ T) = \binom{T + d}{d}$. -/
theorem card_simplexFinset (d T : ℕ) :
    (simplexFinset d T).card = (T + d).choose d := by
  induction d generalizing T with
  | zero =>
    have huniv : simplexFinset 0 T = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro τ; exact mem_simplexFinset.mpr (by simp)
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ d ih =>
    have hfib : (simplexFinset (d + 1) T).card =
        ∑ k ∈ Finset.range (T + 1),
          ((simplexFinset (d + 1) T).filter (fun τ => τ (Fin.last d) = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext τ
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hτ
          refine ⟨τ (Fin.last d), ?_, hτ, rfl⟩
          have hsum := mem_simplexFinset.mp hτ
          have hle : τ (Fin.last d) ≤ ∑ i : Fin (d + 1), τ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        · rintro ⟨_, _, hτ, _⟩; exact hτ
      · intro k₁ _ k₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro τ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    have hcard_k : ∀ k ∈ Finset.range (T + 1),
        ((simplexFinset (d + 1) T).filter (fun τ => τ (Fin.last d) = k)).card =
          (simplexFinset d (T - k)).card := by
      intro k hk
      have hk_le : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.card_bij (fun τ _ => Fin.init τ) ?_ ?_ ?_
      · intro τ hτ
        obtain ⟨hmem, hlast⟩ := Finset.mem_filter.mp hτ
        rw [mem_simplexFinset] at hmem ⊢
        rw [Fin.sum_univ_castSucc, hlast] at hmem
        have hinit : ∑ j : Fin d, Fin.init τ j = ∑ j : Fin d, τ j.castSucc :=
          Finset.sum_congr rfl fun j _ => rfl
        rw [hinit]; omega
      · intro τ₁ h1 τ₂ h2 heq
        have hl1 := (Finset.mem_filter.mp h1).2
        have hl2 := (Finset.mem_filter.mp h2).2
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hl1, hl2]
        · exact congrFun heq j
      · intro σ hσ
        refine ⟨Fin.snoc σ k, ?_, by simp⟩
        rw [Finset.mem_filter, mem_simplexFinset]
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        have hcast : ∑ j : Fin d, (Fin.snoc σ k : Fin (d + 1) → ℕ) j.castSucc = ∑ j : Fin d, σ j :=
          Finset.sum_congr rfl fun j _ => by simp
        rw [hcast]
        have hσ_le := mem_simplexFinset.mp hσ
        omega
    rw [Finset.sum_congr rfl hcard_k]
    have hsum_ih : ∑ k ∈ Finset.range (T + 1), (simplexFinset d (T - k)).card =
        ∑ k ∈ Finset.range (T + 1), ((T - k) + d).choose d :=
      Finset.sum_congr rfl fun k _ => ih (T - k)
    have href : ∑ m ∈ Finset.range (T + 1), (m + d).choose d =
        ∑ k ∈ Finset.range (T + 1), (T - k + d).choose d := by
      rw [← Finset.sum_range_reflect (fun m => (m + d).choose d) (T + 1)]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun m => Nat.choose m d) (by omega)
    rw [hsum_ih, ← href, sum_range_add_choose_eq]
    exact congrArg (fun m => Nat.choose m (d + 1)) (by omega)

/-- **정리 32B2.2 (`card_simplexFinset_real_le`)**:
$d \ge 1$에 대해 $\#(\text{simplexFinset } d\ T) \le \left(\frac{8 (T + d)}{d + 1}\right)^d$! -/
theorem card_simplexFinset_real_le {d : ℕ} (hd : 1 ≤ d) (T : ℕ) :
    ((simplexFinset d T).card : ℝ) ≤ (8 * ((T : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := by
  rw [card_simplexFinset]
  have hdesc : d.factorial * (T + d).choose d ≤ (T + d) ^ d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (T + d) d
  have hdesc_r : (d.factorial : ℝ) * (((T + d).choose d : ℕ) : ℝ) ≤ ((T : ℝ) + (d : ℝ)) ^ d := by
    have : ((d.factorial * (T + d).choose d : ℕ) : ℝ) ≤ (((T + d) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using this
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hchoose_le : (((T + d).choose d : ℕ) : ℝ) ≤ ((T : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr (by linarith only [hdesc_r])
  have hexp_fac : ((d : ℝ) + 1) ^ d / (d.factorial : ℝ) ≤ Real.exp ((d : ℝ) + 1) :=
    Real.pow_div_factorial_le_exp ((d : ℝ) + 1) hd1_pos.le d
  have hexp_le_8 : Real.exp ((d : ℝ) + 1) ≤ (8 : ℝ) ^ d := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2d : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith only [hd_r]
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [h1, hsq, Real.exp_pos 1]
    calc Real.exp ((d : ℝ) + 1)
        ≤ Real.exp ((d : ℕ) * (2 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h2d])
      _ = (Real.exp 2) ^ d := Real.exp_nat_mul (2 : ℝ) d
      _ ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 2).le he2 d
  have hfac_bound : ((d : ℝ) + 1) ^ d / (d.factorial : ℝ) ≤ (8 : ℝ) ^ d :=
    le_trans hexp_fac hexp_le_8
  have hrew : (8 * ((T : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d =
      ((T : ℝ) + (d : ℝ)) ^ d / ((d : ℝ) + 1) ^ d * (8 : ℝ) ^ d := by
    rw [div_pow, mul_pow]; ring
  rw [hrew]
  have hstep : ((T : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) =
      ((T : ℝ) + (d : ℝ)) ^ d / ((d : ℝ) + 1) ^ d * (((d : ℝ) + 1) ^ d / (d.factorial : ℝ)) := by
    field_simp [pow_ne_zero d hd1_pos.ne', hfac_pos.ne']
  rw [hstep] at hchoose_le
  exact le_trans hchoose_le (mul_le_mul_of_nonneg_left hfac_bound (by positivity))

/-! ## 2. 통합 파라미터 정의 및 부등식 일괄 검증 (`linear_baker_param_bounds`) -/

/-- 선형-지수 $p$-진 Baker 정리의 기본 로그 크기 $W_1$. -/
noncomputable def linearPadicW1 {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  Real.log ((2 * B : ℝ) + 2) +
    Real.log ((∏ i : Fin n, Real.log (q i : ℝ)) + 2) +
    Real.log ((p : ℝ) + 2) +
    Real.log ((n : ℝ) + 2) + 4

/-- 선형-지수 $p$-진 Baker 정리의 주 로그 크기 $W_* = W_1 + n \log(n W_1 + 2)$. -/
noncomputable def linearPadicWStar {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  linearPadicW1 p q B + (n : ℝ) * Real.log ((n : ℝ) * linearPadicW1 p q B + 2)

/-- 선형-지수 $p$-진 $n$-로그 Baker 상한 표현식:
$$2^{24 n + 54} \cdot p \cdot \Omega \cdot \big(W_1 + n \log(n W_1 + 2)\big)^{n + 5}.$$ -/
noncomputable def linearPadicBakerExpr {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  (2 : ℝ) ^ (54 + 24 * n) * (p : ℝ) * (∏ i : Fin n, Real.log (q i : ℝ)) *
    (linearPadicWStar p q B) ^ (5 + n)

/-- 기하급수 합 상한: $\sum_{k=0}^{m-1} (1 / 2)^k \le 2$. -/
private lemma sum_half_pow_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have hgeom : ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k = 2 * (1 - ((1 : ℝ) / 2) ^ m) := by
    have h := geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1) m
    rw [h]; ring
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
  linarith only [hnn]

/-- `∑ k < m, c / 2^k ≤ 2 * c` (`0 ≤ c`). -/
private lemma sum_div_two_pow_le (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k ∈ Finset.range m, c / (2 : ℝ) ^ k ≤ 2 * c := by
  have hrew : ∑ k ∈ Finset.range m, c / (2 : ℝ) ^ k =
      c * ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hrew]
  nlinarith only [hc, sum_half_pow_le_two m]

/-- 실수 곱이 1 이상임을 보이는 보조정리 (`∀ i ∈ s, 1 ≤ f i → 1 ≤ ∏ i ∈ s, f i`). -/
private lemma real_one_le_prod_lin {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith only [ha, hs]

/-- 보조: `b ≠ 0`, `|b| ≤ B`이면 `(padicValInt p b : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2)`. -/
private lemma padicValInt_le_two_log {p : ℕ} (hp : p.Prime) {b : ℤ} {B : ℕ}
    (hb_ne : b ≠ 0) (hb_le : |b| ≤ (B : ℤ)) :
    (padicValInt p b : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnat_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb_ne
  have hdvd : p ^ padicValInt p b ∣ b.natAbs := by
    rw [padicValInt]
    exact sun_pow_padicValNat_dvd p b.natAbs
  have hpow_le : p ^ padicValInt p b ≤ b.natAbs := Nat.le_of_dvd hnat_pos hdvd
  have h2pow : 2 ^ padicValInt p b ≤ b.natAbs :=
    le_trans (Nat.pow_le_pow_left hp.two_le _) hpow_le
  have hba_le : b.natAbs ≤ B := by
    have h1 := abs_le.mp hb_le; omega
  have h2pow_r : (2 : ℝ) ^ padicValInt p b ≤ (2 * B : ℝ) + 2 := by
    have : ((2 ^ padicValInt p b : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans h2pow hba_le
    push_cast at this
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith only [this, hBnn]
  have hlog : (padicValInt p b : ℝ) * Real.log 2 ≤ Real.log ((2 * B : ℝ) + 2) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ padicValInt p b := by positivity
    have := Real.log_le_log hpos h2pow_r
    rwa [Real.log_pow] at this
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hvn : (0 : ℝ) ≤ (padicValInt p b : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hvn]

/-- 통합 파라미터 묶음: `p ≥ 5` (`ℓ = 2`)와 `p ∈ {2, 3}` (`ℓ = 5`) 양쪽에서
모든 실수/자연수 부등식을 단 한 번에 검증한다! -/
private structure LinearParamSetup (d : ℕ) where
  U : ℝ
  K : ℕ
  h0 : ℕ
  T0 : ℕ
  L : Fin (d + 1) → ℕ
  L_cap : ℕ
  A0 : ℝ
  δ_step : ℕ → ℕ → ℕ
  Δ2_step : ℕ → ℕ
  Δ3_step : ℕ → ℕ
  M_sieg : ℕ
  hU_ge10 : 10 ≤ U
  h4U_lt_2K : 4 * U < (2 : ℝ) ^ K
  hh0_ge16 : 16 ≤ h0
  hh0_dvd4 : 4 ∣ h0
  hT0_ge_d : d ≤ T0
  hL_le_cap : ∀ i, L i ≤ L_cap
  hL_cap_le : (L_cap : ℝ) ≤ 3 * U
  hL_div_2K : ∀ i, L i / 2 ^ K = 0
  hMsieg_pos : 1 ≤ M_sieg
  hA0_pos : 0 < A0
  hδ_ge1 : ∀ j k, 1 ≤ δ_step j k
  hΔ2_ge1 : ∀ j, 1 ≤ Δ2_step j
  hΔ3_ge1 : ∀ j, 1 ≤ Δ3_step j

set_option maxHeartbeats 600000 in
/-- **보조정리 32B2.3 (`linear_baker_param_bounds`, 통합 파라미터 부등식 검증)**:
$d \ge 1$, 소수 $p$, 소수들 $q_i$ ($i \in \text{Fin}(d+1)$), $B \ge 2$,
코셋 수 $1 \le C_{\text{coset}} \le 27 p$, 차수 $1 \le D_{\text{rad}}$,
배가 횟수 $R \le 3 d + 7$ ($16 D_{\text{rad}} \le 2^R$)에 대해,
Siegel 조건, 기하급수 도함수 예산, Phase 1/2/3 아르키메데스 부등식,
그리고 $V$ 상한 $\le \text{linearPadicBakerExpr}$를 모두 만족하는 파라미터 묶음이 존재한다! -/
private lemma linear_baker_param_bounds {d p B C_coset D_rad R : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime)
    (hC_pos : 1 ≤ C_coset) (hC_le : C_coset ≤ 27 * p)
    (hD_pos : 1 ≤ D_rad) (hR_le : R ≤ 3 * d + 7) (h16D_le : 16 * D_rad ≤ 2 ^ R) :
    ∃ P : LinearParamSetup d,
      -- (1) L i = ⌊U / log q_i⌋₊ 및 M_sieg 정의
      (∀ i, P.L i = ⌊P.U / Real.log (q i : ℝ)⌋₊) ∧
      (P.M_sieg = (2 * B * P.L_cap) ^ P.T0 * (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0) ∧
      -- (2) Siegel 조건: 2 * C_coset * h0 * #(simplexFinset d T0) < ∏ (L i + 1)
      (2 * C_coset * (P.h0 * (simplexFinset d P.T0).card) < ∏ i : Fin (d + 1), (P.L i + 1)) ∧
      -- (3) 기하급수 도함수 총 예산 ≤ T0
      (∑ j ∈ Finset.range P.K,
        ((∑ k ∈ Finset.range R, P.δ_step j k) + P.Δ2_step j + P.Δ3_step j) ≤ P.T0) ∧
      -- (4) 아르키메데스 크기 상한: N0 ≤ ∏(L i + 1)이면 N0 * (2 * N0 * M_sieg) * (2 B L_cap)^T0 ≤ exp A0
      (((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℝ) *
        (2 * ((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℝ) * (P.M_sieg : ℝ)) *
        ((2 * B * P.L_cap : ℕ) : ℝ) ^ P.T0 ≤ Real.exp P.A0) ∧
      -- (5) Phase 1 아르키메데스 부등식
      (∀ j < P.K, ∀ k < R,
        Real.exp (P.A0 + (2 * (2 ^ k * P.h0) : ℕ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) <
          (p : ℝ) ^ ((2 ^ k * P.h0) * P.δ_step j k / 4)) ∧
      -- (6) Phase 2 아르키메데스 부등식
      (∀ j < P.K,
        (Real.exp (P.A0 + ((P.h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j))) ^ D_rad <
          (p : ℝ) ^ ((2 ^ R * P.h0) * P.Δ2_step j / 4)) ∧
      -- (7) Phase 3 아르키메데스 부등식
      (∀ j < P.K,
        Real.exp (P.A0 + (P.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) <
          (p : ℝ) ^ (P.h0 * P.Δ3_step j / 4)) ∧
      -- (8) V 요구치 상한 (Phase 1/2/3 모두 포함)
      (∀ r_bd : ℕ, (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) →
        (∀ j < P.K, ∀ k < R,
          ((2 * ((2 ^ k * P.h0) * P.δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B) ∧
        (∀ j < P.K,
          ((2 * ((2 ^ R * P.h0) * P.Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B) ∧
        (∀ j < P.K,
          ((2 * (P.h0 * P.Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B)) := by
  let n : ℕ := d + 1
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Ω : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ)
  have hlogq_ge : ∀ i : Fin (d + 1), (0.5 : ℝ) < Real.log (q i : ℝ) := fun i => by
    have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2]
  have hOm_pos : 0 < Ω := Finset.prod_pos fun i _ => by linarith only [hlogq_ge i]
  have h2n_Om : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2n : (2 : ℝ) ^ n = ∏ _i : Fin (d + 1), (2 : ℝ) := by simp [n]
    rw [h2n, show Ω = ∏ i : Fin (d + 1), Real.log (q i : ℝ) from rfl, ← Finset.prod_mul_distrib]
    exact real_one_le_prod_lin Finset.univ _ fun i _ => by linarith only [hlogq_ge i]
  set W1 : ℝ := linearPadicW1 p q B
  set Wstar : ℝ := linearPadicWStar p q B
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogB_nn : 0 ≤ Real.log ((2 * B : ℝ) + 2) := Real.log_nonneg (by linarith only [hB_ge2])
  have hlogOm_nn : 0 ≤ Real.log (Ω + 2) := Real.log_nonneg (by linarith only [hOm_pos])
  have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp_ge2])
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith only [hn_ge2])
  have hW1_ge4 : 4 ≤ W1 := by
    dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogOm_nn, hlogp_nn, hlogn_nn]
  have hlog_nW1_ge2 : 2 ≤ Real.log ((n : ℝ) * W1 + 2) := by
    have h10 : (10 : ℝ) ≤ (n : ℝ) * W1 + 2 := by nlinarith only [hn_ge2, hW1_ge4]
    have he2 : Real.exp 2 < 10 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, hsq, Real.exp_pos 1]
    have hle := Real.log_le_log (Real.exp_pos 2) (le_trans he2.le h10)
    rwa [Real.log_exp] at hle
  have hWstar_ge_W1 : W1 ≤ Wstar := by
    dsimp only [Wstar, linearPadicWStar]
    have : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) * W1 + 2) := by positivity
    linarith only [this]
  have hWstar_ge4 : 4 ≤ Wstar := le_trans hW1_ge4 hWstar_ge_W1
  have h2n_le_Wstar : 2 * (n : ℝ) ≤ Wstar := by
    dsimp only [Wstar, linearPadicWStar]
    nlinarith only [hW1_ge4, hlog_nW1_ge2, hn_ge2]
  have hWstar_le_sq : Wstar ≤ ((n : ℝ) * W1 + 2) ^ 2 := by
    have hlog_le : Real.log ((n : ℝ) * W1 + 2) ≤ (n : ℝ) * W1 + 2 :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have h1 : Wstar ≤ W1 + (n : ℝ) * ((n : ℝ) * W1 + 2) := by
      dsimp only [Wstar, linearPadicWStar]
      nlinarith only [hlog_le, hn_pos]
    have h2 : W1 + (n : ℝ) * ((n : ℝ) * W1 + 2) ≤ ((n : ℝ) * W1 + 2) ^ 2 := by
      have hnW1_ge8 : 8 ≤ (n : ℝ) * W1 := by nlinarith only [hn_ge2, hW1_ge4]
      have hn2W1 : (n : ℝ) * ((n : ℝ) * W1) ≤ ((n : ℝ) * W1) ^ 2 := by
        have h1 : (n : ℝ) ≤ (n : ℝ) * W1 := by nlinarith only [hn_pos, hW1_ge4]
        nlinarith only [h1, hnW1_ge8]
      nlinarith only [hn_ge2, hW1_ge4, hnW1_ge8, hn2W1]
    linarith only [h1, h2]
  have hlog_Wstar : Real.log Wstar ≤ 2 * Real.log ((n : ℝ) * W1 + 2) := by
    have h1 := Real.log_le_log (by linarith only [hWstar_ge4] : (0 : ℝ) < Wstar) hWstar_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  -- 파라미터 U, K, h0, T0 설정
  set U : ℝ := (2 : ℝ) ^ (20 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d)
  set K : ℕ := 200 + ⌊200 * Wstar⌋₊
  have hU_pos : 0 < U := by positivity
  have hU_ge10 : 10 ≤ U := by
    have hsplit : U = (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) * Wstar ^ (3 + d) := by
      dsimp only [U]
      have hpow : (2 : ℝ) ^ (20 + 20 * n) = (2 : ℝ) ^ (20 + 19 * n) * (2 : ℝ) ^ n := by
        rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
      rw [hpow]; ring
    rw [hsplit]
    have h1 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 + 19 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ Wstar ^ (3 + d) := one_le_pow₀ (by linarith only [hWstar_ge4])
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) := by
      nlinarith only [h1, h2n_Om]
    have h4 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) := by
      nlinarith only [h1, h2n_Om]
    have h5 : (2 : ℝ) ^ 20 * 2 ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) := by
      nlinarith only [h4, hp_ge2]
    nlinarith only [h5, h2]
  have hK_ge : 200 * Wstar ≤ (K : ℝ) := by
    dsimp only [K]; push_cast
    have := Nat.lt_floor_add_one (200 * Wstar)
    linarith only [this]
  have hK_le : (K : ℝ) ≤ 250 * Wstar := by
    dsimp only [K]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 200 * Wstar)
    linarith only [this, hWstar_ge4]
  have hlog_4U : Real.log (4 * U) ≤ 17 * Wstar := by
    have h4U_eq : 4 * U = (2 : ℝ) ^ (22 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d) := by
      dsimp only [U]
      have hpow : (2 : ℝ) ^ (22 + 20 * n) = 4 * (2 : ℝ) ^ (20 + 20 * n) := by
        have : 22 + 20 * n = 2 + (20 + 20 * n) := by omega
        rw [this, pow_add]; norm_num
      rw [hpow]; ring
    rw [h4U_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hOm_pos.ne',
        Real.log_mul (by positivity) (by linarith only [hp_ge2] : (p : ℝ) ≠ 0),
        Real.log_pow, Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have ht1 : ((22 + 20 * n : ℕ) : ℝ) * Real.log 2 ≤ 11 * Wstar := by
      push_cast; nlinarith only [hlog2_le, h2n_le_Wstar, hWstar_ge4]
    have ht2 : Real.log (p : ℝ) ≤ Wstar := by
      have hp1 := Real.log_le_log (by linarith only [hp_ge2]) (by linarith : (p : ℝ) ≤ (p : ℝ) + 2)
      have hp2 : Real.log ((p : ℝ) + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogOm_nn, hlogn_nn]
      linarith only [hp1, hp2, hWstar_ge_W1]
    have ht3 : Real.log Ω ≤ Wstar := by
      have ho1 := Real.log_le_log hOm_pos (by linarith : Ω ≤ Ω + 2)
      have ho2 : Real.log (Ω + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogp_nn, hlogn_nn]
      linarith only [ho1, ho2, hWstar_ge_W1]
    have ht4 : ((3 + d : ℕ) : ℝ) * Real.log Wstar ≤ 4 * Wstar := by
      have hd3_le : ((3 + d : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : 3 + d ≤ 2 * n := by omega
        exact_mod_cast this
      have hlog_nn : 0 ≤ Real.log Wstar := Real.log_nonneg (by linarith only [hWstar_ge4])
      have hnw : (n : ℝ) * Real.log ((n : ℝ) * W1 + 2) ≤ Wstar := by
        dsimp only [Wstar, linearPadicWStar]; linarith only [hW1_ge4]
      nlinarith only [hd3_le, hlog_Wstar, hlog_nn, hnw]
    linarith only [ht1, ht2, ht3, ht4]
  have h4U_lt_2K : 4 * U < (2 : ℝ) ^ K := by
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlt : Real.log (4 * U) < (K : ℝ) * Real.log 2 := by
      nlinarith only [hlog_4U, hK_ge, hlog2, hWstar_ge4]
    rw [← Real.log_pow] at hlt
    exact (Real.log_lt_log_iff (mul_pos (by norm_num : (0 : ℝ) < 4) hU_pos)
      (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mp hlt
  have hlog_6BU : Real.log (6 * (B : ℝ) * U) ≤ 18 * Wstar := by
    have hle : 6 * (B : ℝ) * U ≤ ((2 * B : ℝ) + 2) * (4 * U) := by
      nlinarith only [hB_ge2, hU_pos]
    have h1 := Real.log_le_log (by positivity) hle
    conv_rhs at h1 => rw [Real.log_mul (by linarith only [hB_ge2]) (by positivity)]
    have hB1 : Real.log ((2 * B : ℝ) + 2) ≤ Wstar := by
      have : Real.log ((2 * B : ℝ) + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogOm_nn, hlogp_nn, hlogn_nn]
      linarith only [this, hWstar_ge_W1]
    linarith only [h1, hB1, hlog_4U]
  have hlog_6BU_pos : 0 < Real.log (6 * (B : ℝ) * U) :=
    Real.log_pos (by nlinarith only [hB_ge2, hU_ge10])
  -- h0, T0, L, L_cap, A0 정의
  set h0 : ℕ := 4 * (⌊25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U)⌋₊ + 4)
  have hh0_ge16 : 16 ≤ h0 := by dsimp only [h0]; omega
  have hh0_dvd4 : 4 ∣ h0 := ⟨_, rfl⟩
  have hh0_ge_100 : 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ (h0 : ℝ) := by
    dsimp only [h0]; push_cast
    have := Nat.lt_floor_add_one (25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U))
    linarith only [this]
  have hh0_le : (h0 : ℝ) ≤ (2 : ℝ) ^ 19 * Wstar ^ 2 := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U))
    have h1 : (h0 : ℝ) ≤ 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) + 16 := by
      dsimp only [h0]; push_cast; linarith only [hfl]
    have h2 : 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ 450000 * Wstar ^ 2 := by
      have hnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith only [hK_le, hlog_6BU, hlog_6BU_pos, hnn, hWstar_ge4]
    nlinarith only [h1, h2, hWstar_ge4]
  set T0 : ℕ := ⌊2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U⌋₊ + 2 * d
  have hT0_ge_d : d ≤ T0 := by dsimp only [T0]; omega
  have hT0_ge_main : 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U ≤ (T0 : ℝ) := by
    dsimp only [T0]; conv_rhs => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hfl := Nat.lt_floor_add_one (2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hfl, hd1]
  have hR_le_7n : (R : ℝ) ≤ 7 * (n : ℝ) := by
    have : R ≤ 7 * n := by omega
    exact_mod_cast this
  have hT0_plus_d : ((T0 : ℝ) + (d : ℝ)) ≤ (52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U)
    have h1 : (T0 : ℝ) + (d : ℝ) ≤ 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U + 3 * (d : ℝ) := by
      dsimp only [T0]; push_cast; linarith only [hfl]
    have h3d : 3 * (d : ℝ) ≤ (n : ℝ) * U := by
      have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
      nlinarith only [hdn, hU_ge10]
    linarith only [h1, h3d]
  set L : Fin (d + 1) → ℕ := fun i => ⌊U / Real.log (q i : ℝ)⌋₊
  set L_cap : ℕ := ⌊2 * U⌋₊ + 1
  have hL_le_cap : ∀ i, L i ≤ L_cap := fun i => by
    have h1 : U / Real.log (q i : ℝ) < 2 * U := by
      rw [div_lt_iff₀ (by linarith only [hlogq_ge i])]
      nlinarith only [hlogq_ge i, hU_pos]
    have h2 : L i ≤ ⌊2 * U⌋₊ := Nat.floor_mono h1.le
    dsimp only [L_cap]; omega
  have hL_cap_le : (L_cap : ℝ) ≤ 3 * U := by
    dsimp only [L_cap]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * U)
    linarith only [this, hU_ge10]
  have hL_div_2K : ∀ i, L i / 2 ^ K = 0 := fun i => by
    refine Nat.div_eq_of_lt ?_
    have h1 : (L i : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
      have hle : (L i : ℝ) ≤ (L_cap : ℝ) := Nat.cast_le.mpr (hL_le_cap i)
      rw [Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hle, hL_cap_le, h4U_lt_2K, hU_pos]
    exact (Nat.cast_lt (α := ℝ)).mp h1
  set M_sieg : ℕ := (2 * B * L_cap) ^ T0 * (∏ i : Fin (d + 1), q i ^ L i) ^ h0
  have hMsieg_pos : 1 ≤ M_sieg := by
    dsimp only [M_sieg]
    refine Nat.mul_pos (pow_pos ?_ _) (pow_pos (Finset.prod_pos fun i _ => pow_pos (hprime i).pos _) _)
    have : 1 ≤ L_cap := by dsimp only [L_cap]; omega
    nlinarith only [hB, this]
  set A0 : ℝ := 2 * (n : ℝ) * Real.log (8 * U) + 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) +
    (h0 : ℝ) * (n : ℝ) * U
  have hlog_8U_pos : 0 < Real.log (8 * U) := Real.log_pos (by linarith only [hU_ge10])
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  set δ_step : ℕ → ℕ → ℕ := fun j k =>
    ⌊8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1
  set Δ2_step : ℕ → ℕ := fun j =>
    ⌊A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1
  set Δ3_step : ℕ → ℕ := fun j =>
    ⌊8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1
  -- (2) Siegel 조건 증명
  have hSiegel : 2 * C_coset * (h0 * (simplexFinset d T0).card) < ∏ i : Fin (d + 1), (L i + 1) := by
    set G : ℝ := 8 * (52 * (K : ℝ) + 66 * (R : ℝ) + 29)
    have hG_le : G ≤ (2 : ℝ) ^ 17 * Wstar := by
      dsimp only [G]
      have h52K : 52 * (K : ℝ) ≤ 13000 * Wstar := by linarith only [hK_le]
      have h66R : 66 * (R : ℝ) ≤ 231 * Wstar := by nlinarith only [hR_le_7n, h2n_le_Wstar]
      nlinarith only [h52K, h66R, hWstar_ge4]
    have hsimp_le : ((simplexFinset d T0).card : ℝ) ≤ (G * U) ^ d := by
      refine le_trans (card_simplexFinset_real_le hd T0) (pow_le_pow_left₀ (by positivity) ?_ d)
      have hn_eq : ((d : ℝ) + 1) = (n : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hn_eq, div_le_iff₀ hn_pos]
      have hrew : G * U * (n : ℝ) = 8 * ((52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U) := by
        dsimp only [G]; ring
      rw [hrew]; linarith only [hT0_plus_d]
    have hbox_gt : U ^ n / Ω < ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
      have hprod_lt : (∏ i : Fin (d + 1), (U / Real.log (q i : ℝ))) <
          ∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ) := by
        have hpos1 : ∀ i : Fin (d + 1), 0 < U / Real.log (q i : ℝ) := fun i =>
          div_pos hU_pos (by linarith only [hlogq_ge i])
        have hlt_each : ∀ i : Fin (d + 1), U / Real.log (q i : ℝ) < ((L i + 1 : ℕ) : ℝ) := fun i => by
          dsimp only [L]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hlog_lt : Real.log (∏ i : Fin (d + 1), (U / Real.log (q i : ℝ))) <
            Real.log (∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ)) := by
          rw [Real.log_prod (fun i _ => (hpos1 i).ne'),
              Real.log_prod (fun i _ => (lt_trans (hpos1 i) (hlt_each i)).ne')]
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            Real.log_lt_log (hpos1 i) (hlt_each i)
        exact (Real.log_lt_log_iff (Finset.prod_pos fun i _ => hpos1 i)
          (Finset.prod_pos fun i _ => lt_trans (hpos1 i) (hlt_each i))).mp hlog_lt
      have hprod_eq : ∏ i : Fin (d + 1), (U / Real.log (q i : ℝ)) = U ^ n / Ω := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq] at hprod_lt
      simpa only [Nat.cast_prod] using hprod_lt
    have hC_r : (C_coset : ℝ) ≤ 27 * (p : ℝ) := by exact_mod_cast hC_le
    have hG_pow : G ^ d ≤ (2 : ℝ) ^ (17 * d) * Wstar ^ d := by
      calc G ^ d ≤ ((2 : ℝ) ^ 17 * Wstar) ^ d := pow_le_pow_left₀ (by positivity) hG_le d
        _ = (2 : ℝ) ^ (17 * d) * Wstar ^ d := by rw [mul_pow, ← pow_mul]
    have hU_ge_siegel : 2 * (C_coset : ℝ) * Ω * (h0 : ℝ) * G ^ d ≤ U := by
      have h2C : 2 * (C_coset : ℝ) ≤ (2 : ℝ) ^ 6 * (p : ℝ) := by linarith only [hC_r]
      have hpow_le : (2 : ℝ) ^ (25 + 17 * d) ≤ (2 : ℝ) ^ (20 + 20 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hW_le : Wstar ^ (2 + d) ≤ Wstar ^ (3 + d) :=
        pow_le_pow_right₀ (by linarith only [hWstar_ge4]) (by omega)
      have hW_pos : (0 : ℝ) < Wstar := by linarith only [hWstar_ge4]
      have hG_nn : (0 : ℝ) ≤ G := by
        dsimp only [G]
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        linarith only [hK_nn, hR_nn]
      have hm1 : 2 * (C_coset : ℝ) * Ω ≤ (2 : ℝ) ^ 6 * (p : ℝ) * Ω :=
        mul_le_mul_of_nonneg_right h2C hOm_pos.le
      have hm2 : (2 * (C_coset : ℝ) * Ω) * (h0 : ℝ) ≤
          ((2 : ℝ) ^ 6 * (p : ℝ) * Ω) * ((2 : ℝ) ^ 19 * Wstar ^ 2) :=
        mul_le_mul hm1 hh0_le (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6) (Nat.cast_nonneg p)) hOm_pos.le)
      have hm3 : (2 * (C_coset : ℝ) * Ω * (h0 : ℝ)) * G ^ d ≤
          ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
            ((2 : ℝ) ^ (17 * d) * Wstar ^ d) :=
        mul_le_mul hm2 hG_pow (pow_nonneg hG_nn d)
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6) (Nat.cast_nonneg p)) hOm_pos.le)
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 19) (pow_nonneg hW_pos.le 2)))
      have hrew : ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
            ((2 : ℝ) ^ (17 * d) * Wstar ^ d) =
          (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) := by
        have h1 : (2 : ℝ) ^ 6 * (2 : ℝ) ^ 19 * (2 : ℝ) ^ (17 * d) = (2 : ℝ) ^ (25 + 17 * d) := by
          rw [← pow_add, ← pow_add]
        have h2 : Wstar ^ 2 * Wstar ^ d = Wstar ^ (2 + d) := by
          rw [← pow_add]
        calc ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
              ((2 : ℝ) ^ (17 * d) * Wstar ^ d)
            = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 19 * (2 : ℝ) ^ (17 * d)) * (p : ℝ) * Ω *
                (Wstar ^ 2 * Wstar ^ d) := by ring
          _ = (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) := by rw [h1, h2]
      rw [hrew] at hm3
      have hm4 : (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) ≤ U := by
        dsimp only [U]
        have a1 : (2 : ℝ) ^ (25 + 17 * d) * ((p : ℝ) * Ω) ≤
            (2 : ℝ) ^ (20 + 20 * n) * ((p : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le)
        have a2 := mul_le_mul a1 hW_le (pow_nonneg hW_pos.le _)
          (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le))
        linarith only [a2]
      exact le_trans hm3 hm4
    have hreal_lt : (2 * C_coset * (h0 * (simplexFinset d T0).card) : ℝ) <
        ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
      have h1 : (2 * C_coset * (h0 * (simplexFinset d T0).card) : ℝ) ≤
          2 * (C_coset : ℝ) * (h0 : ℝ) * G ^ d * U ^ d := by
        have hmul := mul_le_mul_of_nonneg_left hsimp_le (by positivity : (0 : ℝ) ≤ 2 * (C_coset : ℝ) * (h0 : ℝ))
        rw [mul_pow] at hmul; linarith only [hmul]
      have h2 : 2 * (C_coset : ℝ) * (h0 : ℝ) * G ^ d * U ^ d ≤ U ^ n / Ω := by
        rw [le_div_iff₀ hOm_pos]
        have hUn : U ^ n = U * U ^ d := by dsimp only [n]; rw [pow_succ']
        rw [hUn]
        have hmul := mul_le_mul_of_nonneg_right hU_ge_siegel (pow_nonneg hU_pos.le d)
        linarith only [hmul]
      exact lt_of_le_of_lt (le_trans h1 h2) hbox_gt
    exact_mod_cast hreal_lt
  -- (3) 기하급수 도함수 총 예산 ≤ T0 증명
  have hBudget : ∑ j ∈ Finset.range K,
      ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) ≤ T0 := by
    have hBudget_r : ((∑ j ∈ Finset.range K,
        ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) : ℕ) : ℝ) ≤ (T0 : ℝ) := by
      have hstep_j : ∀ j : ℕ,
          (((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j : ℕ) : ℝ) ≤
            25 * A0 / (h0 : ℝ) + (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) + ((R : ℝ) + 2) := by
        intro j
        have hδ_sum : ((∑ k ∈ Finset.range R, δ_step j k : ℕ) : ℝ) ≤
            16 * A0 / (h0 : ℝ) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (R : ℝ) := by
          push_cast
          have hle_each : ∀ k ∈ Finset.range R,
              (δ_step j k : ℝ) ≤ (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k +
                (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := fun k _ => by
            dsimp only [δ_step]; rw [Nat.cast_add, Nat.cast_one]
            have hfl := Nat.floor_le (by positivity :
              (0 : ℝ) ≤ 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j)
            have hdiv : 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) = (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
            linarith only [hfl, hdiv]
          calc ∑ k ∈ Finset.range R, (δ_step j k : ℝ)
              ≤ ∑ k ∈ Finset.range R, ((8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k +
                  (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1)) := Finset.sum_le_sum hle_each
            _ = (∑ k ∈ Finset.range R, (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k) +
                  (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ 2 * (8 * A0 / (h0 : ℝ)) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := by
                linarith only [sum_div_two_pow_le R (by positivity : (0 : ℝ) ≤ 8 * A0 / (h0 : ℝ))]
            _ = 16 * A0 / (h0 : ℝ) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (R : ℝ) := by ring
        have hΔ2 : (Δ2_step j : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j + 1 := by
          dsimp only [Δ2_step]; rw [Nat.cast_add, Nat.cast_one]
          have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j)
          linarith only [hfl]
        have hΔ3 : (Δ3_step j : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j + 1 := by
          dsimp only [Δ3_step]; rw [Nat.cast_add, Nat.cast_one]
          have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j)
          linarith only [hfl]
        have hring : (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) =
            (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (n : ℝ) * U / (2 : ℝ) ^ j +
              4 * (n : ℝ) * U / (2 : ℝ) ^ j := by ring
        have hringA : 25 * A0 / (h0 : ℝ) =
            16 * A0 / (h0 : ℝ) + A0 / (h0 : ℝ) + 8 * A0 / (h0 : ℝ) := by ring
        rw [Nat.cast_add, Nat.cast_add]; linarith only [hδ_sum, hΔ2, hΔ3, hring, hringA]
      have htot : ((∑ j ∈ Finset.range K,
          ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) : ℕ) : ℝ) ≤
          25 * (K : ℝ) * A0 / (h0 : ℝ) + 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U + (K : ℝ) * ((R : ℝ) + 2) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.range K, (((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j : ℕ) : ℝ)
            ≤ ∑ j ∈ Finset.range K,
                (25 * A0 / (h0 : ℝ) + (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) + ((R : ℝ) + 2)) :=
              Finset.sum_le_sum fun j _ => hstep_j j
          _ = (K : ℝ) * (25 * A0 / (h0 : ℝ)) +
              (16 * (R : ℝ) + 5) * (∑ j ∈ Finset.range K, ((n : ℝ) * U) / (2 : ℝ) ^ j) +
              (K : ℝ) * ((R : ℝ) + 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ (K : ℝ) * (25 * A0 / (h0 : ℝ)) + (16 * (R : ℝ) + 5) * (2 * ((n : ℝ) * U)) +
              (K : ℝ) * ((R : ℝ) + 2) := by
              have hgeom := sum_div_two_pow_le K (by positivity : (0 : ℝ) ≤ (n : ℝ) * U)
              have h16R : (0 : ℝ) ≤ 16 * (R : ℝ) + 5 := by positivity
              have hmul := mul_le_mul_of_nonneg_left hgeom h16R
              linarith only [hmul]
          _ = 25 * (K : ℝ) * A0 / (h0 : ℝ) + 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U +
              (K : ℝ) * ((R : ℝ) + 2) := by ring
      -- 25 * K * A0 / h0 분해: T0/2 + n + 25 K n U!
      have hKA0 : 25 * (K : ℝ) * A0 / (h0 : ℝ) ≤ (T0 : ℝ) / 2 + (n : ℝ) + 25 * (K : ℝ) * (n : ℝ) * U := by
        have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
        rw [div_le_iff₀ hh0_pos]
        have hlog8_le : Real.log (8 * U) ≤ Real.log (6 * (B : ℝ) * U) :=
          Real.log_le_log (by positivity) (by nlinarith only [hB_ge2, hU_pos])
        have ht1 : 50 * (K : ℝ) * (n : ℝ) * Real.log (8 * U) ≤ (n : ℝ) * (h0 : ℝ) := by
          have h1 : 50 * (K : ℝ) * Real.log (8 * U) ≤ (h0 : ℝ) := by
            have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
            nlinarith only [hh0_ge_100, hlog8_le, hlog_6BU_pos, hKnn]
          nlinarith only [h1, hn_pos]
        have ht2 : 50 * (K : ℝ) * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ ((T0 : ℝ) / 2) * (h0 : ℝ) := by
          have hT0_nn : 0 ≤ (T0 : ℝ) := Nat.cast_nonneg T0
          nlinarith only [hh0_ge_100, hT0_nn]
        have hexp : 25 * (K : ℝ) * A0 =
            50 * (K : ℝ) * (n : ℝ) * Real.log (8 * U) +
            50 * (K : ℝ) * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) +
            25 * (K : ℝ) * (n : ℝ) * U * (h0 : ℝ) := by
          dsimp only [A0]; ring
        linarith only [hexp, ht1, ht2]
      have hKR : (K : ℝ) * ((R : ℝ) + 2) ≤ (K : ℝ) * (n : ℝ) * U := by
        have hR2 : (R : ℝ) + 2 ≤ (n : ℝ) * U := by nlinarith only [hR_le_7n, hU_ge10, hn_ge2]
        have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hR2, hKnn]
      have hn_le : (n : ℝ) ≤ (n : ℝ) * U := by nlinarith only [hn_pos, hU_ge10]
      have hT0_half : 26 * (K : ℝ) * (n : ℝ) * U + 33 * (R : ℝ) * (n : ℝ) * U + 14 * (n : ℝ) * U ≤ (T0 : ℝ) / 2 := by
        have hrew : 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U =
            2 * (26 * (K : ℝ) * (n : ℝ) * U + 33 * (R : ℝ) * (n : ℝ) * U + 14 * (n : ℝ) * U) := by ring
        linarith only [hT0_ge_main, hrew]
      have hRnU_nn : (0 : ℝ) ≤ (R : ℝ) * (n : ℝ) * U := by positivity
      have hnU_nn : (0 : ℝ) ≤ (n : ℝ) * U := by positivity
      have h2_expand : 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U = 32 * (R : ℝ) * (n : ℝ) * U + 10 * (n : ℝ) * U := by ring
      linarith only [htot, hKA0, hKR, hn_le, hT0_half, hRnU_nn, hnU_nn, h2_expand]
    exact_mod_cast hBudget_r
  -- (4) 아르키메데스 크기 상한
  have hArch0 : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) *
      (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) * (M_sieg : ℝ)) *
      ((2 * B * L_cap : ℕ) : ℝ) ^ T0 ≤ Real.exp A0 := by
    have hbox_le : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ≤ (4 * U) ^ n := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ)
          ≤ ∏ _i : Fin (d + 1), (4 * U) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by
              have h1 : (L i : ℝ) ≤ (L_cap : ℝ) := by exact_mod_cast hL_le_cap i
              push_cast; linarith only [h1, hL_cap_le, hU_ge10]
        _ = (4 * U) ^ n := by simp [n]
    have h2N2 : 2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * (n : ℝ) * Real.log (8 * U)) := by
      have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        have : 1 ≤ 2 * n := by omega
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
      have hsq : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ (4 * U) ^ (2 * n) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hbox_le 2
        rw [← pow_mul, mul_comm n 2] at this; exact this
      have hmul : 2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ (8 * U) ^ (2 * n) := by
        have h8 : (2 : ℝ) ^ (2 * n) * (4 * U) ^ (2 * n) = (8 * U) ^ (2 * n) := by
          rw [← mul_pow]; ring
        rw [← h8]; exact mul_le_mul h2n_ge2 hsq (by positivity) (by positivity)
      have hexp : (8 * U) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log (8 * U)) := by
        conv_lhs => rw [← Real.exp_log (mul_pos (by norm_num : (0 : ℝ) < 8) hU_pos), ← Real.exp_nat_mul]
        exact congrArg Real.exp (by rw [Nat.cast_mul, Nat.cast_ofNat])
      linarith only [hmul, hexp]
    have h2BL : ((2 * B * L_cap : ℕ) : ℝ) ≤ 6 * (B : ℝ) * U := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hL_cap_le, hB_ge2]
    have h2BL_pow : ((2 * B * L_cap : ℕ) : ℝ) ^ (2 * T0) ≤
        Real.exp (2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2BL (2 * T0)
      have h2 : (6 * (B : ℝ) * U) ^ (2 * T0) = Real.exp (2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U)) := by
        conv_lhs => rw [← Real.exp_log (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) (by linarith only [hB_ge2])) hU_pos), ← Real.exp_nat_mul]
        exact congrArg Real.exp (by rw [Nat.cast_mul, Nat.cast_ofNat])
      linarith only [h1, h2]
    have hqL_le : (((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ)) ^ h0 ≤ Real.exp ((h0 : ℝ) * (n : ℝ) * U) := by
      have hprod_le : ((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * U) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin (d + 1), ((q i ^ L i : ℕ) : ℝ)
            = ∏ i : Fin (d + 1), Real.exp ((L i : ℝ) * Real.log (q i : ℝ)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              conv_lhs => rw [Nat.cast_pow, ← Real.exp_log (Nat.cast_pos.mpr (hprime i).pos), ← Real.exp_nat_mul]
          _ = Real.exp (∑ i : Fin (d + 1), (L i : ℝ) * Real.log (q i : ℝ)) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp ((n : ℝ) * U) := by
              refine Real.exp_le_exp.mpr ?_
              calc ∑ i : Fin (d + 1), (L i : ℝ) * Real.log (q i : ℝ)
                  ≤ ∑ _i : Fin (d + 1), U := Finset.sum_le_sum fun i _ => by
                    have hfl := Nat.floor_le (div_nonneg hU_pos.le (by linarith only [hlogq_ge i]))
                    exact (le_div_iff₀ (by linarith only [hlogq_ge i])).mp hfl
                _ = (n : ℝ) * U := by simp [n]
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le h0
      rwa [← Real.exp_nat_mul, ← mul_assoc] at hpow
    have hrew : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) *
        (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) * (M_sieg : ℝ)) *
        ((2 * B * L_cap : ℕ) : ℝ) ^ T0 =
        (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2) *
        (((2 * B * L_cap : ℕ) : ℝ) ^ (2 * T0)) *
        (((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ) ^ h0) := by
      dsimp only [M_sieg]; push_cast
      rw [show 2 * T0 = T0 + T0 by omega, pow_add]; ring
    rw [hrew]
    have hmul1 := mul_le_mul h2N2 h2BL_pow (by positivity) (Real.exp_pos _).le
    have hmul2 := mul_le_mul hmul1 hqL_le (by positivity) (by positivity)
    rwa [← Real.exp_add, ← Real.exp_add] at hmul2
  -- (5)(6)(7) Phase 1/2/3 아르키메데스 부등식 (공통: log p > 1/2, 4 ∣ h0)
  have hlogp_gt : (0.5 : ℝ) < Real.log (p : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp_ge2
    linarith [Real.log_two_gt_d9]
  have hPhase1 : ∀ j < K, ∀ k < R,
      Real.exp (A0 + (2 * (2 ^ k * h0) : ℕ) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) <
        (p : ℝ) ^ ((2 ^ k * h0) * δ_step j k / 4) := by
    intro j _ k _
    have h4dvd : 4 ∣ (2 ^ k * h0) * δ_step j k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh0_dvd4 _) _
    have hdiv_eq : (((2 ^ k * h0) * δ_step j k / 4 : ℕ) : ℝ) =
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ ((2 ^ k * h0) * δ_step j k / 4) =
        Real.exp ((((2 ^ k * h0) * δ_step j k / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have hhk_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) := by positivity
    have hδ_gt : 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j < (δ_step j k : ℝ) := by
      dsimp only [δ_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : A0 + 2 * ((2 ^ k * h0 : ℕ) : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) <
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 8 := by
      have h1 := mul_lt_mul_of_pos_left hδ_gt (by positivity : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) / 8)
      have h2 : ((2 ^ k * h0 : ℕ) : ℝ) / 8 *
          (8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j) =
          A0 + 2 * ((2 ^ k * h0 : ℕ) : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) := by
        field_simp [hhk_pos.ne']; ring
      linarith only [h1, h2]
    have hδ_pos : (0 : ℝ) < (δ_step j k : ℝ) := by dsimp only [δ_step]; positivity
    have hprod_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) := mul_pos hhk_pos hδ_pos
    have hlt2 : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 8 <
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    have hcast : ((2 * (2 ^ k * h0) : ℕ) : ℝ) = 2 * ((2 ^ k * h0 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; linarith only [hmul, hlt2]
  have hPhase2 : ∀ j < K,
      (Real.exp (A0 + ((h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) ^ D_rad <
        (p : ℝ) ^ ((2 ^ R * h0) * Δ2_step j / 4) := by
    intro j _
    rw [← Real.exp_nat_mul]
    have h4dvd : 4 ∣ (2 ^ R * h0) * Δ2_step j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh0_dvd4 _) _
    have hdiv_eq : (((2 ^ R * h0) * Δ2_step j / 4 : ℕ) : ℝ) =
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ ((2 ^ R * h0) * Δ2_step j / 4) =
        Real.exp ((((2 ^ R * h0) * Δ2_step j / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have h16D_r : 16 * (D_rad : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast h16D_le
    have hΔ2_gt : A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j < (Δ2_step j : ℝ) := by
      dsimp only [Δ2_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hhR_pos : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) := by positivity
    have hΔ2_pos : (0 : ℝ) < (Δ2_step j : ℝ) := by dsimp only [Δ2_step]; positivity
    have hmul : ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) <
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 8 := by
      have := mul_lt_mul_of_pos_left hΔ2_gt (by positivity : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) / 8)
      linarith only [this]
    have hD_le_lhs : (D_rad : ℝ) * (A0 + ((h0 : ℝ) + 1) * ((n : ℝ) * U / (2 : ℝ) ^ j)) ≤
        ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) := by
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
      have hh0_ge1 : (1 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ h0)
      have hrew : ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) =
          ((2 : ℝ) ^ R / 8) * A0 + ((2 : ℝ) ^ R / 8) * (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hh0_pos.ne']
      rw [hrew]
      have ha1 : (D_rad : ℝ) * A0 ≤ ((2 : ℝ) ^ R / 8) * A0 := by
        nlinarith only [h16D_r, hA0_pos]
      have ha2 : (D_rad : ℝ) * ((h0 : ℝ) + 1) ≤ ((2 : ℝ) ^ R / 8) * (h0 : ℝ) := by
        nlinarith only [h16D_r, hh0_ge1]
      have hterm_nn : (0 : ℝ) ≤ (n : ℝ) * U / (2 : ℝ) ^ j := by positivity
      have ha2' := mul_le_mul_of_nonneg_right ha2 hterm_nn
      linarith only [ha1, ha2']
    have hprod_pos : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) := mul_pos hhR_pos hΔ2_pos
    have hlt2 : ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 8 <
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    linarith only [hD_le_lhs, hmul, hlt2]
  have hPhase3 : ∀ j < K,
      Real.exp (A0 + (h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ (j + 1))) <
        (p : ℝ) ^ (h0 * Δ3_step j / 4) := by
    intro j _
    have h4dvd : 4 ∣ h0 * Δ3_step j := dvd_mul_of_dvd_left hh0_dvd4 _
    have hdiv_eq : ((h0 * Δ3_step j / 4 : ℕ) : ℝ) = (h0 : ℝ) * (Δ3_step j : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ (h0 * Δ3_step j / 4) =
        Real.exp (((h0 * Δ3_step j / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
    have hΔ3_gt : 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j < (Δ3_step j : ℝ) := by
      dsimp only [Δ3_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : A0 + (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ (j + 1)) < (h0 : ℝ) * (Δ3_step j : ℝ) / 8 := by
      have h1 := mul_lt_mul_of_pos_left hΔ3_gt (by positivity : (0 : ℝ) < (h0 : ℝ) / 8)
      have h2 : (h0 : ℝ) / 8 * (8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j) =
          A0 + (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ (j + 1)) := by
        rw [pow_succ]; field_simp [hh0_pos.ne']; ring
      linarith only [h1, h2]
    have hΔ3_pos : (0 : ℝ) < (Δ3_step j : ℝ) := by dsimp only [Δ3_step]; positivity
    have hprod_pos : (0 : ℝ) < (h0 : ℝ) * (Δ3_step j : ℝ) := mul_pos hh0_pos hΔ3_pos
    have hlt2 : (h0 : ℝ) * (Δ3_step j : ℝ) / 8 < (h0 : ℝ) * (Δ3_step j : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    linarith only [hmul, hlt2]
  -- (8) V 요구치 상한 ≤ linearPadicBakerExpr p q B
  have hV_bound : ∀ r_bd : ℕ, (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) →
      (∀ j < K, ∀ k < R,
        ((2 * ((2 ^ k * h0) * δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) ∧
      (∀ j < K,
        ((2 * ((2 ^ R * h0) * Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) ∧
      (∀ j < K,
        ((2 * (h0 * Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) := by
    -- 공통 상한: A0 ≤ 2^21 * Wstar^2 * n * U, 2^R * A0 + 2^R * h0 * (16 n U + 1) ≤ 2^(3n+30) * Wstar^2 * n * U
    have hA0_le : A0 ≤ (2 : ℝ) ^ 21 * Wstar ^ 2 * (n : ℝ) * U := by
      have hlog8 : Real.log (8 * U) ≤ 18 * Wstar :=
        le_trans (Real.log_le_log (by positivity) (by nlinarith only [hB_ge2, hU_pos])) hlog_6BU
      have hT0_le : (T0 : ℝ) ≤ 27000 * Wstar * (n : ℝ) * U := by
        have h1 : 52 * (K : ℝ) + 66 * (R : ℝ) + 29 ≤ 27000 * Wstar := by
          have h52K : 52 * (K : ℝ) ≤ 13000 * Wstar := by linarith only [hK_le]
          have h66R : 66 * (R : ℝ) ≤ 231 * Wstar := by nlinarith only [hR_le_7n, h2n_le_Wstar]
          linarith only [h52K, h66R, hWstar_ge4]
        have h2 : (T0 : ℝ) ≤ (52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith only [hT0_plus_d, hd_nn]
        have hnU_nn : (0 : ℝ) ≤ (n : ℝ) * U := by positivity
        nlinarith only [h1, h2, hnU_nn]
      have ht1 : 2 * (n : ℝ) * Real.log (8 * U) ≤ 36 * Wstar ^ 2 * (n : ℝ) * U := by
        have h1 : 2 * (n : ℝ) * Real.log (8 * U) ≤ 36 * Wstar * (n : ℝ) := by
          nlinarith only [hlog8, hn_pos]
        have h2 : 36 * Wstar * (n : ℝ) ≤ 36 * Wstar ^ 2 * (n : ℝ) * U := by
          have hWU : (1 : ℝ) ≤ Wstar * U := by nlinarith only [hWstar_ge4, hU_ge10]
          have hpos : (0 : ℝ) ≤ 36 * Wstar * (n : ℝ) := by
            have hWpos : (0 : ℝ) < Wstar := by linarith only [hWstar_ge4]
            exact mul_nonneg (mul_nonneg (by norm_num) hWpos.le) hn_pos.le
          have hm := mul_le_mul_of_nonneg_left hWU hpos
          have hring : 36 * Wstar * (n : ℝ) * (Wstar * U) = 36 * Wstar ^ 2 * (n : ℝ) * U := by ring
          linarith only [hm, hring]
        linarith only [h1, h2]
      have ht2 : 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ 972000 * Wstar ^ 2 * (n : ℝ) * U := by
        have hWnn : (0 : ℝ) ≤ Wstar := by linarith only [hWstar_ge4]
        have hm1 : 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤
            2 * (27000 * Wstar * (n : ℝ) * U) * (18 * Wstar) :=
          mul_le_mul (by linarith only [hT0_le]) hlog_6BU hlog_6BU_pos.le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27000) hWnn) hn_pos.le) hU_pos.le))
        have hring : 2 * (27000 * Wstar * (n : ℝ) * U) * (18 * Wstar) = 972000 * Wstar ^ 2 * (n : ℝ) * U := by ring
        linarith only [hm1, hring]
      have ht3 : (h0 : ℝ) * (n : ℝ) * U ≤ (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by
        have hm := mul_le_mul_of_nonneg_right hh0_le (mul_nonneg hn_pos.le hU_pos.le)
        have hring1 : (h0 : ℝ) * ((n : ℝ) * U) = (h0 : ℝ) * (n : ℝ) * U := by ring
        have hring2 : (2 : ℝ) ^ 19 * Wstar ^ 2 * ((n : ℝ) * U) = (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by ring
        linarith only [hm, hring1, hring2]
      have hsum_coeff : (36 : ℝ) + 972000 + (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 21 := by norm_num
      have hW2nU_nn : (0 : ℝ) ≤ Wstar ^ 2 * (n : ℝ) * U :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hWstar_ge4]) 2) hn_pos.le) hU_pos.le
      dsimp only [A0]
      nlinarith only [ht1, ht2, ht3, hsum_coeff, hW2nU_nn]
    have h2R_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (5 + 3 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hMaster : (2 : ℝ) * ((2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1))) +
        4 * Wstar + 4 ≤ linearPadicBakerExpr p q B := by
      have h1 : 8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) ≤
          (2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U := by
        have h16 : (16 * (n : ℝ) * U + 1) ≤ 17 * (n : ℝ) * U := by nlinarith only [hn_ge2, hU_ge10]
        have hh0_term : (h0 : ℝ) * (16 * (n : ℝ) * U + 1) ≤ 17 * (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by
          have hm := mul_le_mul hh0_le h16 (by nlinarith only [hn_pos, hU_pos])
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 19) (pow_nonneg (by linarith only [hWstar_ge4]) 2))
          have hring : (2 : ℝ) ^ 19 * Wstar ^ 2 * (17 * (n : ℝ) * U) = 17 * (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by ring
          linarith only [hm, hring]
        have hc : 8 * (2 : ℝ) ^ 21 + 17 * (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 25 := by norm_num
        have hnn : (0 : ℝ) ≤ Wstar ^ 2 * (n : ℝ) * U :=
          mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hWstar_ge4]) 2) hn_pos.le) hU_pos.le
        nlinarith only [hA0_le, hh0_term, hc, hnn]
      have h2 : 2 * ((2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1))) ≤
          (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) := by
        have hm1 : (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) ≤
            (2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U) :=
          mul_le_mul h2R_le h1
            (add_nonneg (by linarith only [hA0_pos]) (mul_nonneg (Nat.cast_nonneg h0) (by nlinarith only [hn_pos, hU_pos])))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        have hm2 : 2 * ((2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U)) =
            (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * ((n : ℝ) * Wstar ^ (4 + n)) := by
          dsimp only [U]
          have hp2 : 2 * (2 : ℝ) ^ (5 + 3 * n) * (2 : ℝ) ^ 25 * (2 : ℝ) ^ (20 + 20 * n) =
              (2 : ℝ) ^ (51 + 23 * n) := by
            rw [← pow_succ', ← pow_add, ← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
          have hW2 : Wstar ^ 2 * Wstar ^ (3 + d) = Wstar ^ (4 + n) := by
            rw [← pow_add]; exact congrArg (Wstar ^ ·) (by omega)
          calc 2 * ((2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) *
                ((2 : ℝ) ^ (20 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d))))
              = (2 * (2 : ℝ) ^ (5 + 3 * n) * (2 : ℝ) ^ 25 * (2 : ℝ) ^ (20 + 20 * n)) *
                (p : ℝ) * Ω * ((n : ℝ) * (Wstar ^ 2 * Wstar ^ (3 + d))) := by ring
            _ = (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * ((n : ℝ) * Wstar ^ (4 + n)) := by rw [hp2, hW2]
        have hnW : (n : ℝ) * Wstar ^ (4 + n) ≤ Wstar ^ (5 + n) := by
          rw [show 5 + n = (4 + n) + 1 by omega, pow_succ']
          have hle : (n : ℝ) ≤ Wstar := by linarith only [h2n_le_Wstar, hn_pos]
          exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith only [hWstar_ge4] : (0 : ℝ) ≤ Wstar) (4 + n))
        have h3 := mul_le_mul_of_nonneg_left hnW
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (51 + 23 * n)) (Nat.cast_nonneg p)) hOm_pos.le)
        linarith only [hm1, hm2, h3]
      have h3 : 4 * Wstar + 4 ≤ (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) := by
        have hsplit : (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) =
            (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) * Wstar ^ (5 + n) := by
          have hp2 : (2 : ℝ) ^ (51 + 23 * n) = (2 : ℝ) ^ (51 + 22 * n) * (2 : ℝ) ^ n := by
            rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
          rw [hp2]; ring
        rw [hsplit]
        have h2big : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) :=
          le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hWpow : Wstar ≤ Wstar ^ (5 + n) := by
          simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hWstar_ge4]) (by omega : 1 ≤ 5 + n)
        have hprod1 : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) := by
          have a1 : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) := by nlinarith only [h2big, h2n_Om]
          nlinarith only [a1, hp_ge2]
        nlinarith only [hprod1, hWpow, hWstar_ge4]
      have h4 : 2 * ((2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n)) ≤
          linearPadicBakerExpr p q B := by
        dsimp only [linearPadicBakerExpr]
        have hpow_le : 2 * (2 : ℝ) ^ (51 + 23 * n) ≤ (2 : ℝ) ^ (54 + 24 * n) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * Wstar ^ (5 + n) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le)
            (pow_nonneg (by linarith only [hWstar_ge4] : (0 : ℝ) ≤ Wstar) _)
        have hmul := mul_le_mul_of_nonneg_right hpow_le hnn
        have hOm_eq : ∏ i : Fin (d + 1), Real.log (q i : ℝ) = Ω := rfl
        have hW_eq : linearPadicWStar p q B = Wstar := rfl
        rw [hOm_eq, hW_eq]; linarith only [hmul]
      linarith only [h2, h3, h4]
    intro r_bd hr_bd
    have h2rbd : 2 * (r_bd : ℝ) ≤ 4 * Wstar := by
      have hB1 : Real.log ((2 * B : ℝ) + 2) ≤ Wstar := by
        have : Real.log ((2 * B : ℝ) + 2) ≤ W1 := by
          dsimp only [W1, linearPadicW1]; linarith only [hlogOm_nn, hlogp_nn, hlogn_nn]
        linarith only [this, hWstar_ge_W1]
      linarith only [hr_bd, hB1]
    refine ⟨?_, ?_, ?_⟩
    · intro j _ k hk
      have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hδ_le : (δ_step j k : ℝ) ≤ 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U + 1 := by
        dsimp only [δ_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg (by linarith only [hA0_pos] : (0 : ℝ) ≤ 8 * A0) (Nat.cast_nonneg (2 ^ k * h0)))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn_pos.le) hU_pos.le)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : 16 * (n : ℝ) * U / (2 : ℝ) ^ j ≤ 16 * (n : ℝ) * U :=
          div_le_self (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn_pos.le) hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hhk_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by norm_num) k) (by omega))
      have hprod : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have h1 : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) ≤
            8 * A0 + ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hm := mul_le_mul_of_nonneg_left hδ_le hhk_pos.le
          have hrw : ((2 ^ k * h0 : ℕ) : ℝ) * (8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U + 1) =
              8 * A0 + ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) := by
            field_simp [hhk_pos.ne']; ring
          linarith only [hm, hrw]
        have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        have h2 : 8 * A0 ≤ (2 : ℝ) ^ R * (8 * A0) := by nlinarith only [h2R_ge1, hA0_pos]
        have h3 : ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) ≤
            (2 : ℝ) ^ R * ((h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * (16 * (n : ℝ) * U + 1) :=
            mul_nonneg (Nat.cast_nonneg h0) (by nlinarith only [hn_pos, hU_pos])
          have hm := mul_le_mul_of_nonneg_right h2k_le hnn
          linarith only [hm]
        linarith only [h1, h2, h3]
      have hcast : ((2 * ((2 ^ k * h0) * δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * (((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
    · intro j _
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hΔ2_le : (Δ2_step j : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U + 1 := by
        dsimp only [Δ2_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg hA0_pos.le (Nat.cast_nonneg h0))
          (div_nonneg (mul_nonneg hn_pos.le hU_pos.le) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : (n : ℝ) * U / (2 : ℝ) ^ j ≤ (n : ℝ) * U :=
          div_le_self (mul_nonneg hn_pos.le hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod : ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hΔ2_le (Nat.cast_nonneg (2 ^ R * h0))
        have hrw : ((2 ^ R * h0 : ℕ) : ℝ) * (A0 / (h0 : ℝ) + (n : ℝ) * U + 1) =
            (2 : ℝ) ^ R * (A0 + (h0 : ℝ) * ((n : ℝ) * U + 1)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hh0_pos.ne']; ring
        have hle2 : A0 + (h0 : ℝ) * ((n : ℝ) * U + 1) ≤ 8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * ((n : ℝ) * U) := mul_nonneg hh0_pos.le (mul_nonneg hn_pos.le hU_pos.le)
          nlinarith only [hA0_pos, hnn]
        have hle3 := mul_le_mul_of_nonneg_left hle2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R)
        linarith only [hm, hrw, hle3]
      have hcast : ((2 * ((2 ^ R * h0) * Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * (((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
    · intro j _
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hΔ3_le : (Δ3_step j : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U + 1 := by
        dsimp only [Δ3_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg (by linarith only [hA0_pos] : (0 : ℝ) ≤ 8 * A0) (Nat.cast_nonneg h0))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn_pos.le) hU_pos.le)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : 4 * (n : ℝ) * U / (2 : ℝ) ^ j ≤ 4 * (n : ℝ) * U :=
          div_le_self (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn_pos.le) hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod : (h0 : ℝ) * (Δ3_step j : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hΔ3_le hh0_pos.le
        have hrw : (h0 : ℝ) * (8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U + 1) =
            8 * A0 + (h0 : ℝ) * (4 * (n : ℝ) * U + 1) := by
          field_simp [hh0_pos.ne']; ring
        have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        have hle2 : 8 * A0 + (h0 : ℝ) * (4 * (n : ℝ) * U + 1) ≤
            8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * ((n : ℝ) * U) := mul_nonneg hh0_pos.le (mul_nonneg hn_pos.le hU_pos.le)
          linarith only [hnn]
        nlinarith only [hm, hrw, hle2, h2R_ge1, hA0_pos]
      have hcast : ((2 * (h0 * Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * ((h0 : ℝ) * (Δ3_step j : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
  exact ⟨⟨U, K, h0, T0, L, L_cap, A0, δ_step, Δ2_step, Δ3_step, M_sieg,
      hU_ge10, h4U_lt_2K, hh0_ge16, hh0_dvd4, hT0_ge_d, hL_le_cap, hL_cap_le,
      hL_div_2K, hMsieg_pos, hA0_pos, fun _ _ => Nat.succ_pos _, fun _ => Nat.succ_pos _,
      fun _ => Nat.succ_pos _⟩,
    fun _ => rfl, rfl, hSiegel, hBudget, hArch0, hPhase1, hPhase2, hPhase3, hV_bound⟩

/-! ## 3. 공통 보조: 단항식 기하 감쇄 상한 및 `PsiSigned` / `PsiIntSE` 합 상한 -/

/-- 박스 크기 `μ i ≤ L i / 2^j`이면 `(monomProd q μ : ℝ) ≤ exp ((d+1) * U / 2^j)`! -/
private lemma monomProd_le_exp_div_pow {d : ℕ} {q : Fin (d + 1) → ℕ}
    (hprime : ∀ i, (q i).Prime) {U : ℝ} (hU : 0 < U)
    {L : Fin (d + 1) → ℕ} (hL : ∀ i, L i = ⌊U / Real.log (q i : ℝ)⌋₊)
    {j : ℕ} {μ : Fin (d + 1) → ℕ} (hμ : ∀ i, μ i ≤ L i / 2 ^ j) :
    (monomProd q μ : ℝ) ≤ Real.exp (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) := by
  dsimp only [monomProd]
  rw [Nat.cast_prod]
  have hlog_pos : ∀ i, 0 < Real.log (q i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (hprime i).one_lt)
  calc ∏ i : Fin (d + 1), ((q i ^ μ i : ℕ) : ℝ)
      = ∏ i : Fin (d + 1), Real.exp ((μ i : ℝ) * Real.log (q i : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        conv_lhs => rw [Nat.cast_pow, ← Real.exp_log (Nat.cast_pos.mpr (hprime i).pos), ← Real.exp_nat_mul]
    _ = Real.exp (∑ i : Fin (d + 1), (μ i : ℝ) * Real.log (q i : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) := by
        refine Real.exp_le_exp.mpr ?_
        calc ∑ i : Fin (d + 1), (μ i : ℝ) * Real.log (q i : ℝ)
            ≤ ∑ _i : Fin (d + 1), (U / (2 : ℝ) ^ j) := Finset.sum_le_sum fun i _ => by
              have hdiv_le : (μ i : ℝ) ≤ (L i : ℝ) / (2 : ℝ) ^ j := by
                have h1 : μ i * 2 ^ j ≤ L i := by
                  calc μ i * 2 ^ j ≤ (L i / 2 ^ j) * 2 ^ j := Nat.mul_le_mul_right _ (hμ i)
                    _ ≤ L i := Nat.div_mul_le_self _ _
                have h2 : (μ i : ℝ) * (2 : ℝ) ^ j ≤ (L i : ℝ) := by exact_mod_cast h1
                exact (le_div_iff₀ (by positivity)).mpr h2
              have hL_le : (L i : ℝ) * Real.log (q i : ℝ) ≤ U := by
                rw [hL i]
                have hfl := Nat.floor_le (div_nonneg hU.le (hlog_pos i).le)
                exact (le_div_iff₀ (hlog_pos i)).mp hfl
              calc (μ i : ℝ) * Real.log (q i : ℝ)
                  ≤ ((L i : ℝ) / (2 : ℝ) ^ j) * Real.log (q i : ℝ) :=
                    mul_le_mul_of_nonneg_right hdiv_le (hlog_pos i).le
                _ = ((L i : ℝ) * Real.log (q i : ℝ)) / (2 : ℝ) ^ j := by ring
                _ ≤ U / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hL_le (by positivity)
          _ = ((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- 좌표 상한: `|b i| ≤ B`, `μ i ≤ L_cap`이면 `|etaCoord b μ r| ≤ 2 * B * L_cap`. -/
private lemma abs_etaCoord_le {d B L_cap : ℕ} {u v : Fin (d + 1) → ℕ}
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    {μ : Fin (d + 1) → ℕ} (hμ : ∀ i, μ i ≤ L_cap) (r : Fin d) :
    |etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| ≤ (2 * B * L_cap : ℤ) := by
  dsimp only [etaCoord]
  have hb : ∀ i, |(u i : ℤ) - (v i : ℤ)| ≤ (B : ℤ) := fun i => by
    have h1 := hu i; have h2 := hv i; rw [abs_le]; omega
  have hμ1 : |(μ r.castSucc : ℤ)| = (μ r.castSucc : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hμ2 : |(μ (Fin.last d) : ℤ)| = (μ (Fin.last d) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  calc |((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) * (μ r.castSucc : ℤ) -
        ((u r.castSucc : ℤ) - (v r.castSucc : ℤ)) * (μ (Fin.last d) : ℤ)|
      ≤ |((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) * (μ r.castSucc : ℤ)| +
        |((u r.castSucc : ℤ) - (v r.castSucc : ℤ)) * (μ (Fin.last d) : ℤ)| := abs_sub _ _
    _ = |(u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)| * (μ r.castSucc : ℤ) +
        |(u r.castSucc : ℤ) - (v r.castSucc : ℤ)| * (μ (Fin.last d) : ℤ) := by
        rw [abs_mul, abs_mul, hμ1, hμ2]
    _ ≤ (B : ℤ) * (L_cap : ℤ) + (B : ℤ) * (L_cap : ℤ) := by
        have hle1 : (μ r.castSucc : ℤ) ≤ (L_cap : ℤ) := Int.ofNat_le.mpr (hμ r.castSucc)
        have hle2 : (μ (Fin.last d) : ℤ) ≤ (L_cap : ℤ) := Int.ofNat_le.mpr (hμ (Fin.last d))
        have hm1 := mul_le_mul (hb (Fin.last d)) hle1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hm2 := mul_le_mul (hb r.castSucc) hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [hm1, hm2]
    _ = (2 * B * L_cap : ℤ) := by push_cast; ring

/-- 합 상한 (Phase 1 / 2 / 3 공통):
`∑ μ ∈ S_j, |P_j μ| * (∏ |eta_r(μ)|^{τ r}) * R_μ^α ≤ exp (A0 + α * (d+1) * U / 2^j)`! -/
private lemma slice_weighted_sum_le_exp {d B L_cap T0 M_sieg j : ℕ}
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime)
    {u v : Fin (d + 1) → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    {U A0 : ℝ} (hU : 0 < U)
    {L : Fin (d + 1) → ℕ} (hL : ∀ i, L i = ⌊U / Real.log (q i : ℝ)⌋₊)
    (hL_cap : ∀ i, L i ≤ L_cap) (h2BL_pos : 1 ≤ 2 * B * L_cap)
    {N_box : ℕ}
    (hArch0 : (N_box : ℝ) * (2 * (N_box : ℝ) * (M_sieg : ℝ)) *
      ((2 * B * L_cap : ℕ) : ℝ) ^ T0 ≤ Real.exp A0)
    {S_j : Finset (Fin (d + 1) → ℕ)} (hcard : S_j.card ≤ N_box)
    (hμ_bd : ∀ μ ∈ S_j, ∀ i, μ i ≤ L i / 2 ^ j)
    {P_j : (Fin (d + 1) → ℕ) → ℤ} (hP_bd : ∀ μ ∈ S_j, |P_j μ| ≤ (2 * N_box * M_sieg : ℤ))
    {τ : Fin d → ℕ} (hτ : ∑ r : Fin d, τ r ≤ T0)
    {α_exp : ℝ} (hα : 0 ≤ α_exp) :
    ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
      (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
      (monomProd q μ : ℝ) ^ α_exp ≤
    Real.exp (A0 + α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
  have h2BL_ge1 : (1 : ℝ) ≤ ((2 * B * L_cap : ℕ) : ℝ) := by exact_mod_cast h2BL_pos
  have hterm : ∀ μ ∈ S_j,
      (|P_j μ| : ℝ) *
        (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
        (monomProd q μ : ℝ) ^ α_exp ≤
      (2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
        Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
    intro μ hμ
    have hP_r : (|P_j μ| : ℝ) ≤ 2 * (N_box : ℝ) * (M_sieg : ℝ) := by
      have := hP_bd μ hμ; exact_mod_cast this
    have hμ_cap : ∀ i, μ i ≤ L_cap := fun i =>
      le_trans (hμ_bd μ hμ i) (le_trans (Nat.div_le_self _ _) (hL_cap i))
    have heta_prod : ∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r) ≤
        ((2 * B * L_cap : ℕ) : ℝ) ^ T0 := by
      calc ∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)
          ≤ ∏ r : Fin d, ((2 * B * L_cap : ℕ) : ℝ) ^ (τ r) :=
            Finset.prod_le_prod (fun r _ => pow_nonneg (by exact_mod_cast abs_nonneg _) _)
              fun r _ => pow_le_pow_left₀ (by exact_mod_cast abs_nonneg _)
                (by exact_mod_cast abs_etaCoord_le hu hv hμ_cap r) _
        _ = ((2 * B * L_cap : ℕ) : ℝ) ^ (∑ r : Fin d, τ r) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ((2 * B * L_cap : ℕ) : ℝ) ^ T0 := pow_le_pow_right₀ h2BL_ge1 hτ
    have hR_pow : (monomProd q μ : ℝ) ^ α_exp ≤
        Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
      have hR_le := monomProd_le_exp_div_pow hprime hU hL (hμ_bd μ hμ)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le hα
      rwa [← Real.exp_mul, mul_comm (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) α_exp] at h1
    have hm1 := mul_le_mul hP_r heta_prod
      (Finset.prod_nonneg fun _ _ => pow_nonneg (by exact_mod_cast abs_nonneg _) _)
      (by positivity)
    exact mul_le_mul hm1 hR_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  calc ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
          (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
          (monomProd q μ : ℝ) ^ α_exp
      ≤ ∑ _μ ∈ S_j, ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) :=
        Finset.sum_le_sum hterm
    _ = (S_j.card : ℝ) * ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N_box : ℝ) * ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((N_box : ℝ) * (2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0) *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by ring
    _ ≤ Real.exp A0 * Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right hArch0 (Real.exp_pos _).le
    _ = Real.exp (A0 + α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := (Real.exp_add _ _).symm

/-- `|PsiSigned m τ|` ≤ 가중 합 (`m : ℕ` 실수 지수). -/
private lemma abs_psiSigned_le_weighted_sum {d : ℕ} {q : Fin (d + 1) → ℕ}
    {b : Fin (d + 1) → ℤ} {S_j : Finset (Fin (d + 1) → ℕ)}
    {P_j sgn_j : (Fin (d + 1) → ℕ) → ℤ}
    (hsgn : ∀ μ ∈ S_j, sgn_j μ = 1 ∨ sgn_j μ = -1)
    (m : ℕ) (τ : Fin d → ℕ) :
    (|PsiSigned q b S_j P_j sgn_j m τ| : ℝ) ≤
      ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
        (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
        (monomProd q μ : ℝ) ^ (m : ℝ) := by
  dsimp only [PsiSigned]
  rw [Int.cast_sum]
  calc |∑ μ ∈ S_j, ((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (sgn_j μ * (monomProd q μ : ℤ)) ^ m : ℤ) : ℝ)|
      ≤ ∑ μ ∈ S_j, |((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (sgn_j μ * (monomProd q μ : ℤ)) ^ m : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
          (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
          (monomProd q μ : ℝ) ^ (m : ℝ) := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hs1 : |(sgn_j μ : ℝ)| = 1 := by
          rcases hsgn μ hμ with h | h <;> rw [h] <;> norm_num
        have hmn : |(monomProd q μ : ℝ)| = (monomProd q μ : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        push_cast
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, abs_mul, hs1, one_mul, hmn,
            ← Int.cast_abs, Real.rpow_natCast]
        congr 2
        refine Finset.prod_congr rfl fun r _ => by rw [abs_pow, ← Int.cast_abs]

/-- `|PsiIntSE m τ|` ≤ 가중 합 (`m : ℕ` 실수 지수). -/
private lemma abs_psiIntSE_le_weighted_sum {d : ℕ} {q : Fin (d + 1) → ℕ}
    {b : Fin (d + 1) → ℤ} {S_j : Finset (Fin (d + 1) → ℕ)}
    {P_j : (Fin (d + 1) → ℕ) → ℤ} (m : ℕ) (τ : Fin d → ℕ) :
    (|PsiIntSE q b S_j P_j m τ| : ℝ) ≤
      ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
        (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
        (monomProd q μ : ℝ) ^ (m : ℝ) := by
  dsimp only [PsiIntSE]
  rw [Int.cast_sum]
  calc |∑ μ ∈ S_j, ((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (monomProd q μ : ℤ) ^ m : ℤ) : ℝ)|
      ≤ ∑ μ ∈ S_j, |((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (monomProd q μ : ℤ) ^ m : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
          (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
          (monomProd q μ : ℝ) ^ (m : ℝ) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hmn : |(monomProd q μ : ℝ)| = (monomProd q μ : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        push_cast
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, hmn, ← Int.cast_abs, Real.rpow_natCast]
        congr 2
        refine Finset.prod_congr rfl fun r _ => by rw [abs_pow, ← Int.cast_abs]

/-! ## 4. 핵심 반감 루프: Case A (`p ≥ 5`, `ℓ = 2`) 및 Case B (`p ∈ {2, 3}`, `ℓ = 5`) -/

/-- **핵심 정리 32B2.4A (`linear_padic_baker_core_p5`, `p ≥ 5`, 고정 `ℓ = 2` 선형 코셋 루프)**: -/
private theorem linear_padic_baker_core_p5 {d p B : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q)
    (hprime : ∀ i, (q i).Prime) (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hlast_ne : u (Fin.last d) ≠ v (Fin.last d)) :
    (padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) : ℝ) ≤ linearPadicBakerExpr p q B := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set V : ℕ := padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
    ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i))
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hbd_ne : b (Fin.last d) ≠ 0 := by dsimp only [b]; omega
  have hdiff_ne : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) ≠ 0 := by
    intro h0
    have hnat : (∏ i : Fin (d + 1), q i ^ u i) = ∏ i : Fin (d + 1), q i ^ v i := by
      have : ((∏ i : Fin (d + 1), q i ^ u i : ℕ) : ℤ) = ((∏ i : Fin (d + 1), q i ^ v i : ℕ) : ℤ) := by
        push_cast; linarith only [h0]
      exact_mod_cast this
    have hfac := congrArg (fun x => Nat.factorization x (q (Fin.last d))) hnat
    have hfp : ∀ w : Fin (d + 1) → ℕ,
        (∏ i : Fin (d + 1), q i ^ w i).factorization (q (Fin.last d)) = w (Fin.last d) := fun w => by
      have hsum_app : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℕ →₀ ℕ) (a : ℕ),
          (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := fun s f a => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finsupp.add_apply, ih]
      rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hprime i).ne_zero), hsum_app]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime (Fin.last d)).factorization_self, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime i).factorization,
            Finsupp.single_eq_of_ne (fun h => hi (hinj h.symm)), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfp u, hfp v] at hfac
    exact hlast_ne hfac
  have hdvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)
  -- 반증 가정: V > linearPadicBakerExpr p q B
  by_contra hgt; push Not at hgt
  set R : ℕ := d + 6
  set D_rad : ℕ := 2 ^ (d + 2)
  have h16D : 16 * D_rad ≤ 2 ^ R := by
    dsimp only [D_rad, R]
    have h16 : (16 : ℕ) = 2 ^ 4 := rfl
    have heq : 16 * 2 ^ (d + 2) = 2 ^ (d + 6) := by
      rw [h16, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    omega
  obtain ⟨P, hL_eq, hMsieg_eq, hSiegel, hBudget, hArch0, hPhase1, hPhase2, hPhase3, hV_bd⟩ :=
    linear_baker_param_bounds hd hp hB hprime (C_coset := p) (D_rad := D_rad) (R := R)
      hp.one_le (by omega) (Nat.one_le_pow _ _ (by norm_num)) (by omega) h16D
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  have hrbd_le : (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) :=
    padicValInt_le_two_log hp hbd_ne (by dsimp only [b]; have := hu (Fin.last d); have := hv (Fin.last d); rw [abs_le]; omega)
  obtain ⟨hV1, hV2, hV3⟩ := hV_bd r_bd hrbd_le
  -- 1) 초기 박스 + 선형 mod p 코셋 비둘기집
  set B0 : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i => Finset.range (P.L i + 1)
  have hB0_card : B0.card = ∏ i : Fin (d + 1), (P.L i + 1) := by
    dsimp only [B0]; rw [Fintype.card_piFinset]; simp
  have hp_pos : 0 < p := hp.pos
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcard_mul : (Fintype.card (ZMod p)) * (2 * (P.h0 * (simplexFinset d P.T0).card)) < B0.card := by
    rw [ZMod.card p, hB0_card]
    have : p * (2 * (P.h0 * (simplexFinset d P.T0).card)) =
        2 * p * (P.h0 * (simplexFinset d P.T0).card) := by ring
    omega
  obtain ⟨r0, -, hS0_card⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := B0) (t := (Finset.univ : Finset (ZMod p)))
    (f := fun lam => (monomProd q lam : ZMod p))
    (n := 2 * (P.h0 * (simplexFinset d P.T0).card))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ]; exact le_of_lt hcard_mul)
  set S0 : Finset (Fin (d + 1) → ℕ) := B0.filter fun lam => (monomProd q lam : ZMod p) = r0
  have hS0_sub : S0 ⊆ B0 := Finset.filter_subset _ _
  have hS0_le_box : S0.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) := by
    rw [← hB0_card]; exact Finset.card_le_card hS0_sub
  -- 2) Siegel 보조정리로 초기 다항식 P0 구성
  set E_set : Finset (ℕ × (Fin d → ℕ)) := Finset.range P.h0 ×ˢ simplexFinset d P.T0
  have hE_card : E_set.card = P.h0 * (simplexFinset d P.T0).card := by
    dsimp only [E_set]; rw [Finset.card_product, Finset.card_range]
  have hE_pos : 1 ≤ E_set.card := by
    rw [hE_card]
    refine Nat.mul_pos (by have := P.hh0_ge16; omega) ?_
    rw [Finset.card_pos]
    exact ⟨0, mem_simplexFinset.mpr (by simp)⟩
  have h2E_le_N : 2 * E_set.card ≤ S0.card := by rw [hE_card]; exact hS0_card
  let eE : Fin E_set.card ≃ E_set := E_set.equivFin.symm
  let eS : Fin S0.card ≃ S0 := S0.equivFin.symm
  let A_mat : Fin E_set.card → Fin S0.card → ℤ := fun row col =>
    let m := (eE row).val.1
    let τ := (eE row).val.2
    let lam := (eS col).val
    (∏ r : Fin d, etaCoord b lam r ^ τ r) * (monomProd q lam : ℤ) ^ m
  have hA_bound : ∀ row col, |A_mat row col| ≤ (P.M_sieg : ℤ) := by
    intro row col
    dsimp only [A_mat]
    set m := (eE row).val.1
    set τ := (eE row).val.2
    set lam := (eS col).val
    have hE_mem := (eE row).property
    have hm_lt : m < P.h0 := Finset.mem_range.mp (Finset.mem_product.mp hE_mem).1
    have hτ_le : ∑ r : Fin d, τ r ≤ P.T0 := mem_simplexFinset.mp (Finset.mem_product.mp hE_mem).2
    have hlam_B0 : lam ∈ B0 := hS0_sub (eS col).property
    have hlam_L : ∀ i, lam i ≤ P.L i := fun i => by
      have := (Fintype.mem_piFinset.mp hlam_B0) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hlam_cap : ∀ i, lam i ≤ P.L_cap := fun i => le_trans (hlam_L i) (P.hL_le_cap i)
    have h2BL_ge1 : (1 : ℤ) ≤ (2 * B * P.L_cap : ℤ) := by
      have h1 : 1 ≤ P.L_cap := by
        have := P.hU_ge10; have := P.hL_cap_le
        by_contra h0; push Not at h0
        have hLc0 : P.L_cap = 0 := by omega
        have hL0 : ∀ i, P.L i = 0 := fun i => Nat.eq_zero_of_le_zero (hLc0 ▸ P.hL_le_cap i)
        have hbox1 : ∏ i : Fin (d + 1), (P.L i + 1) = 1 := by simp [hL0]
        omega
      have : 1 ≤ 2 * B * P.L_cap := by nlinarith only [hB, h1]
      exact_mod_cast this
    have heta_bd : |∏ r : Fin d, etaCoord b lam r ^ τ r| ≤ ((2 * B * P.L_cap : ℤ)) ^ P.T0 := by
      rw [Finset.abs_prod]
      calc ∏ r : Fin d, |etaCoord b lam r ^ τ r|
          = ∏ r : Fin d, |etaCoord b lam r| ^ τ r := Finset.prod_congr rfl fun r _ => abs_pow _ _
        _ ≤ ∏ r : Fin d, (2 * B * P.L_cap : ℤ) ^ τ r :=
            Finset.prod_le_prod (fun r _ => pow_nonneg (abs_nonneg _) _) fun r _ =>
              pow_le_pow_left₀ (abs_nonneg _) (abs_etaCoord_le hu hv hlam_cap r) _
        _ = (2 * B * P.L_cap : ℤ) ^ (∑ r : Fin d, τ r) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 * B * P.L_cap : ℤ) ^ P.T0 := pow_le_pow_right₀ h2BL_ge1 hτ_le
    have hR_le : (monomProd q lam : ℤ) ^ m ≤ ((∏ i : Fin (d + 1), q i ^ P.L i : ℕ) : ℤ) ^ P.h0 := by
      have h1 : monomProd q lam ≤ ∏ i : Fin (d + 1), q i ^ P.L i :=
        Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_right (hprime i).pos (hlam_L i)
      have h2 : (monomProd q lam) ^ m ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0 := by
        calc (monomProd q lam) ^ m ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ m := Nat.pow_le_pow_left h1 m
          _ ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0 :=
              Nat.pow_le_pow_right (Finset.prod_pos fun i _ => pow_pos (hprime i).pos _) (by omega)
      exact_mod_cast h2
    have hm_nn : |(monomProd q lam : ℤ)| = (monomProd q lam : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, hm_nn, hMsieg_eq]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul heta_bd hR_le (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  obtain ⟨p_vec, ⟨j0_nz, hp_nz⟩, hp_bd, hp_zero⟩ :=
    siegel_lemma_int A_mat hE_pos h2E_le_N P.hMsieg_pos hA_bound
  set P0 : (Fin (d + 1) → ℕ) → ℤ := fun lam =>
    if h : lam ∈ S0 then p_vec (eS.symm ⟨lam, h⟩) else 0
  have hP0_nz : ∃ lam ∈ S0, P0 lam ≠ 0 :=
    ⟨(eS j0_nz).val, (eS j0_nz).property, by
      dsimp only [P0]; rw [dif_pos (eS j0_nz).property]; simpa using hp_nz⟩
  have hP0_bd : ∀ lam ∈ S0, |P0 lam| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
    intro lam hlam
    dsimp only [P0]; rw [dif_pos hlam]
    have h1 := hp_bd (eS.symm ⟨lam, hlam⟩)
    have h2 : (S0.card : ℤ) ≤ ((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hS0_le_box
    have hM_nn : (0 : ℤ) ≤ (P.M_sieg : ℤ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hM_nn]
  have hP0_zero : ∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ P.T0 →
      PsiSigned q b S0 P0 (fun _ => 1) m τ = 0 := by
    intro m hm τ hτ
    have hmem : (m, τ) ∈ E_set := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, mem_simplexFinset.mpr hτ⟩
    have hz := hp_zero (eE.symm ⟨(m, τ), hmem⟩)
    dsimp only [PsiSigned]
    have hsum_eq : ∑ lam ∈ S0, P0 lam * (∏ r : Fin d, etaCoord b lam r ^ τ r) *
          ((1 : ℤ) * (monomProd q lam : ℤ)) ^ m =
        ∑ col : Fin S0.card, A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col := by
      rw [← Finset.sum_attach S0]
      exact Fintype.sum_equiv eS.symm
        (fun x : S0 => P0 x.val * (∏ r : Fin d, etaCoord b x.val r ^ τ r) *
          ((1 : ℤ) * (monomProd q x.val : ℤ)) ^ m)
        (fun col : Fin S0.card => A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col)
        fun x => by
          dsimp only [P0, A_mat]
          rw [dif_pos x.property, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          ring
    rw [hsum_eq]; exact hz
  -- 3) 도함수 잔여 예산 함수 정의
  set drop_j : ℕ → ℕ := fun j => (∑ k ∈ Finset.range R, P.δ_step j k) + P.Δ2_step j + P.Δ3_step j
  set T_rem : ℕ → ℕ := fun j => P.T0 - ∑ j' ∈ Finset.range j, drop_j j'
  have h2BL_pos : 1 ≤ 2 * B * P.L_cap := by
    have h1 : 1 ≤ P.L_cap := by
      by_contra h0; push Not at h0
      have hLc0 : P.L_cap = 0 := by omega
      have hL0 : ∀ i, P.L i = 0 := fun i => Nat.eq_zero_of_le_zero (hLc0 ▸ P.hL_le_cap i)
      have hbox1 : ∏ i : Fin (d + 1), (P.L i + 1) = 1 := by simp [hL0]
      omega
    nlinarith only [hB, h1]
  -- 4) 귀납법: j ≤ K 에 대해 반감 슬라이스 (S_j, P_j, sgn_j) 존재
  have hInd : ∀ j ≤ P.K,
      ∃ (S_j : Finset (Fin (d + 1) → ℕ)) (P_j sgn_j : (Fin (d + 1) → ℕ) → ℤ),
        S_j.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) ∧
        (∀ μ ∈ S_j, ∀ i, μ i ≤ P.L i / 2 ^ j) ∧
        (∃ μ ∈ S_j, P_j μ ≠ 0) ∧
        (∀ μ ∈ S_j, |P_j μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ)) ∧
        (∀ μ ∈ S_j, sgn_j μ = 1 ∨ sgn_j μ = -1) ∧
        (∀ μ₁ ∈ S_j, ∀ μ₂ ∈ S_j,
          (p : ℤ) ∣ (sgn_j μ₁ * (monomProd q μ₁ : ℤ) - sgn_j μ₂ * (monomProd q μ₂ : ℤ))) ∧
        (∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_rem j →
          PsiSigned q b S_j P_j sgn_j m τ = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨S0, P0, fun _ => 1, hS0_le_box, fun μ hμ i => by
          have := (Fintype.mem_piFinset.mp (hS0_sub hμ)) i
          simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp this),
        hP0_nz, hP0_bd, fun _ _ => Or.inl rfl, fun μ₁ h1 μ₂ h2 => ?_, fun m hm τ hτ => ?_⟩
      · have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        have hsub0 : (((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast; rw [he1, he2, sub_self]
        simpa only [one_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
      · exact hP0_zero m hm τ (by simpa [T_rem] using hτ)
    | succ j ih =>
      intro hjK
      have hj_lt : j < P.K := by omega
      obtain ⟨S_j, P_j, sgn_j, hcard_j, hμ_j, ⟨μ0, hμ0_mem, hμ0_ne⟩, hP_j, hsgn_j, hcoset_j, hzero_j⟩ :=
        ih (by omega)
      have hdrop_le : drop_j j ≤ T_rem j := by
        have hsum_j1 : ∑ j' ∈ Finset.range (j + 1), drop_j j' ≤ P.T0 :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : j + 1 ≤ P.K))) hBudget
        rw [Finset.sum_range_succ] at hsum_j1
        dsimp only [T_rem]; omega
      -- Phase 1 내측 귀납법: k ≤ R 동안 h0 → 2^k * h0 배가
      set T_in : ℕ → ℕ := fun k => T_rem j - ∑ k' ∈ Finset.range k, P.δ_step j k'
      have hPhase1_loop : ∀ k ≤ R,
          ∀ m < 2 ^ k * P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_in k →
            PsiSigned q b S_j P_j sgn_j m τ = 0 := by
        intro k
        induction k with
        | zero =>
          intro _ m hm τ hτ
          exact hzero_j m (by simpa using hm) τ (by simpa [T_in] using hτ)
        | succ k ihk =>
          intro hkR
          have hk_lt : k < R := by omega
          have hδ_le_Tin : P.δ_step j k ≤ T_in k := by
            have hsum_k1 : ∑ k' ∈ Finset.range (k + 1), P.δ_step j k' ≤ drop_j j := by
              have h1 := Finset.sum_le_sum_of_subset (f := P.δ_step j) (Finset.range_mono (by omega : k + 1 ≤ R))
              dsimp only [drop_j]; omega
            rw [Finset.sum_range_succ] at hsum_k1
            dsimp only [T_in]; omega
          have hTin_succ : T_in (k + 1) = T_in k - P.δ_step j k := by
            dsimp only [T_in]; rw [Finset.sum_range_succ]; omega
          have hV_step : (2 ^ k * P.h0) * P.δ_step j k + 2 * r_bd + 4 ≤ V := by
            have h1 := lt_of_le_of_lt (hV1 j hj_lt k hk_lt) hgt
            have h2 : 2 * ((2 ^ k * P.h0) * P.δ_step j k) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
            omega
          have hstep := signed_phase1_double_step hp5
            (h := 2 ^ k * P.h0) (Δ := P.δ_step j k) (T := T_in k) (V := V)
            (by have := P.hh0_ge16; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
            (P.hδ_ge1 j k) hδ_le_Tin hndvd hbd_ne hdvd hV_step μ0 hsgn_j (hsgn_j μ0 hμ0_mem)
            (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
            (ihk (by omega))
            (fun m hm τ hτ => by
              have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
                have : T_in k - P.δ_step j k ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
                omega
              have hm_le : (m : ℝ) ≤ ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) := by exact_mod_cast hm.le
              have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
                hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j hP_j hτ_T0 (Nat.cast_nonneg m)
              have hexp_mono : Real.exp (P.A0 + (m : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
                  Real.exp (P.A0 + ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
                Real.exp_le_exp.mpr (by
                  have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                    have := P.hU_ge10; positivity
                  nlinarith only [hm_le, hnn])
              exact lt_of_le_of_lt (le_trans (abs_psiSigned_le_weighted_sum hsgn_j m τ) (le_trans hw hexp_mono))
                (hPhase1 j hj_lt k hk_lt))
          intro m hm τ hτ
          rw [hTin_succ] at hτ
          have hm' : m < 2 * (2 ^ k * P.h0) := by rw [pow_succ'] at hm; linarith only [hm]
          exact hstep m hm' τ hτ
      -- Phase 2: ℓ = 2 부호 분할 (h_R = 2^R * h0 → h0)
      have hΔ2_le_TinR : P.Δ2_step j ≤ T_in R := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hV_p2 : (2 ^ R * P.h0) * P.Δ2_step j + 2 * r_bd + 4 ≤ V := by
        have h1 := lt_of_le_of_lt (hV2 j hj_lt) hgt
        have h2 : 2 * ((2 ^ R * P.h0) * P.Δ2_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hp2 := signed_phase2_halving_step hp5
        (h_R := 2 ^ R * P.h0) (h0 := P.h0) (Δ := P.Δ2_step j) (T := T_in R) (V := V)
        (by have : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
        (P.hΔ2_ge1 j) hΔ2_le_TinR hinj hprime hndvd hbd_ne hdvd hV_p2 μ0 hsgn_j (hsgn_j μ0 hμ0_mem)
        (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
        (hPhase1_loop R le_rfl)
        (fun m hm τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            have : T_in R - P.Δ2_step j ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
            omega
          have hm_le : (m : ℝ) + (1 : ℝ) / 2 ≤ (P.h0 : ℝ) + 1 := by
            have : (m : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm.le
            linarith only [this]
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j hP_j hτ_T0 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
          have hexp_mono : Real.exp (P.A0 + ((m : ℝ) + 1 / 2) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
              Real.exp (P.A0 + ((P.h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                have := P.hU_ge10; positivity
              nlinarith only [hm_le, hnn])
          have hpow := pow_le_pow_left₀
            (Finset.sum_nonneg fun lam _ => by
              have h1 : (0 : ℝ) ≤ |(P_j lam : ℝ)| := abs_nonneg _
              have h2 : (0 : ℝ) ≤ ∏ r : Fin d, |(etaCoord b lam r : ℝ)| ^ τ r :=
                Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
              have h3 : (0 : ℝ) ≤ (monomProd q lam : ℝ) ^ ((m : ℝ) + 1 / 2) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              exact mul_nonneg (mul_nonneg h1 h2) h3)
            (le_trans hw hexp_mono) (2 ^ (d + 2))
          exact lt_of_le_of_lt hpow (hPhase2 j hj_lt))
      dsimp only at hp2
      obtain ⟨sgn_slice, hsgn_sl_valid, hcoset_sl, hzero_sl⟩ := hp2
      -- 비영 원소 μ0 가 속한 슬라이스 α* 선택
      set αstar : SignedIdx (d + 1) :=
        (⟨if sgn_j μ0 = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
         fun i => ⟨μ0 i % 2, Nat.mod_lt _ (by norm_num)⟩)
      set S_next : Finset (Fin (d + 1) → ℕ) :=
        (S_j.filter (fun lam => (if sgn_j lam = 1 then 0 else 1) = αstar.1.val ∧
          ∀ i, lam i % 2 = (αstar.2 i).val)).image (fun lam i => lam i / 2)
      set P_next : (Fin (d + 1) → ℕ) → ℤ := fun μ => P_j (fun i => 2 * μ i + (αstar.2 i).val)
      set sgn_next : (Fin (d + 1) → ℕ) → ℤ := sgn_slice αstar
      have hcard_next : S_next.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) :=
        le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hcard_j)
      have hμ_next : ∀ μ ∈ S_next, ∀ i, μ i ≤ P.L i / 2 ^ (j + 1) := by
        intro μ hμ i
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        have hlam_S := (Finset.mem_filter.mp hlam_f).1
        have h1 : lam i / 2 ≤ (P.L i / 2 ^ j) / 2 := Nat.div_le_div_right (hμ_j lam hlam_S i)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ] at h1
      have hμ0_next_mem : (fun i => μ0 i / 2) ∈ S_next := by
        refine Finset.mem_image.mpr ⟨μ0, Finset.mem_filter.mpr ⟨hμ0_mem, rfl, fun _ => rfl⟩, rfl⟩
      have hμ0_next_ne : P_next (fun i => μ0 i / 2) ≠ 0 := by
        dsimp only [P_next]
        have hrec : (fun i => 2 * (μ0 i / 2) + (αstar.2 i).val) = μ0 := by
          funext i; exact Nat.div_add_mod (μ0 i) 2
        rw [hrec]; exact hμ0_ne
      have hP_next : ∀ μ ∈ S_next, |P_next μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
        intro μ hμ
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        obtain ⟨hlam_S, -, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
        dsimp only [P_next]
        have hrec : (fun i => 2 * (lam i / 2) + (αstar.2 i).val) = lam := by
          funext i; rw [← hlam_mod i]; exact Nat.div_add_mod (lam i) 2
        rw [hrec]; exact hP_j lam hlam_S
      -- Phase 3: 2m + 1 → m 리셋
      have hΔ3_le : P.Δ3_step j ≤ T_in R - P.Δ2_step j := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hTrem_succ : T_in R - P.Δ2_step j - P.Δ3_step j = T_rem (j + 1) := by
        dsimp only [T_in, T_rem]; conv_rhs => rw [Finset.sum_range_succ]
        dsimp only [drop_j]; omega
      have hV_p3 : P.h0 * P.Δ3_step j + 2 * r_bd + 4 ≤ V := by
        have h1 := lt_of_le_of_lt (hV3 j hj_lt) hgt
        have h2 : 2 * (P.h0 * P.Δ3_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hzero_next := signed_phase3_reset_step hp5
        (h := P.h0) (Δ := P.Δ3_step j) (T := T_in R - P.Δ2_step j) (V := V)
        (by have := P.hh0_ge16; omega) (P.hΔ3_ge1 j) hΔ3_le hndvd hbd_ne hdvd hV_p3
        (fun i => μ0 i / 2) (fun μ _ => hsgn_sl_valid αstar μ) (hsgn_sl_valid αstar _)
        (fun μ hμ => hcoset_sl αstar μ _ hμ hμ0_next_mem)
        (hzero_sl αstar)
        (fun m' hm' τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            rw [hTrem_succ] at hτ; dsimp only [T_rem] at hτ; omega
          have hm'_le : (m' : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm'.le
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_next hμ_next hP_next hτ_T0 (Nat.cast_nonneg m')
          have hexp_mono : Real.exp (P.A0 + (m' : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) ≤
              Real.exp (P.A0 + (P.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1) := by
                have := P.hU_ge10; positivity
              nlinarith only [hm'_le, hnn])
          exact lt_of_le_of_lt
            (le_trans (abs_psiSigned_le_weighted_sum (fun μ _ => hsgn_sl_valid αstar μ) m' τ)
              (le_trans hw hexp_mono))
            (hPhase3 j hj_lt))
      rw [hTrem_succ] at hzero_next
      exact ⟨S_next, P_next, sgn_next, hcard_next, hμ_next, ⟨_, hμ0_next_mem, hμ0_next_ne⟩,
        hP_next, fun μ _ => hsgn_sl_valid αstar μ, fun μ₁ h1 μ₂ h2 => hcoset_sl αstar μ₁ μ₂ h1 h2, hzero_next⟩
  -- 5) j = K 에서 모순!
  obtain ⟨S_K, P_K, sgn_K, -, hμ_K, ⟨μ_end, hμ_end_mem, hμ_end_ne⟩, -, -, -, hzero_K⟩ := hInd P.K le_rfl
  have hall0 : ∀ μ ∈ S_K, μ = 0 := fun μ hμ => by
    funext i
    have h1 := hμ_K μ hμ i
    rw [P.hL_div_2K i] at h1
    exact Nat.eq_zero_of_le_zero h1
  have hSK_eq : S_K = {0} := by
    ext μ; simp only [Finset.mem_singleton]
    exact ⟨hall0 μ, fun h => h ▸ (hall0 μ_end hμ_end_mem ▸ hμ_end_mem)⟩
  have hz0 := hzero_K 0 (by have := P.hh0_ge16; omega) 0 (by simp)
  rw [hSK_eq] at hz0
  dsimp only [PsiSigned] at hz0
  simp only [Finset.sum_singleton, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hz0
  exact hμ_end_ne (hall0 μ_end hμ_end_mem ▸ hz0)

/-- **핵심 정리 32B2.4B (`linear_padic_baker_core_p23`, `p ∈ {2, 3}`, 고정 `ℓ = 5` 루프)**: -/
private theorem linear_padic_baker_core_p23 {d p B : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hp23 : p = 2 ∨ p = 3) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q)
    (hprime : ∀ i, (q i).Prime) (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hlast_ne : u (Fin.last d) ≠ v (Fin.last d)) :
    (padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) : ℝ) ≤ linearPadicBakerExpr p q B := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set V : ℕ := padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
    ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i))
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hbd_ne : b (Fin.last d) ≠ 0 := by dsimp only [b]; omega
  have hdiff_ne : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) ≠ 0 := by
    intro h0
    have hnat : (∏ i : Fin (d + 1), q i ^ u i) = ∏ i : Fin (d + 1), q i ^ v i := by
      have : ((∏ i : Fin (d + 1), q i ^ u i : ℕ) : ℤ) = ((∏ i : Fin (d + 1), q i ^ v i : ℕ) : ℤ) := by
        push_cast; linarith only [h0]
      exact_mod_cast this
    have hfac := congrArg (fun x => Nat.factorization x (q (Fin.last d))) hnat
    have hfp : ∀ w : Fin (d + 1) → ℕ,
        (∏ i : Fin (d + 1), q i ^ w i).factorization (q (Fin.last d)) = w (Fin.last d) := fun w => by
      have hsum_app : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℕ →₀ ℕ) (a : ℕ),
          (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := fun s f a => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finsupp.add_apply, ih]
      rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hprime i).ne_zero), hsum_app]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime (Fin.last d)).factorization_self, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime i).factorization,
            Finsupp.single_eq_of_ne (fun h => hi (hinj h.symm)), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfp u, hfp v] at hfac
    exact hlast_ne hfac
  have hdvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)
  by_contra hgt; push Not at hgt
  have h5_prime : Nat.Prime 5 := by decide
  have h5_ndvd_p : ¬ 5 ∣ p := by rcases hp23 with rfl | rfl <;> decide
  have h5_ndvd_pm1 : ¬ 5 ∣ (p - 1) := by rcases hp23 with rfl | rfl <;> decide
  set R : ℕ := 3 * d + 7
  set D_rad : ℕ := 5 ^ (d + 1)
  have h16D : 16 * D_rad ≤ 2 ^ R := by
    dsimp only [D_rad, R]
    have h5_le_8 : 5 ^ (d + 1) ≤ (2 ^ 3) ^ (d + 1) := Nat.pow_le_pow_left (by norm_num) (d + 1)
    rw [← pow_mul] at h5_le_8
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    have hmul := Nat.mul_le_mul_left 16 h5_le_8
    rw [h16, ← pow_add] at hmul
    exact le_trans hmul (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp3_le : p ^ 3 ≤ 27 * p := by rcases hp23 with rfl | rfl <;> norm_num
  obtain ⟨P, hL_eq, hMsieg_eq, hSiegel, hBudget, hArch0, hPhase1, hPhase2, hPhase3, hV_bd⟩ :=
    linear_baker_param_bounds hd hp hB hprime (C_coset := p ^ 3) (D_rad := D_rad) (R := R)
      (pow_pos hp.pos 3) hp3_le (Nat.one_le_pow _ _ (by norm_num)) le_rfl h16D
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  have hrbd_le : (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) :=
    padicValInt_le_two_log hp hbd_ne (by dsimp only [b]; have := hu (Fin.last d); have := hv (Fin.last d); rw [abs_le]; omega)
  obtain ⟨hV1, hV2, hV3⟩ := hV_bd r_bd hrbd_le
  -- 1) 초기 박스 + mod p^3 코셋 비둘기집
  set B0 : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i => Finset.range (P.L i + 1)
  have hB0_card : B0.card = ∏ i : Fin (d + 1), (P.L i + 1) := by
    dsimp only [B0]; rw [Fintype.card_piFinset]; simp
  letI : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hcard_mul : (Fintype.card (ZMod (p ^ 3))) * (2 * (P.h0 * (simplexFinset d P.T0).card)) < B0.card := by
    rw [ZMod.card (p ^ 3), hB0_card]
    have : p ^ 3 * (2 * (P.h0 * (simplexFinset d P.T0).card)) =
        2 * p ^ 3 * (P.h0 * (simplexFinset d P.T0).card) := by ring
    omega
  obtain ⟨r0, -, hS0_card⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := B0) (t := (Finset.univ : Finset (ZMod (p ^ 3))))
    (f := fun lam => (monomProd q lam : ZMod (p ^ 3)))
    (n := 2 * (P.h0 * (simplexFinset d P.T0).card))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ]; exact le_of_lt hcard_mul)
  set S0 : Finset (Fin (d + 1) → ℕ) := B0.filter fun lam => (monomProd q lam : ZMod (p ^ 3)) = r0
  have hS0_sub : S0 ⊆ B0 := Finset.filter_subset _ _
  have hS0_le_box : S0.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) := by
    rw [← hB0_card]; exact Finset.card_le_card hS0_sub
  -- 2) Siegel 보조정리
  set E_set : Finset (ℕ × (Fin d → ℕ)) := Finset.range P.h0 ×ˢ simplexFinset d P.T0
  have hE_card : E_set.card = P.h0 * (simplexFinset d P.T0).card := by
    dsimp only [E_set]; rw [Finset.card_product, Finset.card_range]
  have hE_pos : 1 ≤ E_set.card := by
    rw [hE_card]
    refine Nat.mul_pos (by have := P.hh0_ge16; omega) ?_
    rw [Finset.card_pos]; exact ⟨0, mem_simplexFinset.mpr (by simp)⟩
  have h2E_le_N : 2 * E_set.card ≤ S0.card := by rw [hE_card]; exact hS0_card
  let eE : Fin E_set.card ≃ E_set := E_set.equivFin.symm
  let eS : Fin S0.card ≃ S0 := S0.equivFin.symm
  let A_mat : Fin E_set.card → Fin S0.card → ℤ := fun row col =>
    let m := (eE row).val.1
    let τ := (eE row).val.2
    let lam := (eS col).val
    (∏ r : Fin d, etaCoord b lam r ^ τ r) * (monomProd q lam : ℤ) ^ m
  have h2BL_pos : 1 ≤ 2 * B * P.L_cap := by
    have h1 : 1 ≤ P.L_cap := by
      by_contra h0; push Not at h0
      have hLc0 : P.L_cap = 0 := by omega
      have hL0 : ∀ i, P.L i = 0 := fun i => Nat.eq_zero_of_le_zero (hLc0 ▸ P.hL_le_cap i)
      have hbox1 : ∏ i : Fin (d + 1), (P.L i + 1) = 1 := by simp [hL0]
      omega
    nlinarith only [hB, h1]
  have hA_bound : ∀ row col, |A_mat row col| ≤ (P.M_sieg : ℤ) := by
    intro row col
    dsimp only [A_mat]
    set m := (eE row).val.1
    set τ := (eE row).val.2
    set lam := (eS col).val
    have hE_mem := (eE row).property
    have hm_lt : m < P.h0 := Finset.mem_range.mp (Finset.mem_product.mp hE_mem).1
    have hτ_le : ∑ r : Fin d, τ r ≤ P.T0 := mem_simplexFinset.mp (Finset.mem_product.mp hE_mem).2
    have hlam_L : ∀ i, lam i ≤ P.L i := fun i =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (hS0_sub (eS col).property)) i))
    have hlam_cap : ∀ i, lam i ≤ P.L_cap := fun i => le_trans (hlam_L i) (P.hL_le_cap i)
    have h2BL_ge1 : (1 : ℤ) ≤ (2 * B * P.L_cap : ℤ) := by exact_mod_cast h2BL_pos
    have heta_bd : |∏ r : Fin d, etaCoord b lam r ^ τ r| ≤ ((2 * B * P.L_cap : ℤ)) ^ P.T0 := by
      rw [Finset.abs_prod]
      calc ∏ r : Fin d, |etaCoord b lam r ^ τ r|
          = ∏ r : Fin d, |etaCoord b lam r| ^ τ r := Finset.prod_congr rfl fun r _ => abs_pow _ _
        _ ≤ ∏ r : Fin d, (2 * B * P.L_cap : ℤ) ^ τ r :=
            Finset.prod_le_prod (fun r _ => pow_nonneg (abs_nonneg _) _) fun r _ =>
              pow_le_pow_left₀ (abs_nonneg _) (abs_etaCoord_le hu hv hlam_cap r) _
        _ = (2 * B * P.L_cap : ℤ) ^ (∑ r : Fin d, τ r) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 * B * P.L_cap : ℤ) ^ P.T0 := pow_le_pow_right₀ h2BL_ge1 hτ_le
    have hR_le : (monomProd q lam : ℤ) ^ m ≤ ((∏ i : Fin (d + 1), q i ^ P.L i : ℕ) : ℤ) ^ P.h0 := by
      have h1 : monomProd q lam ≤ ∏ i : Fin (d + 1), q i ^ P.L i :=
        Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_right (hprime i).pos (hlam_L i)
      have h2 : (monomProd q lam) ^ m ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0 :=
        le_trans (Nat.pow_le_pow_left h1 m)
          (Nat.pow_le_pow_right (Finset.prod_pos fun i _ => pow_pos (hprime i).pos _) (by omega))
      exact_mod_cast h2
    have hm_nn : |(monomProd q lam : ℤ)| = (monomProd q lam : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, hm_nn, hMsieg_eq]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul heta_bd hR_le (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  obtain ⟨p_vec, ⟨j0_nz, hp_nz⟩, hp_bd, hp_zero⟩ :=
    siegel_lemma_int A_mat hE_pos h2E_le_N P.hMsieg_pos hA_bound
  set P0 : (Fin (d + 1) → ℕ) → ℤ := fun lam =>
    if h : lam ∈ S0 then p_vec (eS.symm ⟨lam, h⟩) else 0
  have hP0_nz : ∃ lam ∈ S0, P0 lam ≠ 0 :=
    ⟨(eS j0_nz).val, (eS j0_nz).property, by
      dsimp only [P0]; rw [dif_pos (eS j0_nz).property]; simpa using hp_nz⟩
  have hP0_bd : ∀ lam ∈ S0, |P0 lam| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
    intro lam hlam
    dsimp only [P0]; rw [dif_pos hlam]
    have h1 := hp_bd (eS.symm ⟨lam, hlam⟩)
    have h2 : (S0.card : ℤ) ≤ ((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hS0_le_box
    have hM_nn : (0 : ℤ) ≤ (P.M_sieg : ℤ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hM_nn]
  have hP0_zero : ∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ P.T0 →
      PsiIntSE q b S0 P0 m τ = 0 := by
    intro m hm τ hτ
    have hmem : (m, τ) ∈ E_set := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, mem_simplexFinset.mpr hτ⟩
    have hz := hp_zero (eE.symm ⟨(m, τ), hmem⟩)
    dsimp only [PsiIntSE]
    have hsum_eq : ∑ lam ∈ S0, P0 lam * (∏ r : Fin d, etaCoord b lam r ^ τ r) * (monomProd q lam : ℤ) ^ m =
        ∑ col : Fin S0.card, A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col := by
      rw [← Finset.sum_attach S0]
      exact Fintype.sum_equiv eS.symm
        (fun x : S0 => P0 x.val * (∏ r : Fin d, etaCoord b x.val r ^ τ r) * (monomProd q x.val : ℤ) ^ m)
        (fun col : Fin S0.card => A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col)
        fun x => by
          dsimp only [P0, A_mat]
          rw [dif_pos x.property, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          ring
    rw [hsum_eq]; exact hz
  -- 3) 도함수 잔여 예산
  set drop_j : ℕ → ℕ := fun j => (∑ k ∈ Finset.range R, P.δ_step j k) + P.Δ2_step j + P.Δ3_step j
  set T_rem : ℕ → ℕ := fun j => P.T0 - ∑ j' ∈ Finset.range j, drop_j j'
  -- 4) 귀납법: j ≤ K 에 대해 ℓ = 5 분할 슬라이스 (S_j, P_j) 존재
  have hInd : ∀ j ≤ P.K,
      ∃ (S_j : Finset (Fin (d + 1) → ℕ)) (P_j : (Fin (d + 1) → ℕ) → ℤ),
        S_j.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) ∧
        (∀ μ ∈ S_j, ∀ i, μ i ≤ P.L i / 5 ^ j) ∧
        (∃ μ ∈ S_j, P_j μ ≠ 0) ∧
        (∀ μ ∈ S_j, |P_j μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ)) ∧
        (∀ μ₁ ∈ S_j, ∀ μ₂ ∈ S_j,
          ((p : ℤ) ^ 3) ∣ ((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ))) ∧
        (∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_rem j →
          PsiIntSE q b S_j P_j m τ = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨S0, P0, hS0_le_box, fun μ hμ i => by
          have := (Fintype.mem_piFinset.mp (hS0_sub hμ)) i
          simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp this),
        hP0_nz, hP0_bd, fun μ₁ h1 μ₂ h2 => ?_, fun m hm τ hτ => ?_⟩
      · have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        have hsub0 : (((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ) : ℤ) : ZMod (p ^ 3)) = 0 := by
          push_cast; rw [he1, he2, sub_self]
        have hd3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 3)).mp hsub0
        simpa only [Nat.cast_pow] using hd3
      · exact hP0_zero m hm τ (by simpa [T_rem] using hτ)
    | succ j ih =>
      intro hjK
      have hj_lt : j < P.K := by omega
      obtain ⟨S_j, P_j, hcard_j, hμ_j, ⟨μ0, hμ0_mem, hμ0_ne⟩, hP_j, hcoset_j, hzero_j⟩ :=
        ih (by omega)
      have hμ_j2 : ∀ μ ∈ S_j, ∀ i, μ i ≤ P.L i / 2 ^ j := fun μ hμ i =>
        le_trans (hμ_j μ hμ i) (Nat.div_le_div_left (Nat.pow_le_pow_left (by norm_num) j) (by positivity))
      have hdrop_le : drop_j j ≤ T_rem j := by
        have hsum_j1 : ∑ j' ∈ Finset.range (j + 1), drop_j j' ≤ P.T0 :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : j + 1 ≤ P.K))) hBudget
        rw [Finset.sum_range_succ] at hsum_j1
        dsimp only [T_rem]; omega
      -- Phase 1 내측 귀납법
      set T_in : ℕ → ℕ := fun k => T_rem j - ∑ k' ∈ Finset.range k, P.δ_step j k'
      have hPhase1_loop : ∀ k ≤ R,
          ∀ m < 2 ^ k * P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_in k →
            PsiIntSE q b S_j P_j m τ = 0 := by
        intro k
        induction k with
        | zero =>
          intro _ m hm τ hτ
          exact hzero_j m (by simpa using hm) τ (by simpa [T_in] using hτ)
        | succ k ihk =>
          intro hkR
          have hk_lt : k < R := by omega
          have hδ_le_Tin : P.δ_step j k ≤ T_in k := by
            have hsum_k1 : ∑ k' ∈ Finset.range (k + 1), P.δ_step j k' ≤ drop_j j := by
              have h1 := Finset.sum_le_sum_of_subset (f := P.δ_step j) (Finset.range_mono (by omega : k + 1 ≤ R))
              dsimp only [drop_j]; omega
            rw [Finset.sum_range_succ] at hsum_k1
            dsimp only [T_in]; omega
          have hTin_succ : T_in (k + 1) = T_in k - P.δ_step j k := by
            dsimp only [T_in]; rw [Finset.sum_range_succ]; omega
          have hV_step : 2 * ((2 ^ k * P.h0) * P.δ_step j k + 2 + r_bd) ≤ V := by
            have h1 := lt_of_le_of_lt (hV1 j hj_lt k hk_lt) hgt
            have h2 : 2 * ((2 ^ k * P.h0) * P.δ_step j k) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
            omega
          have hstep := phase1_double_step
            (h := 2 ^ k * P.h0) (Δ := P.δ_step j k) (T := T_in k) (V := V)
            (by have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
            (P.hδ_ge1 j k) hδ_le_Tin hndvd hbd_ne hdvd hV_step μ0
            (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
            (ihk (by omega))
            (fun m hm τ hτ => by
              have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
                have : T_in k - P.δ_step j k ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
                omega
              have hm_le : (m : ℝ) ≤ ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) := by exact_mod_cast hm.le
              have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
                hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j2 hP_j hτ_T0 (Nat.cast_nonneg m)
              have hexp_mono : Real.exp (P.A0 + (m : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
                  Real.exp (P.A0 + ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
                Real.exp_le_exp.mpr (by
                  have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                    have := P.hU_ge10; positivity
                  nlinarith only [hm_le, hnn])
              have hp_mono : (p : ℝ) ^ ((2 ^ k * P.h0) * P.δ_step j k / 4) ≤
                  (p : ℝ) ^ ((2 ^ k * P.h0) * P.δ_step j k / 2) :=
                pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
              exact lt_of_lt_of_le
                (lt_of_le_of_lt (le_trans (abs_psiIntSE_le_weighted_sum m τ) (le_trans hw hexp_mono))
                  (hPhase1 j hj_lt k hk_lt)) hp_mono)
          intro m hm τ hτ
          rw [hTin_succ] at hτ
          have hm' : m < 2 * (2 ^ k * P.h0) := by rw [pow_succ'] at hm; linarith only [hm]
          exact hstep m hm' τ hτ
      -- Phase 2: 고정 ℓ = 5 분할
      have hΔ2_le_TinR : P.Δ2_step j ≤ T_in R := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hV_p2 : 2 * ((2 ^ R * P.h0) * P.Δ2_step j + 2 + r_bd) ≤ V := by
        have h1 := lt_of_le_of_lt (hV2 j hj_lt) hgt
        have h2 : 2 * ((2 ^ R * P.h0) * P.Δ2_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hp2 := phase2_ell_div_step (ℓ := 5)
        h5_prime h5_ndvd_p h5_ndvd_pm1
        (h_R := 2 ^ R * P.h0) (h0 := P.h0) (Δ := P.Δ2_step j) (T := T_in R) (V := V)
        (by have : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
        (P.hΔ2_ge1 j) hΔ2_le_TinR hinj hprime hndvd hbd_ne hdvd hV_p2 μ0
        (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
        (hPhase1_loop R le_rfl)
        (fun m hm τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            have : T_in R - P.Δ2_step j ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
            omega
          have hm_le : (m : ℝ) + (1 : ℝ) / ((5 : ℕ) : ℝ) ≤ (P.h0 : ℝ) + 1 := by
            have : (m : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm.le
            norm_num; linarith only [this]
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j2 hP_j hτ_T0
            (by positivity : (0 : ℝ) ≤ (m : ℝ) + (1 : ℝ) / ((5 : ℕ) : ℝ))
          have hexp_mono : Real.exp (P.A0 + ((m : ℝ) + (1 : ℝ) / ((5 : ℕ) : ℝ)) *
                (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
              Real.exp (P.A0 + ((P.h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                have := P.hU_ge10; positivity
              nlinarith only [hm_le, hnn])
          have hpow := pow_le_pow_left₀
            (Finset.sum_nonneg fun lam _ => by
              have h1 : (0 : ℝ) ≤ |(P_j lam : ℝ)| := abs_nonneg _
              have h2 : (0 : ℝ) ≤ ∏ r : Fin d, |(etaCoord b lam r : ℝ)| ^ τ r :=
                Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
              have h3 : (0 : ℝ) ≤ (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / ((5 : ℕ) : ℝ)) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              exact mul_nonneg (mul_nonneg h1 h2) h3)
            (le_trans hw hexp_mono) (5 ^ (d + 1))
          have hp_mono : (p : ℝ) ^ ((2 ^ R * P.h0) * P.Δ2_step j / 4) ≤
              (p : ℝ) ^ ((2 ^ R * P.h0) * P.Δ2_step j / 2) :=
            pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
          exact lt_of_lt_of_le (lt_of_le_of_lt hpow (hPhase2 j hj_lt)) hp_mono)
      dsimp only at hp2
      obtain ⟨hcoset_sl, hzero_sl⟩ := hp2
      set εstar : RadIdx (d + 1) 5 := fun i => ⟨μ0 i % 5, Nat.mod_lt _ (by norm_num)⟩
      set S_next : Finset (Fin (d + 1) → ℕ) :=
        (S_j.filter (fun lam => ∀ i, lam i % 5 = (εstar i).val)).image (fun lam i => lam i / 5)
      set P_next : (Fin (d + 1) → ℕ) → ℤ := fun μ => P_j (fun i => 5 * μ i + (εstar i).val)
      have hcard_next : S_next.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) :=
        le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hcard_j)
      have hμ_next : ∀ μ ∈ S_next, ∀ i, μ i ≤ P.L i / 5 ^ (j + 1) := by
        intro μ hμ i
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        have hlam_S := (Finset.mem_filter.mp hlam_f).1
        have h1 : lam i / 5 ≤ (P.L i / 5 ^ j) / 5 := Nat.div_le_div_right (hμ_j lam hlam_S i)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ] at h1
      have hμ_next2 : ∀ μ ∈ S_next, ∀ i, μ i ≤ P.L i / 2 ^ (j + 1) := fun μ hμ i =>
        le_trans (hμ_next μ hμ i) (Nat.div_le_div_left (Nat.pow_le_pow_left (by norm_num) (j + 1)) (by positivity))
      have hμ0_next_mem : (fun i => μ0 i / 5) ∈ S_next :=
        Finset.mem_image.mpr ⟨μ0, Finset.mem_filter.mpr ⟨hμ0_mem, fun _ => rfl⟩, rfl⟩
      have hμ0_next_ne : P_next (fun i => μ0 i / 5) ≠ 0 := by
        dsimp only [P_next]
        have hrec : (fun i => 5 * (μ0 i / 5) + (εstar i).val) = μ0 := by
          funext i; exact Nat.div_add_mod (μ0 i) 5
        rw [hrec]; exact hμ0_ne
      have hP_next : ∀ μ ∈ S_next, |P_next μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
        intro μ hμ
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        obtain ⟨hlam_S, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
        dsimp only [P_next]
        have hrec : (fun i => 5 * (lam i / 5) + (εstar i).val) = lam := by
          funext i; rw [← hlam_mod i]; exact Nat.div_add_mod (lam i) 5
        rw [hrec]; exact hP_j lam hlam_S
      -- Phase 3: 5m + 1 → m 리셋
      have hΔ3_le : P.Δ3_step j ≤ T_in R - P.Δ2_step j := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hTrem_succ : T_in R - P.Δ2_step j - P.Δ3_step j = T_rem (j + 1) := by
        dsimp only [T_in, T_rem]; conv_rhs => rw [Finset.sum_range_succ]
        dsimp only [drop_j]; omega
      have hV_p3 : 2 * (P.h0 * P.Δ3_step j + 2 + r_bd) ≤ V := by
        have h1 := lt_of_le_of_lt (hV3 j hj_lt) hgt
        have h2 : 2 * (P.h0 * P.Δ3_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hzero_next := phase3_reset_step (ℓ := 5) h5_prime h5_ndvd_p
        (h := P.h0) (Δ := P.Δ3_step j) (T := T_in R - P.Δ2_step j) (V := V)
        P.hh0_ge16 (P.hΔ3_ge1 j) hΔ3_le hndvd hbd_ne hdvd hV_p3 (fun i => μ0 i / 5)
        (fun μ hμ => hcoset_sl εstar μ _ hμ hμ0_next_mem)
        (hzero_sl εstar)
        (fun m' hm' τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            rw [hTrem_succ] at hτ; dsimp only [T_rem] at hτ; omega
          have hm'_le : (m' : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm'.le
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_next hμ_next2 hP_next hτ_T0 (Nat.cast_nonneg m')
          have hexp_mono : Real.exp (P.A0 + (m' : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) ≤
              Real.exp (P.A0 + (P.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1) := by
                have := P.hU_ge10; positivity
              nlinarith only [hm'_le, hnn])
          have hp_mono : (p : ℝ) ^ (P.h0 * P.Δ3_step j / 4) ≤ (p : ℝ) ^ (P.h0 * P.Δ3_step j / 2) :=
            pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega)
          exact lt_of_lt_of_le
            (lt_of_le_of_lt (le_trans (abs_psiIntSE_le_weighted_sum m' τ) (le_trans hw hexp_mono))
              (hPhase3 j hj_lt)) hp_mono)
      rw [hTrem_succ] at hzero_next
      exact ⟨S_next, P_next, hcard_next, hμ_next, ⟨_, hμ0_next_mem, hμ0_next_ne⟩,
        hP_next, fun μ₁ h1 μ₂ h2 => hcoset_sl εstar μ₁ μ₂ h1 h2, hzero_next⟩
  -- 5) j = K 에서 모순!
  obtain ⟨S_K, P_K, -, hμ_K, ⟨μ_end, hμ_end_mem, hμ_end_ne⟩, -, -, hzero_K⟩ := hInd P.K le_rfl
  have hall0 : ∀ μ ∈ S_K, μ = 0 := fun μ hμ => by
    funext i
    have h1 : μ i ≤ P.L i / 2 ^ P.K :=
      le_trans (hμ_K μ hμ i) (Nat.div_le_div_left (Nat.pow_le_pow_left (by norm_num) P.K) (by positivity))
    rw [P.hL_div_2K i] at h1
    exact Nat.eq_zero_of_le_zero h1
  have hSK_eq : S_K = {0} := by
    ext μ; simp only [Finset.mem_singleton]
    exact ⟨hall0 μ, fun h => h ▸ (hall0 μ_end hμ_end_mem ▸ hμ_end_mem)⟩
  have hz0 := hzero_K 0 (by have := P.hh0_ge16; omega) 0 (by simp)
  rw [hSK_eq] at hz0
  dsimp only [PsiIntSE] at hz0
  simp only [Finset.sum_singleton, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hz0
  exact hμ_end_ne (hall0 μ_end hμ_end_mem ▸ hz0)

/-! ## 5. 주 정리: 선형-지수 $p$-진 $n$-로그 Baker 정리 (차 및 합 버전) -/

/-- **정리 32B2.5 (`linear_padic_n_log_baker`, 선형-지수 $p$-진 $n$-로그 Baker 정리)**:
임의의 $n \ge 2$, 소수 $p$, 서로 다른 소수 $q_0, \dots, q_{n-1}$ ($p \nmid q_i$),
지수 $u_i, v_i \le B$ ($B \ge 2$)에 대해 $\prod q_i^{u_i} \neq \prod q_i^{v_i}$이면:
$$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} - \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le 2^{24 n + 54} \cdot p \cdot \Omega \cdot \big(W_1 + n \log(n W_1 + 2)\big)^{n + 5}!$$ -/
theorem linear_padic_n_log_baker {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (u i)) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) : ℝ) ≤
      linearPadicBakerExpr p q B := by
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    have hex_ne : ∃ i : Fin (d + 1), u i ≠ v i := by
      by_contra hall; push Not at hall
      exact hne (Finset.prod_congr rfl fun i _ => by rw [hall i])
    obtain ⟨i0, hi0⟩ := hex_ne
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i0 (Fin.last d)
    have hprod_u : (∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (u (σ i))) =
        ∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) :=
      Equiv.prod_comp σ (fun i => (q i : ℤ) ^ (u i))
    have hprod_v : (∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (v (σ i))) =
        ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) :=
      Equiv.prod_comp σ (fun i => (q i : ℤ) ^ (v i))
    have hexpr_eq : linearPadicBakerExpr p (q ∘ σ) B = linearPadicBakerExpr p q B := by
      dsimp only [linearPadicBakerExpr, linearPadicWStar, linearPadicW1]
      have hOm : (∏ i : Fin (d + 1), Real.log ((q (σ i) : ℕ) : ℝ)) =
          ∏ i : Fin (d + 1), Real.log ((q i : ℕ) : ℝ) :=
        Equiv.prod_comp σ (fun i => Real.log ((q i : ℕ) : ℝ))
      simp only [Function.comp_apply, hOm]
    have hlast_ne : u (σ (Fin.last d)) ≠ v (σ (Fin.last d)) := by
      dsimp only [σ]; rw [Equiv.swap_apply_right]; exact hi0
    have hcore : (padicValInt p ((∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (u (σ i))) -
          ∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (v (σ i))) : ℝ) ≤
        linearPadicBakerExpr p (q ∘ σ) B := by
      by_cases hp5 : 5 ≤ p
      · exact linear_padic_baker_core_p5 hd hp hp5 hB
          (hinj.comp σ.injective) (fun i => hprime (σ i)) (fun i => hndvd (σ i))
          (fun i => hu (σ i)) (fun i => hv (σ i)) hlast_ne
      · have hp23 : p = 2 ∨ p = 3 := by
          have := hp.two_le
          have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        exact linear_padic_baker_core_p23 hd hp hp23 hB
          (hinj.comp σ.injective) (fun i => hprime (σ i)) (fun i => hndvd (σ i))
          (fun i => hu (σ i)) (fun i => hv (σ i)) hlast_ne
    rw [hexpr_eq, hprod_u, hprod_v] at hcore
    exact hcore

/-- **정리 32B2.6 (`linear_padic_n_log_baker_sum`, 합 형태 선형-지수 $p$-진 $n$-로그 Baker 정리)**:
`u = v` 여부와 무관하게 모든 $u_i, v_i \le B$ ($B \ge 2$)에 대해:
$$\operatorname{padicValNat}\ p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} + \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le \mathrm{linearPadicBakerExpr}\ p\ q\ (2 B)!$$ -/
theorem linear_padic_n_log_baker_sum {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B) :
    (padicValNat p ((∏ i : Fin n, q i ^ (u i)) + ∏ i : Fin n, q i ^ (v i)) : ℝ) ≤
      linearPadicBakerExpr p q (2 * B) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set A_n : ℕ := ∏ i : Fin n, q i ^ (u i)
  set B_n : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hA_pos : 0 < A_n := Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
  have hB_pos : 0 < B_n := Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
  by_cases heq : A_n = B_n
  · have hA_ndvd : ¬ p ∣ A_n :=
      hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
        (hp.coprime_iff_not_dvd.mpr (hndvd i)).pow_right _)
    have hmult_le1 : padicValNat p (A_n + B_n) ≤ 1 := by
      rw [← heq, show A_n + A_n = 2 * A_n by ring, ← Nat.factorization_def _ hp,
          Nat.factorization_mul (by norm_num) hA_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hA_ndvd, add_zero]
      by_cases hp2 : p = 2
      · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two]
      · have hnd2 : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd2]; omega
    have hexpr_ge1 : (1 : ℝ) ≤ linearPadicBakerExpr p q (2 * B) := by
      dsimp only [linearPadicBakerExpr]
      have hlogq : ∀ i : Fin n, (0.5 : ℝ) ≤ Real.log (q i : ℝ) := fun i => by
        have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
        linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2]
      have hOm_ge : (1 : ℝ) ≤ (2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) := by
        have h2n : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
        rw [h2n, ← Finset.prod_mul_distrib]
        exact real_one_le_prod_lin Finset.univ _ fun i _ => by linarith only [hlogq i]
      have hOm_pos : 0 < ∏ i : Fin n, Real.log (q i : ℝ) :=
        Finset.prod_pos fun i _ => by linarith only [hlogq i]
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hW1_ge4 : 4 ≤ linearPadicW1 p q (2 * B) := by
        dsimp only [linearPadicW1]
        have h1 : 0 ≤ Real.log ((2 * (2 * B : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
        have h2 : 0 ≤ Real.log ((∏ i : Fin n, Real.log (q i : ℝ)) + 2) := Real.log_nonneg (by linarith)
        have h3 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith)
        have h4 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
        linarith only [h1, h2, h3, h4]
      have hWs_ge1 : 1 ≤ linearPadicWStar p q (2 * B) := by
        dsimp only [linearPadicWStar]
        have hlog_nn : 0 ≤ Real.log ((n : ℝ) * linearPadicW1 p q (2 * B) + 2) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; nlinarith only [this, hW1_ge4])
        have hmul_nn : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) * linearPadicW1 p q (2 * B) + 2) := by positivity
        linarith only [hW1_ge4, hmul_nn]
      have h2split : (2 : ℝ) ^ (54 + 24 * n) * (p : ℝ) * (∏ i : Fin n, Real.log (q i : ℝ)) =
          (2 : ℝ) ^ (54 + 23 * n) * ((2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ))) * (p : ℝ) := by
        have hp2 : (2 : ℝ) ^ (54 + 24 * n) = (2 : ℝ) ^ (54 + 23 * n) * (2 : ℝ) ^ n := by
          rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
        rw [hp2]; ring
      rw [h2split]
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (54 + 23 * n) := one_le_pow₀ (by norm_num)
      have hWpow : (1 : ℝ) ≤ (linearPadicWStar p q (2 * B)) ^ (5 + n) := one_le_pow₀ hWs_ge1
      have a1 : (1 : ℝ) ≤ (2 : ℝ) ^ (54 + 23 * n) * ((2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ))) := by
        nlinarith only [h2p, hOm_ge]
      have a2 : (1 : ℝ) ≤ (2 : ℝ) ^ (54 + 23 * n) * ((2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ))) * (p : ℝ) := by
        nlinarith only [a1, hp_ge2]
      nlinarith only [a2, hWpow]
    exact le_trans (by exact_mod_cast hmult_le1) hexpr_ge1
  · have h2u_ne : (∏ i : Fin n, q i ^ (2 * u i)) ≠ ∏ i : Fin n, q i ^ (2 * v i) := by
      have hAu : (∏ i : Fin n, q i ^ (2 * u i)) = A_n ^ 2 := by
        dsimp only [A_n]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      have hBv : (∏ i : Fin n, q i ^ (2 * v i)) = B_n ^ 2 := by
        dsimp only [B_n]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      rw [hAu, hBv]; intro hsq; exact heq (by nlinarith)
    have hdiff_ne : (∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i) ≠ 0 := by
      intro h0
      have h1 : ((∏ i : Fin n, q i ^ (2 * u i) : ℕ) : ℤ) = ((∏ i : Fin n, q i ^ (2 * v i) : ℕ) : ℤ) := by
        push_cast; linarith only [h0]
      exact h2u_ne (by exact_mod_cast h1)
    have hdvd_sq : ((A_n + B_n : ℕ) : ℤ) ∣
        ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) := by
      have hAu : (∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) = (A_n : ℤ) ^ 2 := by
        dsimp only [A_n]; push_cast; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      have hBv : (∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) = (B_n : ℤ) ^ 2 := by
        dsimp only [B_n]; push_cast; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      rw [hAu, hBv]
      exact ⟨(A_n : ℤ) - (B_n : ℤ), by push_cast; ring⟩
    have hmult_le : padicValNat p (A_n + B_n) ≤
        padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) := by
      have hp_dvd_sum : (p : ℤ) ^ padicValNat p (A_n + B_n) ∣ ((A_n + B_n : ℕ) : ℤ) := by
        have h1 : p ^ padicValNat p (A_n + B_n) ∣ (A_n + B_n) := by
          rw [← Nat.factorization_def _ hp]; exact Nat.ordProj_dvd _ _
        exact_mod_cast h1
      have hp_dvd_diff := dvd_trans hp_dvd_sum hdvd_sq
      rcases (padicValInt_dvd_iff _ _).mp hp_dvd_diff with h0 | hle
      · exact absurd h0 hdiff_ne
      · exact hle
    have hbak := linear_padic_n_log_baker hn hp hinj hprime hndvd
      (B := 2 * B) (by omega) (fun i => by have := hu i; omega) (fun i => by have := hv i; omega) h2u_ne
    exact le_trans (by exact_mod_cast hmult_le) hbak

end AbcResearch
