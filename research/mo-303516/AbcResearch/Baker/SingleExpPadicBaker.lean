/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Core.BesicovitchAndHermite
import AbcResearch.Baker.PadicNLogBaker
import AbcResearch.Core.CoprimeRootBesicovitch

/-!
# 모듈 28B: 단일-지수 서로소-근 코셋 환원 $p$-진 $n$-로그 Baker 정리 (`SingleExpPadicBaker`)

## 수학적 돌파구
기존 `PadicNLogBaker`(모듈 26)는
1. 모든 $q_i$를 $q_i^{e_p}$로 올려 $(p^{3n} \Omega)^{2n+1}$이 발생했고,
2. $2^{n^2}$ 배 외삽 때문에 $n = \omega(ab)$가 고정일 때만 적용 가능했다.

본 모듈은 세 가지 창조적 기법을 결합하여 **모든 제한을 깨는 단일-지수(single-exponential) $p$-진 Baker 하한**을 구축한다:
1. **균일 $\bmod p^3$ 코셋 환원**: 상자 $\prod \{0, \dots, L_i\}$를 $R_\lambda \bmod p^3$로 분할해 비둘기집으로 크기 $\ge L_0^n / (2^n p^3 \Omega)$인 단일 코셋을 추출한다 ($p$ 의존성 $p^3$, $n$과 무관!).
2. **서로소 소수 $\ell \nmid p(p-1)$ 기반 $\ell$-분할**: $x \mapsto x^\ell$이 $(\mathbb{Z}/p^M\mathbb{Z})^\times$의 전단사이므로, (a) 매 분할 단계마다 코셋 불변량 $R_\mu \equiv g_{k+1} \pmod{p^3}$이 자동 보존되고, (b) `CoprimeRootBesicovitch`의 `radMat_padic_dvd` + `radMat_det_eq_prod_complex` + `besicovitch_prime_root_det_ne_zero`로 복소 켤레가 $\ell^n$개만 발생한다.
3. **3-단계 외삽-분할-연속노드 리셋 루프**:
   - Phase 1: 정수 $z$에서 $R = n(\lfloor \log_2 \ell \rfloor + 1) + 10$회 배가($2^R \ge 1024 \ell^n$, 차수 $1$!)
   - Phase 2: $x_0 = m + d_\ell \equiv m + 1/\ell \pmod{p^{2S}}$에서 Besicovitch $\ell$-분할
   - Phase 3: $w_0 = d_\ell(m' - 1)$ ($\ell w_0 + 1 \equiv m' \pmod{p^{2S}}$)에서 1-단계 연속노드 리셋
   - $K_{\text{halve}}$회 반복 후 1-점 상자 $\{0\}$에서 $P_{K_{\text{halve}}}(0) = 0$ 모순!

결과적으로 $2^{n^2}$와 $p^{3n}$을 완전히 소멸시킨 **단일-지수 $p$-진 $n$-로그 Baker 정리**를
`sorry`와 커스텀 공리 없이 순수 Lean 4 커널로 증명한다.
-/

namespace AbcResearch

open Finset Polynomial

/-! ## 1. `truncExp` 립시츠/단사성 및 코셋 로그 합동 엔진 -/

/-- 보조: `ValGe p 1 e`이면 `1 + e ≠ 0`이고 `padicValRat p (1 + e) = 0`이다. -/
lemma padicValRat_one_add_of_valGe_one {p : ℕ} [Fact p.Prime] {e : ℚ}
    (he : ValGe p 1 e) : (1 : ℚ) + e ≠ 0 ∧ padicValRat p ((1 : ℚ) + e) = 0 := by
  by_cases he0 : e = 0
  · subst he0; simp [padicValRat.one]
  · rcases he with rfl | hev
    · exact absurd rfl he0
    · have h1_ne : (1 : ℚ) ≠ 0 := one_ne_zero
      have hlt : padicValRat p (1 : ℚ) < padicValRat p e := by
        rw [padicValRat.one]; omega
      have hne : (1 : ℚ) + e ≠ 0 := by
        intro h0
        have heq : e = -1 := by linarith
        rw [heq, padicValRat.neg, padicValRat.one] at hev
        omega
      refine ⟨hne, ?_⟩
      rw [padicValRat.add_eq_min hne h1_ne he0 hlt.ne]
      rw [min_eq_left hlt.le, padicValRat.one]

/-- 보조: `ValGe p 3 a`, `ValGe p 3 b`, `k ≥ 2`이면 `(∑ j < k, a^j b^{k-1-j}) / k!`은 `ValGe p 1`이다. -/
private lemma valGe_geom_sum_div_factorial {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b) {k : ℕ} (hk : 2 ≤ k) :
    ValGe p 1 ((∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ)) := by
  have hsum : ValGe p (3 * ((k - 1 : ℕ) : ℤ)) (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) := by
    refine valGe_sum fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have h1 := valGe_pow ha j
    have h2 := valGe_pow hb (k - 1 - j)
    have hmul := valGe_mul h1 h2
    refine valGe_mono ?_ hmul
    have hadd : j + (k - 1 - j) = k - 1 := by omega
    have hadd_z : (j : ℤ) + ((k - 1 - j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hadd
    linarith
  have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) hsum
  have hfac := padicVal_factorial_le (p := p) k
  refine valGe_mono ?_ hdiv
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1]
  have hfac_z : (padicValNat p k.factorial : ℤ) ≤ (k : ℤ) := by exact_mod_cast hfac
  omega

/-- **보조정리 28B.1 (`truncExp_sub_eq_mul_unit`)**:
`S ≥ 2`, `ValGe p 3 a`, `ValGe p 3 b`이면
`truncExp S a - truncExp S b = (a - b) * U`이고 `U ≠ 0`, `padicValRat p U = 0`인 `U : ℚ`가 존재한다! -/
lemma truncExp_sub_eq_mul_unit {p : ℕ} [Fact p.Prime] {S : ℕ} (hS : 2 ≤ S)
    {a b : ℚ} (ha : ValGe p 3 a) (hb : ValGe p 3 b) :
    ∃ U : ℚ, truncExp S a - truncExp S b = (a - b) * U ∧
      U ≠ 0 ∧ padicValRat p U = 0 := by
  let E : ℚ := ∑ k ∈ Finset.Ico 2 S,
    (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ)
  have hE : ValGe p 1 E := valGe_sum fun k hk =>
    valGe_geom_sum_div_factorial ha hb (Finset.mem_Ico.mp hk).1
  obtain ⟨hU_ne, hU_val⟩ := padicValRat_one_add_of_valGe_one hE
  refine ⟨1 + E, ?_, hU_ne, hU_val⟩
  have hsplit : truncExp S a - truncExp S b =
      ∑ k ∈ Finset.range S, (a ^ k - b ^ k) / (k.factorial : ℚ) := by
    dsimp only [truncExp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h01 : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hterm0 : (a ^ 0 - b ^ 0) / ((0 : ℕ).factorial : ℚ) = 0 := by simp
  have hterm1 : (a ^ 1 - b ^ 1) / ((1 : ℕ).factorial : ℚ) = a - b := by simp
  rw [hterm0, hterm1, zero_add, mul_add, mul_one]
  congr 1
  dsimp only [E]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hgeom : (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) = a ^ k - b ^ k := by
    have h := geom_sum₂_mul a b k
    linarith
  rw [← hgeom]; ring

/-- **보조정리 28B.2 (`truncExp_sub_valGe`)**:
`ValGe p 3 a`, `ValGe p 3 b`, `ValGe p K (a - b)`이면 `ValGe p K (truncExp S a - truncExp S b)`! -/
lemma truncExp_sub_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b) (hab : ValGe p K (a - b)) :
    ValGe p K (truncExp S a - truncExp S b) := by
  by_cases hS : 2 ≤ S
  · obtain ⟨U, hEq, _, hU_val⟩ := truncExp_sub_eq_mul_unit hS ha hb
    rw [hEq]
    have hU0 : ValGe p 0 U := Or.inr (by omega)
    simpa only [add_zero] using valGe_mul hab hU0
  · interval_cases S
    · simp [truncExp, valGe_zero]
    · simp [truncExp, valGe_zero]

/-- **보조정리 28B.3 (`truncExp_inj_valGe`, 절단 지수 단사성)**:
`S ≥ 2`, `ValGe p 3 a`, `ValGe p 3 b`, `ValGe p K (truncExp S a - truncExp S b)`이면
`ValGe p K (a - b)`! -/
lemma truncExp_inj_valGe {p : ℕ} [Fact p.Prime] {S : ℕ} (hS : 2 ≤ S) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b)
    (hdiff : ValGe p K (truncExp S a - truncExp S b)) :
    ValGe p K (a - b) := by
  obtain ⟨U, hEq, hU_ne, hU_val⟩ := truncExp_sub_eq_mul_unit hS ha hb
  rw [hEq] at hdiff
  by_cases h0 : a - b = 0
  · exact Or.inl h0
  · rcases hdiff with hprod0 | hval
    · exact absurd ((mul_eq_zero.mp hprod0).resolve_right hU_ne) h0
    · refine Or.inr ?_
      rw [padicValRat.mul h0 hU_ne, hU_val, add_zero] at hval
      exact hval

/-- 보조: 모든 소수 `p`에 대해 `padicValNat p (padicExp p) = 2`! -/
lemma multiplicity_padicExp {p : ℕ} [Fact p.Prime] :
    padicValNat p (padicExp p) = 2 := by
  have hp : p.Prime := Fact.out
  rw [← Nat.factorization_def (padicExp p) hp]
  dsimp only [padicExp]
  by_cases hp2 : p = 2
  · subst hp2
    rw [if_pos rfl]
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two]
    simp
  · rw [if_neg hp2]
    have hpm1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hndvd : ¬ p ∣ (p - 1) := fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega
    have hsq : p * p * (p - 1) = p ^ 2 * (p - 1) := by ring
    rw [hsq, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hpm1_ne, Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- 보조: `ValGe p k x`이면 `ValGe p (k - 2) (x / (padicExp p : ℚ))`! -/
lemma valGe_div_padicExp {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} (hx : ValGe p k x) :
    ValGe p (k - 2) (x / (padicExp p : ℚ)) := by
  have hp : p.Prime := Fact.out
  have hne : padicExp p ≠ 0 := Nat.ne_of_gt (padicExp_pos hp)
  have h := valGe_div_nat (p := p) hne hx
  rw [multiplicity_padicExp] at h
  exact h

/-- 보조: `p ∤ m`이면 `ValGe p k x → ValGe p k (x / m)`. -/
lemma valGe_div_nat_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} {m : ℕ}
    (hx : ValGe p k x) (hm : ¬ p ∣ m) : ValGe p k (x / (m : ℚ)) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have h := valGe_div_nat (p := p) hm0 hx
  have hmult0 : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hm
  rw [hmult0] at h
  simpa using h

/-- 보조: `∏ i, Q_i^{w_i}`에 대한 `truncExp` 합동 (`ValGe p 3 (Q_i - 1)`일 때). -/
lemma truncExp_sum_truncLog_prod_valGe {p n : ℕ} [Fact p.Prime] {S : ℕ} (hS : 1 ≤ S)
    {Q : Fin n → ℕ} (hQ : ∀ i, ValGe p 3 ((Q i : ℚ) - 1)) (w : Fin n → ℕ) :
    ValGe p (2 * (S : ℤ))
      (truncExp S (∑ i : Fin n, (w i : ℚ) * truncLog S ((Q i : ℚ) - 1)) -
        ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by
  let L : Fin n → ℚ := fun i => truncLog S ((Q i : ℚ) - 1)
  have hL3 : ∀ i, ValGe p 3 (L i) := fun i => valGe_truncLog (hQ i) S
  have hstep1 : ∀ s : Finset (Fin n),
      ValGe p (2 * (S : ℤ))
        (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      have h0 : truncExp S 0 = 1 := by
        dsimp only [truncExp]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk0; simp [zero_pow hk0]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h0, sub_self]; exact valGe_zero p _
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has]
      have ha3 : ValGe p 3 ((w a : ℚ) * L a) := by
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (w a)) (hL3 a)
      have hs3 : ValGe p 3 (∑ i ∈ s, (w i : ℚ) * L i) :=
        valGe_sum fun i _ => by
          simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)
      have hadd := valGe_neg (truncExp_add_valGe S ha3 hs3)
      have hadd' : ValGe p (2 * (S : ℤ))
          (truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i) -
            truncExp S ((w a : ℚ) * L a) * truncExp S (∑ i ∈ s, (w i : ℚ) * L i)) := by
        convert hadd using 1; ring
      have hmul : ValGe p (2 * (S : ℤ))
          (truncExp S ((w a : ℚ) * L a) *
            (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i))) := by
        simpa only [zero_add] using valGe_mul (valGe_truncExp ha3 S) ih
      have hrew : truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i) -
          truncExp S ((w a : ℚ) * L a) * ∏ i ∈ s, truncExp S ((w i : ℚ) * L i) =
          (truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i) -
            truncExp S ((w a : ℚ) * L a) * truncExp S (∑ i ∈ s, (w i : ℚ) * L i)) +
          truncExp S ((w a : ℚ) * L a) *
            (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by ring
      rw [hrew]; exact valGe_add hadd' hmul
  have hstep2 : ∀ i : Fin n,
      ValGe p (2 * (S : ℤ)) (truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i)) := by
    intro i
    have hpow' : ValGe p (2 * (S : ℤ))
        (truncExp S ((w i : ℚ) * L i) - truncExp S (L i) ^ (w i)) := by
      convert valGe_neg (truncExp_pow_valGe S (hL3 i) (w i)) using 1; ring
    have hlog := truncExp_truncLog_valGe S (hQ i)
    have hlog' : ValGe p (2 * (S : ℤ)) (truncExp S (L i) - (Q i : ℚ)) := by
      convert hlog using 1; ring
    have hdiff_pow : ValGe p (2 * (S : ℤ)) (truncExp S (L i) ^ (w i) - (Q i : ℚ) ^ (w i)) := by
      have hfac : truncExp S (L i) ^ (w i) - (Q i : ℚ) ^ (w i) =
          (truncExp S (L i) - (Q i : ℚ)) *
            ∑ j ∈ Finset.range (w i), truncExp S (L i) ^ j * (Q i : ℚ) ^ (w i - 1 - j) := by
        have := geom_sum₂_mul (truncExp S (L i)) (Q i : ℚ) (w i); linarith
      rw [hfac]
      have hsum0 : ValGe p 0
          (∑ j ∈ Finset.range (w i), truncExp S (L i) ^ j * (Q i : ℚ) ^ (w i - 1 - j)) :=
        valGe_sum fun j _ => by
          have hp1 : ValGe p 0 (truncExp S (L i) ^ j) := by
            have := valGe_pow (valGe_truncExp (hL3 i) S) j
            simpa using this
          have hp2 : ValGe p 0 ((Q i : ℚ) ^ (w i - 1 - j)) := by
            have := valGe_pow (valGe_nat_zero (p := p) (Q i)) (w i - 1 - j)
            simpa using this
          simpa only [zero_add] using valGe_mul hp1 hp2
      simpa only [add_zero] using valGe_mul hlog' hsum0
    have hrew : truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i) =
        (truncExp S ((w i : ℚ) * L i) - truncExp S (L i) ^ (w i)) +
        (truncExp S (L i) ^ (w i) - (Q i : ℚ) ^ (w i)) := by ring
    rw [hrew]; exact valGe_add hpow' hdiff_pow
  have hprod_diff : ∀ s : Finset (Fin n),
      ValGe p (2 * (S : ℤ))
        (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [valGe_zero]
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      have h1 : ValGe p (2 * (S : ℤ))
          ((truncExp S ((w a : ℚ) * L a) - (Q a : ℚ) ^ (w a)) *
            ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
        have hp0 : ValGe p 0 (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
          have h := valGe_prod (p := p) (s := s) (f := fun i => truncExp S ((w i : ℚ) * L i))
            (g := fun _ => (0 : ℤ)) (fun i _ => by
              have hwL : ValGe p 3 ((w i : ℚ) * L i) := by
                simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)
              exact valGe_truncExp hwL S)
          simpa using h
        simpa only [add_zero] using valGe_mul (hstep2 a) hp0
      have h2 : ValGe p (2 * (S : ℤ))
          ((Q a : ℚ) ^ (w a) *
            (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i))) := by
        have hq0 : ValGe p 0 ((Q a : ℚ) ^ (w a)) := by
          have := valGe_pow (valGe_nat_zero (p := p) (Q a)) (w a)
          simpa using this
        simpa only [zero_add] using valGe_mul hq0 ih
      have hrew : truncExp S ((w a : ℚ) * L a) * ∏ i ∈ s, truncExp S ((w i : ℚ) * L i) -
          (Q a : ℚ) ^ (w a) * ∏ i ∈ s, (Q i : ℚ) ^ (w i) =
          (truncExp S ((w a : ℚ) * L a) - (Q a : ℚ) ^ (w a)) *
            ∏ i ∈ s, truncExp S ((w i : ℚ) * L i) +
          (Q a : ℚ) ^ (w a) *
            (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by ring
      rw [hrew]; exact valGe_add h1 h2
  have htot : truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i) =
      (truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, truncExp S ((w i : ℚ) * L i)) +
      (∏ i : Fin n, truncExp S ((w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by ring
  rw [htot]; exact valGe_add (hstep1 Finset.univ) (hprod_diff Finset.univ)

/-- **정리 28B.4 (`coset_truncLog_linear_congr`, 균일 $\bmod p^3$ 코셋 로그 선형 합동)**:
`p ∤ q_i`이고 `R_λ = ∏ q_i^{λ_i}`, `R_{λ_0} = ∏ q_i^{λ_{0,i}}`가
`(p : ℤ)^3 ∣ (R_λ - R_{λ_0})`를 만족하면,
`β_λ = truncLog (S + 2) (R_λ / R_{λ_0} - 1)`와
`L̃_i = truncLog (S + 2) (q_i^{e_p} - 1) / e_p`에 대해:
1. `ValGe p 3 (R_λ / R_{λ_0} - 1)` 및 `ValGe p 3 β_λ`,
2. `ValGe p (2 * S + 2) (β_λ - ∑ i, ((λ i : ℤ) - (λ_0 i : ℤ) : ℚ) * L̃_i)`! -/
theorem coset_truncLog_linear_congr {p n : ℕ} [Fact p.Prime] (S : ℕ)
    {q : Fin n → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    (lam lam0 : Fin n → ℕ)
    (hcoset : ((p : ℤ) ^ 3) ∣ ((∏ i : Fin n, (q i : ℤ) ^ (lam i)) -
      (∏ i : Fin n, (q i : ℤ) ^ (lam0 i)))) :
    let e_p := padicExp p
    let R_lam : ℕ := ∏ i : Fin n, q i ^ (lam i)
    let R_0 : ℕ := ∏ i : Fin n, q i ^ (lam0 i)
    let γ : ℚ := (R_lam : ℚ) / (R_0 : ℚ) - 1
    let β : ℚ := truncLog (S + 2) γ
    let Ltilde : Fin n → ℚ := fun i =>
      truncLog (S + 2) (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
    ValGe p 3 γ ∧ ValGe p 3 β ∧
      ValGe p (2 * (S : ℤ) + 2)
        (β - ∑ i : Fin n, (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) := by
  have hp : p.Prime := Fact.out
  set e_p : ℕ := padicExp p
  set R_lam : ℕ := ∏ i : Fin n, q i ^ (lam i)
  set R_0 : ℕ := ∏ i : Fin n, q i ^ (lam0 i)
  set γ : ℚ := (R_lam : ℚ) / (R_0 : ℚ) - 1
  set β : ℚ := truncLog (S + 2) γ
  set Q : Fin n → ℕ := fun i => q i ^ e_p
  set Lraw : Fin n → ℚ := fun i => truncLog (S + 2) ((Q i : ℚ) - 1)
  set Ltilde : Fin n → ℚ := fun i => Lraw i / (e_p : ℚ)
  have hR0_ndvd : ¬ p ∣ R_0 := by
    have hcop : Nat.Coprime p R_0 :=
      Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hcop
  have hR0_ne : (R_0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hR0_ndvd (h ▸ dvd_zero p))
  have hγ3 : ValGe p 3 γ := by
    have hγ_eq : γ = (((R_lam : ℤ) - (R_0 : ℤ) : ℤ) : ℚ) / (R_0 : ℚ) := by
      dsimp only [γ]; field_simp [hR0_ne]; push_cast; ring
    rw [hγ_eq]
    have hnum : ValGe p 3 (((R_lam : ℤ) - (R_0 : ℤ) : ℤ) : ℚ) := by
      have hd : ((p : ℤ) ^ 3) ∣ ((R_lam : ℤ) - (R_0 : ℤ)) := by
        dsimp only [R_lam, R_0]; push_cast; exact hcoset
      exact valGe_int_of_dvd hd
    exact valGe_div_nat_of_not_dvd hnum hR0_ndvd
  have hβ3 : ValGe p 3 β := valGe_truncLog hγ3 (S + 2)
  refine ⟨hγ3, hβ3, ?_⟩
  have hQ3 : ∀ i, ValGe p 3 ((Q i : ℚ) - 1) := fun i => by
    have hd := pow_padicExp_sub_one_dvd hp (hq i)
    have hq_eq : ((Q i : ℚ) - 1) = ((((q i : ℤ) ^ e_p - 1 : ℤ)) : ℚ) := by
      dsimp only [Q, e_p]; push_cast; ring
    rw [hq_eq]
    exact valGe_int_of_dvd hd
  have hLraw3 : ∀ i, ValGe p 3 (Lraw i) := fun i => valGe_truncLog (hQ3 i) (S + 2)
  set A : ℚ := (e_p : ℚ) * β
  set B_pos : ℚ := ∑ i : Fin n, (lam i : ℚ) * Lraw i
  set B_neg : ℚ := ∑ i : Fin n, (lam0 i : ℚ) * Lraw i
  set B : ℚ := B_pos - B_neg
  have hA3 : ValGe p 3 A := by
    simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) e_p) hβ3
  have hBpos3 : ValGe p 3 B_pos :=
    valGe_sum fun i _ => by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (lam i)) (hLraw3 i)
  have hBneg3 : ValGe p 3 B_neg :=
    valGe_sum fun i _ => by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (lam0 i)) (hLraw3 i)
  have hB3 : ValGe p 3 B := valGe_sub hBpos3 hBneg3
  have hA_exp : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
      (truncExp (S + 2) A - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) := by
    have h1' : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
        (truncExp (S + 2) ((e_p : ℚ) * β) - truncExp (S + 2) β ^ e_p) := by
      convert valGe_neg (truncExp_pow_valGe (S + 2) hβ3 e_p) using 1; ring
    have h2 := truncExp_truncLog_valGe (S + 2) hγ3
    have h1g : (1 : ℚ) + γ = (R_lam : ℚ) / (R_0 : ℚ) := by dsimp only [γ]; ring
    rw [h1g] at h2
    have hdiff_pow : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
        (truncExp (S + 2) β ^ e_p - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) := by
      have hfac : truncExp (S + 2) β ^ e_p - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p =
          (truncExp (S + 2) β - (R_lam : ℚ) / (R_0 : ℚ)) *
            ∑ j ∈ Finset.range e_p,
              truncExp (S + 2) β ^ j * ((R_lam : ℚ) / (R_0 : ℚ)) ^ (e_p - 1 - j) := by
        have := geom_sum₂_mul (truncExp (S + 2) β) ((R_lam : ℚ) / (R_0 : ℚ)) e_p; linarith
      rw [hfac]
      have hRrat0 : ValGe p 0 ((R_lam : ℚ) / (R_0 : ℚ)) :=
        valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) R_lam) hR0_ndvd
      have hsum0 : ValGe p 0
          (∑ j ∈ Finset.range e_p,
            truncExp (S + 2) β ^ j * ((R_lam : ℚ) / (R_0 : ℚ)) ^ (e_p - 1 - j)) :=
        valGe_sum fun j _ => by
          have hp1 : ValGe p 0 (truncExp (S + 2) β ^ j) := by
            have := valGe_pow (valGe_truncExp hβ3 (S + 2)) j; simpa using this
          have hp2 : ValGe p 0 (((R_lam : ℚ) / (R_0 : ℚ)) ^ (e_p - 1 - j)) := by
            have := valGe_pow hRrat0 (e_p - 1 - j); simpa using this
          simpa only [zero_add] using valGe_mul hp1 hp2
      simpa only [add_zero] using valGe_mul h2 hsum0
    have hrew : truncExp (S + 2) A - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p =
        (truncExp (S + 2) ((e_p : ℚ) * β) - truncExp (S + 2) β ^ e_p) +
        (truncExp (S + 2) β ^ e_p - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) := by ring
    rw [hrew]; exact valGe_add h1' hdiff_pow
  have hB_exp : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
      (truncExp (S + 2) B - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) := by
    have hadd_B : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
        (truncExp (S + 2) B_pos - truncExp (S + 2) B * truncExp (S + 2) B_neg) := by
      have h := valGe_neg (truncExp_add_valGe (S + 2) hB3 hBneg3)
      have hsum_eq : B + B_neg = B_pos := by dsimp only [B]; ring
      rw [hsum_eq] at h
      convert h using 1; ring
    have hpos_prod := truncExp_sum_truncLog_prod_valGe (p := p) (S := S + 2) (by omega) hQ3 lam
    have hneg_prod := truncExp_sum_truncLog_prod_valGe (p := p) (S := S + 2) (by omega) hQ3 lam0
    have hprod_lam : (∏ i : Fin n, (Q i : ℚ) ^ (lam i)) = (R_lam : ℚ) ^ e_p := by
      dsimp only [Q, R_lam]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    have hprod_lam0 : (∏ i : Fin n, (Q i : ℚ) ^ (lam0 i)) = (R_0 : ℚ) ^ e_p := by
      dsimp only [Q, R_0]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hprod_lam] at hpos_prod
    rw [hprod_lam0] at hneg_prod
    have hmul_R0 : ValGe p (2 * ((S + 2 : ℕ) : ℤ))
        (truncExp (S + 2) B * (R_0 : ℚ) ^ e_p - (R_lam : ℚ) ^ e_p) := by
      have hrew : truncExp (S + 2) B * (R_0 : ℚ) ^ e_p - (R_lam : ℚ) ^ e_p =
          -(truncExp (S + 2) B * (truncExp (S + 2) B_neg - (R_0 : ℚ) ^ e_p)) +
          -(truncExp (S + 2) B_pos - truncExp (S + 2) B * truncExp (S + 2) B_neg) +
          (truncExp (S + 2) B_pos - (R_lam : ℚ) ^ e_p) := by ring
      rw [hrew]
      refine valGe_add (valGe_add ?_ (valGe_neg hadd_B)) hpos_prod
      exact valGe_neg (by simpa only [zero_add] using valGe_mul (valGe_truncExp hB3 (S + 2)) hneg_prod)
    have hR0e_ndvd : ¬ p ∣ R_0 ^ e_p := fun hd => hR0_ndvd (hp.dvd_of_dvd_pow hd)
    have hdiv := valGe_div_nat_of_not_dvd hmul_R0 hR0e_ndvd
    have heq_div : (truncExp (S + 2) B * (R_0 : ℚ) ^ e_p - (R_lam : ℚ) ^ e_p) / ((R_0 ^ e_p : ℕ) : ℚ) =
        truncExp (S + 2) B - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p := by
      push_cast; rw [div_pow]; field_simp [pow_ne_zero e_p hR0_ne]
    rwa [heq_div] at hdiv
  have hAB_exp : ValGe p (2 * ((S + 2 : ℕ) : ℤ)) (truncExp (S + 2) A - truncExp (S + 2) B) := by
    have hrew : truncExp (S + 2) A - truncExp (S + 2) B =
        (truncExp (S + 2) A - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) -
        (truncExp (S + 2) B - ((R_lam : ℚ) / (R_0 : ℚ)) ^ e_p) := by ring
    rw [hrew]; exact valGe_sub hA_exp hB_exp
  have hAB : ValGe p (2 * ((S + 2 : ℕ) : ℤ)) (A - B) :=
    truncExp_inj_valGe (by omega) hA3 hB3 hAB_exp
  have hdiv_ep := valGe_div_padicExp hAB
  have hep_ne : (e_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (padicExp_pos hp))
  have heq_goal : (A - B) / (e_p : ℚ) =
      β - ∑ i : Fin n, (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i := by
    dsimp only [A, B, B_pos, B_neg, Ltilde]
    rw [sub_div, mul_div_cancel_left₀ β hep_ne]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [heq_goal] at hdiv_ep
  refine valGe_mono ?_ hdiv_ep
  omega

/-- 보조: `1 ≤ S ≤ S'`이고 `ValGe p 3 γ`이면 `ValGe p (2 * S) (truncLog S' γ - truncLog S γ)`! -/
lemma truncLog_sub_of_le {p : ℕ} [Fact p.Prime] {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S')
    {γ : ℚ} (hγ : ValGe p 3 γ) :
    ValGe p (2 * (S : ℤ)) (truncLog S' γ - truncLog S γ) := by
  have hsplit : truncLog S' γ - truncLog S γ =
      ∑ k ∈ Finset.Ico S S', ((-1 : ℚ) ^ (k - 1) * γ ^ k / (k : ℚ)) := by
    dsimp only [truncLog]
    have h1 : Finset.Ico 1 S' = Finset.Ico 1 S ∪ Finset.Ico S S' := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico 1 S) (Finset.Ico S S') := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico] at hk1 hk2; omega
    rw [h1, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsplit]
  refine valGe_sum fun k hk => ?_
  have hk_ge : S ≤ k := (Finset.mem_Ico.mp hk).1
  have hterm := valGe_log_term hγ (k := k) (by omega)
  refine valGe_mono ?_ hterm
  omega

/-- 보조: `1 ≤ S ≤ S'`이고 `ValGe p 3 γ`이면 `ValGe p (2 * S) (truncExp S (truncLog S' γ) - (1 + γ))`! -/
lemma truncExp_truncLog_le_valGe {p : ℕ} [Fact p.Prime] {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S')
    {γ : ℚ} (hγ : ValGe p 3 γ) :
    ValGe p (2 * (S : ℤ)) (truncExp S (truncLog S' γ) - (1 + γ)) := by
  have h1 := truncExp_sub_valGe S (valGe_truncLog hγ S') (valGe_truncLog hγ S)
    (truncLog_sub_of_le hS hSS' hγ)
  have h2 := truncExp_truncLog_valGe S hγ
  have hrew : truncExp S (truncLog S' γ) - (1 + γ) =
      (truncExp S (truncLog S' γ) - truncExp S (truncLog S γ)) +
      (truncExp S (truncLog S γ) - (1 + γ)) := by ring
  rw [hrew]
  exact valGe_add h1 h2

/-- **정리 28B.5 (`coset_alpha_congr`, 코셋 선형 형식 소거)**:
`p^V ∣ ∏ q_i^{u_i} - ∏ q_i^{v_i}`, `b_i = u_i - v_i`, `b_d ≠ 0`, `r_bd = padicValInt p b_d`,
`S_log = S + 2 + r_bd`, `V ≥ 2 * S_log`이면,
`η_j(λ) = b_d * λ_j - b_j * λ_d`와
`α_λ = (1 / b_d) * ∑_{j < d} (η_j(λ) - η_j(λ_0)) * L̃_j`에 대해:
**`ValGe p (2 * S + 2) (β_λ - α_λ)`** 이고 **`ValGe p 3 α_λ`**! -/
theorem coset_alpha_congr {p d : ℕ} [Fact p.Prime] {S V : ℕ} (hS : 1 ≤ S)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (S + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    (lam lam0 : Fin (d + 1) → ℕ)
    (hcoset : ((p : ℤ) ^ 3) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i)) -
      (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam0 i)))) :
    let e_p := padicExp p
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let r_bd : ℕ := padicValInt p (b (Fin.last d))
    let S_log : ℕ := S + 2 + r_bd
    let η : (Fin (d + 1) → ℕ) → Fin d → ℤ := fun μ j =>
      b (Fin.last d) * (μ j.castSucc : ℤ) - b j.castSucc * (μ (Fin.last d) : ℤ)
    let Ltilde : Fin (d + 1) → ℚ := fun i =>
      truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
    let R_lam : ℕ := ∏ i : Fin (d + 1), q i ^ (lam i)
    let R_0 : ℕ := ∏ i : Fin (d + 1), q i ^ (lam0 i)
    let β : ℚ := truncLog S_log ((R_lam : ℚ) / (R_0 : ℚ) - 1)
    let α : ℚ := (1 / (b (Fin.last d) : ℚ)) *
      ∑ j : Fin d, ((η lam j - η lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
    ValGe p (2 * (S : ℤ) + 2) (β - α) ∧ ValGe p 3 α := by
  have hp : p.Prime := Fact.out
  set e_p : ℕ := padicExp p
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 + r_bd
  set η : (Fin (d + 1) → ℕ) → Fin d → ℤ := fun μ j =>
    b (Fin.last d) * (μ j.castSucc : ℤ) - b j.castSucc * (μ (Fin.last d) : ℤ)
  set Q : Fin (d + 1) → ℕ := fun i => q i ^ e_p
  set Lraw : Fin (d + 1) → ℚ := fun i => truncLog S_log ((Q i : ℚ) - 1)
  set Ltilde : Fin (d + 1) → ℚ := fun i => Lraw i / (e_p : ℚ)
  set R_lam : ℕ := ∏ i : Fin (d + 1), q i ^ (lam i)
  set R_0 : ℕ := ∏ i : Fin (d + 1), q i ^ (lam0 i)
  set β : ℚ := truncLog S_log ((R_lam : ℚ) / (R_0 : ℚ) - 1)
  set α : ℚ := (1 / (b (Fin.last d) : ℚ)) *
    ∑ j : Fin d, ((η lam j - η lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
  have hS_log_eq : S + r_bd + 2 = S_log := by omega
  have hcoset_res := coset_truncLog_linear_congr (p := p) (S + r_bd) hq lam lam0 hcoset
  rw [hS_log_eq] at hcoset_res
  obtain ⟨_, hβ3, hβ_lin⟩ := hcoset_res
  have hQ3 : ∀ i, ValGe p 3 ((Q i : ℚ) - 1) := fun i => by
    have hd := pow_padicExp_sub_one_dvd hp (hq i)
    have hq_eq : ((Q i : ℚ) - 1) = ((((q i : ℤ) ^ e_p - 1 : ℤ)) : ℚ) := by
      dsimp only [Q, e_p]; push_cast; ring
    rw [hq_eq]; exact valGe_int_of_dvd hd
  have hdvd_Q : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (Q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (Q i : ℤ) ^ (v i)) := by
    have hpu : (∏ i : Fin (d + 1), (Q i : ℤ) ^ (u i)) =
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) ^ e_p := by
      dsimp only [Q]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    have hpv : (∏ i : Fin (d + 1), (Q i : ℤ) ^ (v i)) =
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) ^ e_p := by
      dsimp only [Q]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hpu, hpv]
    exact dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ e_p)
  have hlin_raw := linear_form_truncLog_valGe (p := p) S_log V hQ3 hdvd_Q
  have hlin_tilde : ValGe p ((min (V : ℤ) (2 * (S_log : ℤ))) - 2)
      (∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) := by
    have hdiv := valGe_div_padicExp hlin_raw
    have heq : (∑ i : Fin (d + 1), (b i : ℚ) * Lraw i) / (e_p : ℚ) =
        ∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by dsimp only [Ltilde]; ring
    rw [← heq]
    exact hdiv
  have hbd_ne_q : (b (Fin.last d) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbd_ne
  have halg : (∑ i : Fin (d + 1), (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) - α =
      (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) *
        ((∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) / (b (Fin.last d) : ℚ)) := by
    dsimp only [α]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    field_simp [hbd_ne_q]
    have hmul_sum1 : (∑ x : Fin d, (((lam x.castSucc : ℤ) - (lam0 x.castSucc : ℤ) : ℤ) : ℚ) *
          Ltilde x.castSucc) * (b (Fin.last d) : ℚ) =
        ∑ x : Fin d, (((lam x.castSucc : ℤ) - (lam0 x.castSucc : ℤ) : ℤ) : ℚ) *
          Ltilde x.castSucc * (b (Fin.last d) : ℚ) := Finset.sum_mul _ _ _
    have hmul_sum2 : (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) *
          (∑ x : Fin d, (b x.castSucc : ℚ) * Ltilde x.castSucc) =
        ∑ x : Fin d, (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) *
          ((b x.castSucc : ℚ) * Ltilde x.castSucc) := Finset.mul_sum _ _ _
    have hsub_sum :
        (∑ x : Fin d, (((lam x.castSucc : ℤ) - (lam0 x.castSucc : ℤ) : ℤ) : ℚ) *
          Ltilde x.castSucc * (b (Fin.last d) : ℚ)) -
        (∑ j : Fin d, ((η lam j - η lam0 j : ℤ) : ℚ) * Ltilde j.castSucc) =
        ∑ x : Fin d, (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) *
          ((b x.castSucc : ℚ) * Ltilde x.castSucc) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [η]; push_cast; ring
    linarith [hsub_sum, hmul_sum1, hmul_sum2]
  have hdiv_bd : ValGe p (2 * (S : ℤ) + 2)
      ((∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) / (b (Fin.last d) : ℚ)) := by
    have h1 := valGe_div_int (p := p) hbd_ne hlin_tilde
    refine valGe_mono ?_ h1
    have hV_z : 2 * (S_log : ℤ) ≤ (V : ℤ) := by exact_mod_cast hV
    rw [min_eq_right hV_z]
    have hSl : (S_log : ℤ) = (S : ℤ) + 2 + (r_bd : ℤ) := by dsimp only [S_log]; push_cast; ring
    have hr_eq : r_bd = padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) := rfl
    rw [hSl, hr_eq]
    omega
  have herr : ValGe p (2 * (S : ℤ) + 2)
      ((∑ i : Fin (d + 1), (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) - α) := by
    rw [halg]
    simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) _) hdiv_bd
  have hβα : ValGe p (2 * (S : ℤ) + 2) (β - α) := by
    have hrew : β - α =
        (β - ∑ i : Fin (d + 1), (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) +
        ((∑ i : Fin (d + 1), (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) - α) := by ring
    rw [hrew]
    have hβ_lin' : ValGe p (2 * (S : ℤ) + 2)
        (β - ∑ i : Fin (d + 1), (((lam i : ℤ) - (lam0 i : ℤ) : ℤ) : ℚ) * Ltilde i) := by
      refine valGe_mono ?_ hβ_lin
      have hsr : ((S + r_bd : ℕ) : ℤ) = (S : ℤ) + (r_bd : ℤ) := by push_cast; ring
      omega
    exact valGe_add hβ_lin' herr
  have hα3 : ValGe p 3 α := by
    have hα_eq : α = β - (β - α) := by ring
    rw [hα_eq]
    exact valGe_sub hβ3 (valGe_mono (by omega) hβα)
  exact ⟨hβα, hα3⟩

/-! ## 2. 절단 지수 다항식, 이항 이동 영점 정리, 3-단계 외삽-분할-리셋 엔진 -/

private lemma finset_sum_coeff_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.eval_add, ih]

/-- 절단 지수 다항식: `truncExpPoly S u v = ∑_{k=0}^{S-1} (1 / k!) * (u X + v)^k ∈ ℚ[X]`. -/
noncomputable def truncExpPoly (S : ℕ) (u v : ℚ) : ℚ[X] :=
  ∑ k ∈ Finset.range S,
    Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k

lemma truncExpPoly_coeff_eq_zero (S : ℕ) (u v : ℚ) {k : ℕ} (hk : S ≤ k) :
    (truncExpPoly S u v).coeff k = 0 := by
  dsimp only [truncExpPoly]
  rw [finset_sum_coeff_rat]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < S := Finset.mem_range.mp hj
  rw [Polynomial.coeff_C_mul]
  have hdeg : ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree < k := by
    have h1 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree
        ≤ j * (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ j * 1 := Nat.mul_le_mul_left j h1
      _ = j := mul_one j
      _ < k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

lemma truncExpPoly_eval (S : ℕ) (u v x : ℚ) :
    (truncExpPoly S u v).eval x = truncExp S (u * x + v) := by
  dsimp only [truncExpPoly, truncExp]
  rw [eval_finset_sum_rat]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]
  ring

lemma truncExpPoly_comp_shift_coeff (S : ℕ) (u v m : ℚ) {t : ℕ} (ht : t ≤ S) :
    ((truncExpPoly S u v).comp (Polynomial.X + Polynomial.C m)).coeff t =
      truncExp (S - t) (u * m + v) * (u ^ t / (t.factorial : ℚ)) := by
  dsimp only [truncExpPoly]
  rw [Polynomial.sum_comp, finset_sum_coeff_rat]
  have hterm : ∀ k : ℕ,
      ((Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
        (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
          (Polynomial.X + Polynomial.C m)).coeff t =
      if t ≤ k then
        ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ))
      else 0 := fun k => by
    have hcomp :
        (Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
            (Polynomial.X + Polynomial.C m) =
        Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
          (Polynomial.C u * Polynomial.X + Polynomial.C (u * m + v)) ^ k := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.X_comp]
      congr 2
      rw [mul_add, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]
    rw [hcomp, Polynomial.coeff_C_mul, add_pow, finset_sum_coeff_rat]
    have hsum_eq :
        ∑ r ∈ Finset.range (k + 1),
          ((Polynomial.C u * Polynomial.X) ^ r *
            Polynomial.C (u * m + v) ^ (k - r) * ((k.choose r : ℕ) : ℚ[X])).coeff t =
        if t ≤ k then
          u ^ t * (u * m + v) ^ (k - t) * (k.choose t : ℚ)
        else 0 := by
      split_ifs with htk
      · rw [Finset.sum_eq_single t]
        · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          have hrew : Polynomial.C (u ^ t) * Polynomial.X ^ t *
              Polynomial.C ((u * m + v) ^ (k - t)) * Polynomial.C (k.choose t : ℚ) =
              Polynomial.C (u ^ t * (u * m + v) ^ (k - t) * (k.choose t : ℚ)) *
                Polynomial.X ^ t := by
            simp only [map_mul]; ring
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro r _ hrt
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          have hrew : Polynomial.C (u ^ r) * Polynomial.X ^ r *
              Polynomial.C ((u * m + v) ^ (k - r)) * Polynomial.C (k.choose r : ℚ) =
              Polynomial.C (u ^ r * (u * m + v) ^ (k - r) * (k.choose r : ℚ)) *
                Polynomial.X ^ r := by
            simp only [map_mul]; ring
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrt.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · refine Finset.sum_eq_zero fun r hr => ?_
        have hrt : t ≠ r := by have := Finset.mem_range.mp hr; omega
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
        have hrew : Polynomial.C (u ^ r) * Polynomial.X ^ r *
            Polynomial.C ((u * m + v) ^ (k - r)) * Polynomial.C (k.choose r : ℚ) =
            Polynomial.C (u ^ r * (u * m + v) ^ (k - r) * (k.choose r : ℚ)) *
              Polynomial.X ^ r := by
          simp only [map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrt, mul_zero]
    rw [hsum_eq]
    split_ifs with htk
    · have hch : (k.choose t : ℚ) * (t.factorial : ℚ) * ((k - t).factorial : ℚ) =
          (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have ht_ne : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hkt_ne : ((k - t).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - t))
      field_simp [hk_ne, ht_ne, hkt_ne]
      linear_combination u ^ t * (u * m + v) ^ (k - t) * hch
    · rw [mul_zero]
  have h1 : ∑ k ∈ Finset.range S,
      ((Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
        (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
          (Polynomial.X + Polynomial.C m)).coeff t =
      ∑ k ∈ Finset.Ico t S,
        ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
    calc ∑ k ∈ Finset.range S, _
        = ∑ k ∈ Finset.range S, if t ≤ k then
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ))
          else 0 := Finset.sum_congr rfl fun k _ => hterm k
      _ = ∑ k ∈ (Finset.range S).filter (fun k => t ≤ k),
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
          rw [Finset.sum_filter]
      _ = ∑ k ∈ Finset.Ico t S,
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1]
  dsimp only [truncExp]
  rw [Finset.sum_mul]
  refine Finset.sum_nbij (fun k => k - t) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at heq; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨j + t, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
  · intro k _; rfl

/-- 소수 거듭제곱 단항식 `R_λ = ∏ i, q_i^{λ_i}`. -/
def monomProd {n : ℕ} (q : Fin n → ℕ) (lam : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, q i ^ (lam i)

/-- 비이동 `η` 좌표: `η_j(λ) = b_d * λ_j - b_j * λ_d`. -/
def etaCoord {d : ℕ} (b : Fin (d + 1) → ℤ) (lam : Fin (d + 1) → ℕ) (j : Fin d) : ℤ :=
  b (Fin.last d) * (lam j.castSucc : ℤ) - b j.castSucc * (lam (Fin.last d) : ℤ)

/-- 정수 보조함수 `Ψ_Int(P, z, τ) = ∑_{λ ∈ S_box} P(λ) * (∏_j η_j(λ)^{τ_j}) * R_λ^z`. -/
def PsiIntSE {d : ℕ} (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    (S_box : Finset (Fin (d + 1) → ℕ)) (P : (Fin (d + 1) → ℕ) → ℤ)
    (z : ℕ) (τ : Fin d → ℕ) : ℤ :=
  ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) * (monomProd q lam : ℤ) ^ z

/-- **보조정리 28B.6 (`psiInt_shift_zero`, 이항 이동 영점 보존)**:
모든 `|τ'| ≤ T`에 대해 `PsiIntSE q b S_box P z τ' = 0`이면,
임의의 상수 이동 `c : Fin d → ℤ`과 `|τ| + |σ| ≤ T`에 대해
`∑_{λ ∈ S_box} P(λ) * (∏_j η_j(λ)^{τ_j}) * (∏_j (η_j(λ) - c_j)^{σ_j}) * R_λ^z = 0`! -/
lemma psiInt_shift_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ} {z T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiIntSE q b S_box P z τ' = 0)
    (c : Fin d → ℤ) (τ σ : Fin d → ℕ)
    (hsum : (∑ j : Fin d, τ j) + (∑ j : Fin d, σ j) ≤ T) :
    ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
      (∏ j : Fin d, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z = 0 := by
  have hgen : ∀ (s : Finset (Fin d)) (τ : Fin d → ℕ),
      (∑ j : Fin d, τ j) + (∑ j ∈ s, σ j) ≤ T →
      ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
        (∏ j ∈ s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro τ hle
      simp only [Finset.sum_empty, add_zero] at hle
      simp only [Finset.prod_empty, mul_one]
      exact hzero τ hle
    | insert a s has ih =>
      intro τ hle
      rw [Finset.sum_insert has] at hle
      have hexp : ∀ lam : Fin (d + 1) → ℕ,
          P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (∏ j ∈ insert a s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z =
          ∑ r ∈ Finset.range (σ a + 1),
            ((σ a).choose r : ℤ) * (-c a) ^ (σ a - r) *
              (P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (Function.update τ a (τ a + r) j)) *
                (∏ j ∈ s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z) := fun lam => by
        rw [Finset.prod_insert has]
        have hbin : (etaCoord b lam a - c a) ^ (σ a) =
            ∑ r ∈ Finset.range (σ a + 1),
              (etaCoord b lam a) ^ r * (-c a) ^ (σ a - r) * ((σ a).choose r : ℤ) := by
          rw [sub_eq_add_neg, add_pow]
        rw [hbin]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, (etaCoord b lam j) ^ (Function.update τ a (τ a + r) j) =
            (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) * (etaCoord b lam a) ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              (etaCoord b lam j) ^ (Function.update τ a (τ a + r) j) =
              ∏ j ∈ Finset.univ.erase a, (etaCoord b lam j) ^ (τ j) :=
            Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
              (∏ j ∈ insert a s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z
          = ∑ lam ∈ S_box, ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-c a) ^ (σ a - r) *
                (P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (Function.update τ a (τ a + r) j)) *
                  (∏ j ∈ s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z) :=
            Finset.sum_congr rfl fun lam _ => hexp lam
        _ = ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-c a) ^ (σ a - r) *
                ∑ lam ∈ S_box, P lam *
                  (∏ j : Fin d, (etaCoord b lam j) ^ (Function.update τ a (τ a + r) j)) *
                  (∏ j ∈ s, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (σ a + 1), ((σ a).choose r : ℤ) * (-c a) ^ (σ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ σ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ a (τ a + r) j =
                (∑ j : Fin d, τ j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ a (τ a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ a (τ a + r)) (by omega)]
        _ = 0 := by simp
  exact hgen Finset.univ τ hsum

/-- **보조정리 28B.7 (`psiInt_lincomb_pow_zero`)**:
다항계수 없이 귀납법 15줄로 `(∑_j (η_j(λ) - c_j) * L_j)^t` 가중합이 `0 : ℚ`임을 증명! -/
lemma psiInt_lincomb_pow_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ} {z T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiIntSE q b S_box P z τ' = 0)
    (c : Fin d → ℤ) (L : Fin d → ℚ) (t : ℕ) (τ : Fin d → ℕ)
    (hle : (∑ j : Fin d, τ j) + t ≤ T) :
    ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
      (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ t *
        ((monomProd q lam : ℚ) ^ z) = 0 := by
  have hgen : ∀ (t : ℕ) (σ : Fin d → ℕ),
      (∑ j : Fin d, τ j) + (∑ j : Fin d, σ j) + t ≤ T →
      ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
        (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (σ j)) *
        (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ t *
          ((monomProd q lam : ℚ) ^ z) = 0 := by
    intro t
    induction t with
    | zero =>
      intro σ hle'
      simp only [pow_zero, mul_one]
      have hz_int := psiInt_shift_zero hzero c τ σ (by omega)
      have hz_q : ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
          (∏ j : Fin d, (etaCoord b lam j - c j) ^ (σ j)) * (monomProd q lam : ℤ) ^ z : ℤ) : ℚ) = 0 := by
        exact_mod_cast hz_int
      push_cast at hz_q ⊢
      exact hz_q
    | succ t ih =>
      intro σ hle'
      classical
      have hexp : ∀ lam : Fin (d + 1) → ℕ,
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (σ j)) *
            (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ (t + 1) *
              ((monomProd q lam : ℚ) ^ z) =
          ∑ a : Fin d, L a *
            ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
              (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (Function.update σ a (σ a + 1) j)) *
              (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ t *
                ((monomProd q lam : ℚ) ^ z)) := fun lam => by
        rw [pow_succ']
        have h1 : ∀ a : Fin d,
            ∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (Function.update σ a (σ a + 1) j) =
            (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (σ j)) *
              ((etaCoord b lam a - c a : ℤ) : ℚ) := fun a => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (Function.update σ a (σ a + 1) j) =
              ∏ j ∈ Finset.univ.erase a, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (σ j) :=
            Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_succ]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by rw [h1 a]; ring
      calc ∑ lam ∈ S_box, _
          = ∑ lam ∈ S_box, ∑ a : Fin d, L a *
              ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
                (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (Function.update σ a (σ a + 1) j)) *
                (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ t *
                  ((monomProd q lam : ℚ) ^ z)) :=
            Finset.sum_congr rfl fun lam _ => hexp lam
        _ = ∑ a : Fin d, L a *
              ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
                (∏ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) ^ (Function.update σ a (σ a + 1) j)) *
                (∑ j : Fin d, ((etaCoord b lam j - c j : ℤ) : ℚ) * L j) ^ t *
                  ((monomProd q lam : ℚ) ^ z) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ a : Fin d, L a * 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hsum_upd : ∑ j : Fin d, Function.update σ a (σ a + 1) j =
                (∑ j : Fin d, σ j) + 1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update σ a (σ a + 1) j =
                  ∑ j ∈ Finset.univ.erase a, σ j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update σ a (σ a + 1)) (by omega)]
        _ = 0 := by simp
  simpa only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Finset.sum_const_zero,
    add_zero] using hgen t 0 (by simpa using hle)

/-- **정리 28B.8 (`truncExpPoly_aux_eval_valGe`, 3-단계 통합 $p$-진 Hermite 외삽 정리)**:
단일 정리로 Phase 1 (정수 배가, `a = 1, c0 = 0`), Phase 2 (`ℓ`-분할, `a = 1, c0 = 0`),
Phase 3 (연속노드 리셋, `a = ℓ, c0 = 1`) 모두를 처리한다!
코셋 상자 `S_box`의 모든 `λ`가 `R_λ ≡ R_{λ_0} (mod p^3)`를 만족하고,
`∀ m < h, ∀ |τ'| ≤ |τ| + Δ - 1, PsiIntSE q b S_box P (a * m + c0) τ' = 0`이면,
`S = h * Δ` (`S ≥ 2`)에 대해 임의의 정수 `x : ℤ`에서:
`ValGe p (2*S - Δ*h - Δ*Nat.log p h) (∑_{λ ∈ S_box} P(λ) * (∏_j η_j(λ)^{τ_j}) * truncExp S ((a*x + c0)*α_λ))`! -/
theorem truncExpPoly_aux_eval_valGe {p d h Δ V : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (hΔ : 1 ≤ Δ) (hS2 : 2 ≤ h * Δ)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (h * Δ + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    (lam0 : Fin (d + 1) → ℕ)
    (hcoset : ∀ lam ∈ S_box, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ)))
    (a c0 : ℕ) (τ : Fin d → ℕ)
    (hzero : ∀ (m : Fin h) (τ' : Fin d → ℕ),
      (∑ j : Fin d, τ' j) ≤ (∑ j : Fin d, τ j) + Δ - 1 →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P (a * m.val + c0) τ' = 0) :
    let S : ℕ := h * Δ
    let e_p := padicExp p
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let r_bd : ℕ := padicValInt p (b (Fin.last d))
    let S_log : ℕ := S + 2 + r_bd
    let Ltilde : Fin (d + 1) → ℚ := fun i =>
      truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
    let α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
      (1 / (b (Fin.last d) : ℚ)) *
        ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
    ∀ x : ℤ,
      ValGe p (2 * (S : ℤ) - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ))
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp S (((a : ℚ) * (x : ℚ) + (c0 : ℚ)) * α lam)) := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  set e_p : ℕ := padicExp p
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 + r_bd
  set Ltilde : Fin (d + 1) → ℚ := fun i =>
    truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    (1 / (b (Fin.last d) : ℚ)) *
      ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    truncLog S_log ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1)
  have hR0_ndvd : ¬ p ∣ monomProd q lam0 := by
    have hcop : Nat.Coprime p (monomProd q lam0) :=
      Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hcop
  have hR0_ne : (monomProd q lam0 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => hR0_ndvd (h ▸ dvd_zero p))
  -- 보조 다항식 Q(X) ∈ ℚ[X] 구성
  let Q : ℚ[X] := ∑ lam ∈ S_box,
    Polynomial.C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j))) *
      truncExpPoly S ((a : ℚ) * α lam) ((c0 : ℚ) * α lam)
  -- 1) 차수 < h * Δ = S
  have hdeg : ∀ k ≥ h * Δ, Q.coeff k = 0 := fun k hk => by
    dsimp only [Q]
    rw [finset_sum_coeff_rat]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [Polynomial.coeff_C_mul, truncExpPoly_coeff_eq_zero S _ _ hk, mul_zero]
  -- 2) 각 노드 m : Fin h, t < Δ 에서 Taylor 계수의 ValGe p (2*S)
  have htaylor : ∀ (m : Fin h) (t : ℕ), t < Δ →
      ValGe p (2 * (S : ℤ)) ((Q.comp (Polynomial.X + Polynomial.C (m.val : ℚ))).coeff t) := by
    intro m t ht
    have ht_le_S : t ≤ S := by
      have : Δ ≤ h * Δ := Nat.le_mul_of_pos_left Δ (by omega)
      omega
    have hSt_pos : 1 ≤ S - t := by
      have : Δ ≤ h * Δ := Nat.le_mul_of_pos_left Δ (by omega)
      omega
    set z : ℕ := a * m.val + c0
    have hcoeff_eq :
        (Q.comp (Polynomial.X + Polynomial.C (m.val : ℚ))).coeff t =
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp (S - t) ((z : ℚ) * α lam) * (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) := by
      dsimp only [Q]
      rw [Polynomial.sum_comp, finset_sum_coeff_rat]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.coeff_C_mul,
          truncExpPoly_comp_shift_coeff S _ _ _ ht_le_S]
      have hz_eq : (a : ℚ) * α lam * (m.val : ℚ) + (c0 : ℚ) * α lam = (z : ℚ) * α lam := by
        dsimp only [z]; push_cast; ring
      rw [hz_eq]; ring
    rw [hcoeff_eq]
    -- 주항(main term) = ∑ P(λ) (∏ η^{τ}) (R_λ / R_0)^z * ((a * α_λ)^t / t!) = 0!
    have hmain0 :
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z *
          (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) = 0 := by
      have hfactor :
          ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z *
            (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) =
          ((a : ℚ) ^ t / ((monomProd q lam0 : ℚ) ^ z * (b (Fin.last d) : ℚ) ^ t * (t.factorial : ℚ))) *
            ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
              (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc) ^ t *
                ((monomProd q lam : ℚ) ^ z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        dsimp only [α]
        rw [div_pow, mul_pow, mul_pow, one_div, inv_pow]
        ring
      rw [hfactor]
      have hz0 := psiInt_lincomb_pow_zero (hzero m) (etaCoord b lam0)
        (fun j => Ltilde j.castSucc) t τ (by omega)
      rw [hz0, mul_zero]
    -- 따라서 계수 = 오차항 합!
    have herr_eq :
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp (S - t) ((z : ℚ) * α lam) * (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) =
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          (truncExp (S - t) ((z : ℚ) * α lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z) *
          (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) := by
      have hsub : ∀ lam ∈ S_box,
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            (truncExp (S - t) ((z : ℚ) * α lam) -
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z) *
            (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) =
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            truncExp (S - t) ((z : ℚ) * α lam) * (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) -
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z *
            (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) := fun _ _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, hmain0, sub_zero]
    rw [herr_eq]
    refine valGe_sum fun lam hlam => ?_
    -- 각 lam 에 대해 coset_alpha_congr 적용
    have hcos_lam : ((p : ℤ) ^ 3) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i)) -
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam0 i))) := by
      have h := hcoset lam hlam
      dsimp only [monomProd] at h; push_cast at h; exact h
    have ⟨hβα, hα3⟩ := coset_alpha_congr (p := p) (S := S) (V := V) (by omega)
      hq hbd_ne hdvd hV lam lam0 hcos_lam
    change ValGe p (2 * (S : ℤ) + 2) (β lam - α lam) at hβα
    change ValGe p 3 (α lam) at hα3
    have hγ3 : ValGe p 3 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1) := by
      have hγ_eq : (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1 =
          (((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ) : ℤ) : ℚ) / (monomProd q lam0 : ℚ) := by
        field_simp [hR0_ne]; push_cast; ring
      rw [hγ_eq]
      exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd (hcoset lam hlam)) hR0_ndvd
    have hβ3 : ValGe p 3 (β lam) := valGe_truncLog hγ3 S_log
    -- 1) ValGe p (2*(S - t)) (truncExp (S - t) (z * α lam) - (R_lam / R_0)^z)
    have hdiff_exp : ValGe p (2 * ((S - t : ℕ) : ℤ))
        (truncExp (S - t) ((z : ℚ) * α lam) -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z) := by
      have hzα3 : ValGe p 3 ((z : ℚ) * α lam) := by
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) z) hα3
      have hzβ3 : ValGe p 3 ((z : ℚ) * β lam) := by
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) z) hβ3
      have h1 : ValGe p (2 * (S : ℤ) + 2)
          (truncExp (S - t) ((z : ℚ) * α lam) - truncExp (S - t) ((z : ℚ) * β lam)) := by
        refine truncExp_sub_valGe (S - t) hzα3 hzβ3 ?_
        have hrew : (z : ℚ) * α lam - (z : ℚ) * β lam = (z : ℚ) * (-(β lam - α lam)) := by ring
        rw [hrew]
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) z) (valGe_neg hβα)
      have h2 : ValGe p (2 * ((S - t : ℕ) : ℤ))
          (truncExp (S - t) ((z : ℚ) * β lam) - truncExp (S - t) (β lam) ^ z) := by
        convert valGe_neg (truncExp_pow_valGe (S - t) hβ3 z) using 1; ring
      have h3_base : ValGe p (2 * ((S - t : ℕ) : ℤ))
          (truncExp (S - t) (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by
        have h := truncExp_truncLog_le_valGe (p := p) hSt_pos (by omega : S - t ≤ S_log) hγ3
        convert h using 1; ring
      have h3 : ValGe p (2 * ((S - t : ℕ) : ℤ))
          (truncExp (S - t) (β lam) ^ z - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z) := by
        have hfac : truncExp (S - t) (β lam) ^ z -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z =
            (truncExp (S - t) (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) *
              ∑ j ∈ Finset.range z,
                truncExp (S - t) (β lam) ^ j *
                  ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (z - 1 - j) := by
          have := geom_sum₂_mul (truncExp (S - t) (β lam))
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) z; linarith
        rw [hfac]
        have hRrat0 : ValGe p 0 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) :=
          valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) (monomProd q lam)) hR0_ndvd
        have hsum0 : ValGe p 0
            (∑ j ∈ Finset.range z, truncExp (S - t) (β lam) ^ j *
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (z - 1 - j)) :=
          valGe_sum fun j _ => by
            have hp1 : ValGe p 0 (truncExp (S - t) (β lam) ^ j) := by
              have := valGe_pow (valGe_truncExp hβ3 (S - t)) j; simpa using this
            have hp2 : ValGe p 0 (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (z - 1 - j)) := by
              have := valGe_pow hRrat0 (z - 1 - j); simpa using this
            simpa only [zero_add] using valGe_mul hp1 hp2
        simpa only [add_zero] using valGe_mul h3_base hsum0
      have hrew : truncExp (S - t) ((z : ℚ) * α lam) -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z =
          (truncExp (S - t) ((z : ℚ) * α lam) - truncExp (S - t) ((z : ℚ) * β lam)) +
          (truncExp (S - t) ((z : ℚ) * β lam) - truncExp (S - t) (β lam) ^ z) +
          (truncExp (S - t) (β lam) ^ z - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ z) := by
        ring
      rw [hrew]
      refine valGe_add (valGe_add (valGe_mono ?_ h1) h2) h3
      omega
    -- 2) ValGe p (2 * t) (((a : ℚ) * α lam) ^ t / t!)
    have hpow_fac : ValGe p (2 * (t : ℤ)) (((a : ℚ) * α lam) ^ t / (t.factorial : ℚ)) := by
      have haα3 : ValGe p 3 ((a : ℚ) * α lam) := by
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) a) hα3
      exact valGe_pow_div_factorial haα3 t
    -- 3) 계수 P(λ) * ∏ η_j(λ)^{τ_j} 는 정수 ⇒ ValGe p 0
    have hcoeff0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j))) := by
      have hprod0 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) := by
        have h := valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ (τ j)) (g := fun _ => (0 : ℤ))
          (fun j _ => by
            have := valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j)
            simpa using this)
        simpa using h
      simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) (P lam)) hprod0
    have hmul_all := valGe_mul (valGe_mul hcoeff0 hdiff_exp) hpow_fac
    refine valGe_mono ?_ hmul_all
    have hSt_z : ((S - t : ℕ) : ℤ) = (S : ℤ) - (t : ℤ) := by omega
    omega
  -- 3) padic_hermite_poly_valGe 적용!
  dsimp only
  intro x
  have heval := padic_hermite_poly_valGe (p := p) (h := h) (Δ := Δ) hh hΔ hdeg htaylor x
  have hQ_eval : Q.eval (x : ℚ) =
      ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
        truncExp S (((a : ℚ) * (x : ℚ) + (c0 : ℚ)) * α lam) := by
    dsimp only [Q]
    rw [eval_finset_sum_rat]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, truncExpPoly_eval]
    congr 2; ring
  rwa [hQ_eval] at heval

/-- 보조: `a ∣ b`이고 `b ≠ 0`이면 `a ≤ |b|`. -/
private lemma int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  have hd_abs : a ∣ |b| := by
    rcases le_or_gt 0 b with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_neg h]; exact dvd_neg.mpr hd
  exact Int.le_of_dvd (abs_pos.mpr hb) hd_abs

/-- 보조: `h ≥ 16`, `p ≥ 2`이면 `2 * (h * Δ) - Δ * h - Δ * Nat.log p h ≥ ((h * Δ / 2 : ℕ) : ℤ)`. -/
private lemma half_h_delta_le {p h Δ : ℕ} (hp : 2 ≤ p) (hh : 16 ≤ h) :
    ((h * Δ / 2 : ℕ) : ℤ) ≤ 2 * ((h * Δ : ℕ) : ℤ) - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ) := by
  have hlog := four_mul_log_le hp hh
  have h1 : 4 * (Δ * Nat.log p h) ≤ h * Δ := by nlinarith
  have h2 : h * Δ / 2 + Δ * Nat.log p h ≤ h * Δ := by omega
  have h3 : ((h * Δ : ℕ) : ℤ) = (Δ : ℤ) * (h : ℤ) := by push_cast; ring
  have h4 : ((Δ * Nat.log p h : ℕ) : ℤ) = (Δ : ℤ) * (Nat.log p h : ℤ) := by push_cast; ring
  omega

/-- 보조: 정수 선형합 `x`에 대해 `truncExp S (z * α_λ)`를 `(R_λ / R_0)^m`으로 치환하고 `R_0^m`을 곱하면
`p^M ∣ PsiIntSE q b S_box P m τ`! -/
private lemma dvd_psiInt_of_truncExp_proxy {p d S V M : ℕ} [Fact p.Prime]
    (hS2 : 2 ≤ S) (hMS : M ≤ 2 * S)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (S + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    (lam0 : Fin (d + 1) → ℕ)
    (hcoset : ∀ lam ∈ S_box, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ)))
    (τ : Fin d → ℕ) (z_int : ℤ) (m : ℕ)
    (hproxy : ((p : ℤ) ^ (2 * S)) ∣ (z_int - (m : ℤ)))
    (heval :
      let e_p := padicExp p
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log : ℕ := S + 2 + padicValInt p (b (Fin.last d))
      let Ltilde : Fin (d + 1) → ℚ := fun i =>
        truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
      let α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
        (1 / (b (Fin.last d) : ℚ)) *
          ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
      ValGe p (M : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp S ((z_int : ℚ) * α lam))) :
    ((p : ℤ) ^ M) ∣ PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ := by
  have hp : p.Prime := Fact.out
  set e_p : ℕ := padicExp p
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 + r_bd
  set Ltilde : Fin (d + 1) → ℚ := fun i =>
    truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    (1 / (b (Fin.last d) : ℚ)) *
      ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    truncLog S_log ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1)
  have hR0_ndvd : ¬ p ∣ monomProd q lam0 := by
    have hcop : Nat.Coprime p (monomProd q lam0) :=
      Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hcop
  have hR0_ne : (monomProd q lam0 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => hR0_ndvd (h ▸ dvd_zero p))
  -- 각 lam 에서 truncExp S (z_int * α lam) - (R_lam / R_0)^m 은 ValGe p (2*S)
  have hdiff_sum : ValGe p (2 * (S : ℤ))
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
        (truncExp S ((z_int : ℚ) * α lam) -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m)) := by
    refine valGe_sum fun lam hlam => ?_
    have hcos_lam : ((p : ℤ) ^ 3) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i)) -
        (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam0 i))) := by
      have h := hcoset lam hlam
      dsimp only [monomProd] at h; push_cast at h; exact h
    have ⟨hβα, hα3⟩ := coset_alpha_congr (p := p) (S := S) (V := V) (by omega)
      hq hbd_ne hdvd hV lam lam0 hcos_lam
    change ValGe p (2 * (S : ℤ) + 2) (β lam - α lam) at hβα
    change ValGe p 3 (α lam) at hα3
    have hγ3 : ValGe p 3 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1) := by
      have hγ_eq : (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1 =
          (((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ) : ℤ) : ℚ) / (monomProd q lam0 : ℚ) := by
        field_simp [hR0_ne]; push_cast; ring
      rw [hγ_eq]
      exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd (hcoset lam hlam)) hR0_ndvd
    have hβ3 : ValGe p 3 (β lam) := valGe_truncLog hγ3 S_log
    have hza3 : ValGe p 3 ((z_int : ℚ) * α lam) := by
      simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) z_int) hα3
    have hma3 : ValGe p 3 ((m : ℚ) * α lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) hα3
    have hmb3 : ValGe p 3 ((m : ℚ) * β lam) := by
      simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) hβ3
    have h0 : ValGe p (2 * (S : ℤ))
        (truncExp S ((z_int : ℚ) * α lam) - truncExp S ((m : ℚ) * α lam)) := by
      refine truncExp_sub_valGe S hza3 hma3 ?_
      have hrew : (z_int : ℚ) * α lam - (m : ℚ) * α lam =
          (((z_int - (m : ℤ) : ℤ) : ℚ)) * α lam := by push_cast; ring
      rw [hrew]
      have hzm : ValGe p (2 * (S : ℤ)) (((z_int - (m : ℤ) : ℤ) : ℚ)) := by
        have := valGe_int_of_dvd (p := p) hproxy
        exact valGe_mono (by push_cast; omega) this
      exact valGe_mono (by omega) (valGe_mul hzm hα3)
    have h1 : ValGe p (2 * (S : ℤ))
        (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) := by
      refine truncExp_sub_valGe S hma3 hmb3 ?_
      have hrew : (m : ℚ) * α lam - (m : ℚ) * β lam = (m : ℚ) * (-(β lam - α lam)) := by ring
      rw [hrew]
      exact valGe_mono (by omega) (valGe_mul (valGe_nat_zero (p := p) m) (valGe_neg hβα))
    have h2 : ValGe p (2 * (S : ℤ))
        (truncExp S ((m : ℚ) * β lam) - truncExp S (β lam) ^ m) := by
      convert valGe_neg (truncExp_pow_valGe S hβ3 m) using 1; ring
    have h3 : ValGe p (2 * (S : ℤ))
        (truncExp S (β lam) ^ m - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
      have h3_base : ValGe p (2 * (S : ℤ))
          (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by
        have h := truncExp_truncLog_le_valGe (p := p) (by omega : 1 ≤ S) (by omega : S ≤ S_log) hγ3
        convert h using 1; ring
      have hfac : truncExp S (β lam) ^ m -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m =
          (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) *
            ∑ j ∈ Finset.range m, truncExp S (β lam) ^ j *
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j) := by
        have := geom_sum₂_mul (truncExp S (β lam))
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) m; linarith
      rw [hfac]
      have hRrat0 : ValGe p 0 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) :=
        valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) (monomProd q lam)) hR0_ndvd
      have hsum0 : ValGe p 0
          (∑ j ∈ Finset.range m, truncExp S (β lam) ^ j *
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j)) :=
        valGe_sum fun j _ => by
          have hp1 : ValGe p 0 (truncExp S (β lam) ^ j) := by
            have := valGe_pow (valGe_truncExp hβ3 S) j; simpa using this
          have hp2 : ValGe p 0 (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j)) := by
            have := valGe_pow hRrat0 (m - 1 - j); simpa using this
          simpa only [zero_add] using valGe_mul hp1 hp2
      simpa only [add_zero] using valGe_mul h3_base hsum0
    have htot : ValGe p (2 * (S : ℤ))
        (truncExp S ((z_int : ℚ) * α lam) -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
      have hrew : truncExp S ((z_int : ℚ) * α lam) -
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m =
          (truncExp S ((z_int : ℚ) * α lam) - truncExp S ((m : ℚ) * α lam)) +
          (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) +
          (truncExp S ((m : ℚ) * β lam) - truncExp S (β lam) ^ m) +
          (truncExp S (β lam) ^ m - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
        ring
      rw [hrew]; exact valGe_add (valGe_add (valGe_add h0 h1) h2) h3
    have hcoeff0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j))) := by
      have hprod0 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) := by
        have h := valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ (τ j)) (g := fun _ => (0 : ℤ))
          (fun j _ => by
            have := valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j)
            simpa using this)
        simpa using h
      simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) (P lam)) hprod0
    simpa only [zero_add] using valGe_mul hcoeff0 htot
  -- 따라서 ∑ P (∏ η^τ) (R_lam / R_0)^m 은 ValGe p M!
  have hrat_val : ValGe p (M : ℤ)
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
        ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
    have hrew :
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m =
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp S ((z_int : ℚ) * α lam)) -
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          (truncExp S ((z_int : ℚ) * α lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => by ring
    rw [hrew]
    exact valGe_sub heval (valGe_mono (by omega) hdiff_sum)
  -- R_0^m 을 곱하면 PsiIntSE!
  have hmul_R0 : ValGe p (M : ℤ) ((PsiIntSE q b S_box P m τ : ℤ) : ℚ) := by
    have hR0m0 : ValGe p 0 ((monomProd q lam0 : ℚ) ^ m) := by
      have := valGe_pow (valGe_nat_zero (p := p) (monomProd q lam0)) m; simpa using this
    have hmul := valGe_mul hrat_val hR0m0
    have heq : (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
        ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) * (monomProd q lam0 : ℚ) ^ m =
        ((PsiIntSE q b S_box P m τ : ℤ) : ℚ) := by
      dsimp only [PsiIntSE]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [div_pow]; field_simp [pow_ne_zero m hR0_ne]
    rw [heq, add_zero] at hmul
    exact hmul
  exact dvd_int_of_valGe hmul_R0

/-- **정리 28B.9 (`phase1_double_step`, Phase 1 정수 배가 외삽)**:
`h ≥ 16`, `Δ ≥ 1`, 모든 `m < h`, `|τ'| ≤ T`에서 `PsiIntSE(P, m, τ') = 0`이고,
모든 `m < 2*h`, `|τ| ≤ T - Δ`에서 `|PsiIntSE(P, m, τ)| < p^(h * Δ / 2)`이면,
모든 `m < 2*h`, `|τ| ≤ T - Δ`에서 `PsiIntSE(P, m, τ) = 0`! -/
theorem phase1_double_step {p d h Δ T V : ℕ} [Fact p.Prime]
    (hh : 16 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (h * Δ + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    (lam0 : Fin (d + 1) → ℕ)
    (hcoset : ∀ lam ∈ S_box, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ' = 0)
    (harch : ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ| : ℝ) < (p : ℝ) ^ (h * Δ / 2)) :
    ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ = 0 := by
  have hp : p.Prime := Fact.out
  intro m hm τ hτ
  have hS2 : 2 ≤ h * Δ := by nlinarith
  have hMle := half_h_delta_le (p := p) (h := h) (Δ := Δ) hp.two_le hh
  have heval_all := truncExpPoly_aux_eval_valGe (p := p) (h := h) (Δ := Δ) (V := V)
    (by omega) hΔ hS2 hq hbd_ne hdvd hV lam0 hcoset 1 0 τ
    (fun m' τ' hτ' => by
      have : 1 * m'.val + 0 = m'.val := by omega
      rw [this]; exact hzero m'.val m'.isLt τ' (by omega))
  have heval_m := valGe_mono hMle (heval_all (m : ℤ))
  have heval_m' :
      let e_p := padicExp p
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log : ℕ := h * Δ + 2 + padicValInt p (b (Fin.last d))
      let Ltilde : Fin (d + 1) → ℚ := fun i =>
        truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
      let α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
        (1 / (b (Fin.last d) : ℚ)) *
          ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
      ValGe p ((h * Δ / 2 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp (h * Δ) (((m : ℤ) : ℚ) * α lam)) := by
    dsimp only at heval_m ⊢
    simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] using heval_m
  have hdvd_psi := dvd_psiInt_of_truncExp_proxy (p := p) (S := h * Δ) (V := V) (M := h * Δ / 2)
    hS2 (by omega) hq hbd_ne hdvd hV lam0 hcoset τ (m : ℤ) m (by simp) heval_m'
  by_contra hne
  have hle_z : (p : ℤ) ^ (h * Δ / 2) ≤ |PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ| :=
    int_le_abs_of_dvd hne hdvd_psi
  have hle_r : (p : ℝ) ^ (h * Δ / 2) ≤
      (|PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ| : ℝ) := by
    exact_mod_cast hle_z
  linarith [harch m hm τ hτ]

/-- **정리 28B.10 (`phase3_reset_step`, Phase 3 1-단계 연속노드 리셋)**:
`ℓ` 소수 (`ℓ ∤ p`), `h ≥ 16`, `Δ ≥ 1`, 모든 `m < h`, `|τ'| ≤ T`에서 `PsiIntSE(P, ℓ * m + 1, τ') = 0`이고,
모든 `m' < h`, `|τ| ≤ T - Δ`에서 `|PsiIntSE(P, m', τ)| < p^(h * Δ / 2)`이면,
모든 `m' < h`, `|τ| ≤ T - Δ`에서 `PsiIntSE(P, m', τ) = 0`! -/
theorem phase3_reset_step {p ℓ d h Δ T V : ℕ} [Fact p.Prime]
    (hℓ : ℓ.Prime) (hndvd_p : ¬ ℓ ∣ p)
    (hh : 16 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (h * Δ + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    (lam0 : Fin (d + 1) → ℕ)
    (hcoset : ∀ lam ∈ S_box, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P (ℓ * m + 1) τ' = 0)
    (harch : ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m' τ| : ℝ) < (p : ℝ) ^ (h * Δ / 2)) :
    ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m' τ = 0 := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith
  -- gcd(ℓ, p^(2*S)) = 1 ⇒ ∃ d_ℓ : ℤ, p^(2*S) ∣ (ℓ * d_ℓ - 1)
  have hcop : Nat.Coprime ℓ (p ^ (2 * S)) :=
    (hℓ.coprime_iff_not_dvd.mpr hndvd_p).pow_right (2 * S)
  have hbez := Nat.gcd_eq_gcd_ab ℓ (p ^ (2 * S))
  rw [hcop.gcd_eq_one] at hbez
  set d_ℓ : ℤ := Nat.gcdA ℓ (p ^ (2 * S))
  have hdell : ((p : ℤ) ^ (2 * S)) ∣ ((ℓ : ℤ) * d_ℓ - 1) := by
    refine ⟨-Nat.gcdB ℓ (p ^ (2 * S)), ?_⟩
    have hbez' : (1 : ℤ) = (ℓ : ℤ) * d_ℓ + (p : ℤ) ^ (2 * S) * Nat.gcdB ℓ (p ^ (2 * S)) := by
      exact_mod_cast hbez
    linarith
  intro m' hm' τ hτ
  have hMle := half_h_delta_le (p := p) (h := h) (Δ := Δ) hp.two_le hh
  have heval_all := truncExpPoly_aux_eval_valGe (p := p) (h := h) (Δ := Δ) (V := V)
    (by omega) hΔ hS2 hq hbd_ne hdvd hV lam0 hcoset ℓ 1 τ
    (fun m τ' hτ' => hzero m.val m.isLt τ' (by omega))
  set w0 : ℤ := d_ℓ * ((m' : ℤ) - 1)
  have heval_w := valGe_mono hMle (heval_all w0)
  have hproxy : ((p : ℤ) ^ (2 * S)) ∣ ((ℓ : ℤ) * w0 + 1 - (m' : ℤ)) := by
    have hrew : (ℓ : ℤ) * w0 + 1 - (m' : ℤ) = ((ℓ : ℤ) * d_ℓ - 1) * ((m' : ℤ) - 1) := by
      dsimp only [w0]; ring
    rw [hrew]; exact dvd_mul_of_dvd_left hdell _
  have heval_w' :
      let e_p := padicExp p
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log : ℕ := S + 2 + padicValInt p (b (Fin.last d))
      let Ltilde : Fin (d + 1) → ℚ := fun i =>
        truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
      let α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
        (1 / (b (Fin.last d) : ℚ)) *
          ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
      ValGe p ((S / 2 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp S ((((ℓ : ℤ) * w0 + 1 : ℤ) : ℚ) * α lam)) := by
    dsimp only at heval_w ⊢
    convert heval_w using 1
    refine Finset.sum_congr rfl fun lam _ => by congr 2; push_cast; ring
  have hdvd_psi := dvd_psiInt_of_truncExp_proxy (p := p) (S := S) (V := V) (M := S / 2)
    hS2 (by omega) hq hbd_ne hdvd hV lam0 hcoset τ ((ℓ : ℤ) * w0 + 1) m' hproxy heval_w'
  by_contra hne
  have hle_z : (p : ℤ) ^ (S / 2) ≤ |PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m' τ| :=
    int_le_abs_of_dvd hne hdvd_psi
  have hle_r : (p : ℝ) ^ (S / 2) ≤
      (|PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m' τ| : ℝ) := by
    exact_mod_cast hle_z
  linarith [harch m' hm' τ hτ]

/-- 보조: `x = 1 + e` (`ValGe p 1 e`)이면 `x ≠ 0`, `ValGe p 0 x`, `ValGe p 0 x⁻¹`이다. -/
private lemma valGe_unit_of_one_add {p : ℕ} [Fact p.Prime] {e : ℚ} (he : ValGe p 1 e) :
    (1 : ℚ) + e ≠ 0 ∧ ValGe p 0 ((1 : ℚ) + e) ∧ ValGe p 0 (((1 : ℚ) + e)⁻¹) := by
  obtain ⟨hne, hv⟩ := padicValRat_one_add_of_valGe_one he
  refine ⟨hne, Or.inr (by omega), Or.inr ?_⟩
  rw [padicValRat.inv, hv]; omega

/-- 보조: `S ≥ 1`, `ValGe p 3 a`이면 `truncExp S a - 1`은 `ValGe p 1`이다. -/
private lemma valGe_truncExp_sub_one {p : ℕ} [Fact p.Prime] {S : ℕ} (hS : 1 ≤ S)
    {a : ℚ} (ha : ValGe p 3 a) : ValGe p 1 (truncExp S a - 1) := by
  have hsplit : truncExp S a - 1 = ∑ k ∈ Finset.Ico 1 S, a ^ k / (k.factorial : ℚ) := by
    dsimp only [truncExp]
    have h0 : Finset.range S = insert 0 (Finset.Ico 1 S) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  exact valGe_mono (by omega) (valGe_pow_div_factorial ha k)

/-- 보조: 두 자연수 `a, b`에 대해 `p ∤ a`, `p ∤ b`이면 `a / b`는 `p`-진 단위원! -/
private lemma valGe_unit_of_nat_div {p a b : ℕ} [Fact p.Prime] (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ((a : ℚ) / (b : ℚ)) ≠ 0 ∧
      ValGe p 0 ((a : ℚ) / (b : ℚ)) ∧ ValGe p 0 (((a : ℚ) / (b : ℚ))⁻¹) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero p)
  have hb0 : b ≠ 0 := fun h => hb (h ▸ dvd_zero p)
  refine ⟨div_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0),
    valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) a) hb, ?_⟩
  rw [inv_div]
  exact valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) b) ha

/-- 보조: `∏ i, x_i^ℓ - ∏ i, y_i^ℓ`이 `m`의 배수 (`∀ i, m ∣ x_i^ℓ - y_i`일 때). -/
private lemma dvd_prod_pow_sub_prod {n ℓ : ℕ} {m : ℤ} {x y : Fin n → ℤ} (e : Fin n → ℕ)
    (hxy : ∀ i : Fin n, m ∣ (x i ^ ℓ - y i)) :
    m ∣ ((∏ i : Fin n, x i ^ (e i)) ^ ℓ - ∏ i : Fin n, y i ^ (e i)) := by
  have h1 : ∀ s : Finset (Fin n),
      m ∣ (∏ i ∈ s, (x i ^ ℓ) ^ (e i) - ∏ i ∈ s, y i ^ (e i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      have hrew : (x a ^ ℓ) ^ (e a) * ∏ i ∈ s, (x i ^ ℓ) ^ (e i) -
          y a ^ (e a) * ∏ i ∈ s, y i ^ (e i) =
          ((x a ^ ℓ) ^ (e a) - y a ^ (e a)) * ∏ i ∈ s, (x i ^ ℓ) ^ (e i) +
          y a ^ (e a) * (∏ i ∈ s, (x i ^ ℓ) ^ (e i) - ∏ i ∈ s, y i ^ (e i)) := by ring
      rw [hrew]
      refine dvd_add ?_ (dvd_mul_of_dvd_right ih _)
      exact dvd_mul_of_dvd_left (dvd_trans (hxy a) (sub_dvd_pow_sub_pow _ _ (e a))) _
  have hprod : (∏ i : Fin n, x i ^ (e i)) ^ ℓ = ∏ i : Fin n, (x i ^ ℓ) ^ (e i) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hprod]
  exact h1 Finset.univ

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- 보조: `radEigenval q c a`의 복소 절대값은 원래 상자 `S_box`의 실수 가중합 `U_arch` 이하! -/
private lemma radEigenval_le_sum_box {ℓ d : ℕ} (hℓ : ℓ.Prime)
    {q : Fin (d + 1) → ℕ} (hq_pos : ∀ i, 0 < q i)
    (b : Fin (d + 1) → ℤ) (S_box : Finset (Fin (d + 1) → ℕ))
    (P : (Fin (d + 1) → ℕ) → ℤ) (m : ℕ) (τ : Fin d → ℕ) :
    let S_slice : RadIdx (d + 1) ℓ → Finset (Fin (d + 1) → ℕ) := fun ε =>
      (S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val)).image (fun lam i => lam i / ℓ)
    let P_slice : RadIdx (d + 1) ℓ → (Fin (d + 1) → ℕ) → ℤ := fun ε μ =>
      P (fun i => ℓ * μ i + (ε i).val)
    let c : RadIdx (d + 1) ℓ → ℤ := fun ε =>
      (∑ μ ∈ S_slice ε, P_slice ε μ *
        (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
        (monomProd q μ : ℤ) ^ (ℓ * m + 1)) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m
    ∀ a : RadIdx (d + 1) ℓ,
      ‖radEigenval q c a‖ ≤
        ∑ lam ∈ S_box, (|P lam| : ℝ) *
          (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)) := by
  classical
  dsimp only
  let S_slice : RadIdx (d + 1) ℓ → Finset (Fin (d + 1) → ℕ) := fun ε =>
    (S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val)).image (fun lam i => lam i / ℓ)
  let P_slice : RadIdx (d + 1) ℓ → (Fin (d + 1) → ℕ) → ℤ := fun ε μ =>
    P (fun i => ℓ * μ i + (ε i).val)
  let c : RadIdx (d + 1) ℓ → ℤ := fun ε =>
    (∑ μ ∈ S_slice ε, P_slice ε μ *
      (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
      (monomProd q μ : ℤ) ^ (ℓ * m + 1)) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : RadIdx (d + 1) ℓ),
      monomProd q (fun i => ℓ * μ i + (ε i).val) =
        monomProd q μ ^ ℓ * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm ℓ (μ i), pow_mul]
  intro a
  dsimp only [radEigenval]
  calc ‖∑ ε : RadIdx (d + 1) ℓ, (c ε : ℂ) *
          ∏ i : Fin (d + 1), (radZeta ℓ ^ (a i).val *
            (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val‖
      ≤ ∑ ε : RadIdx (d + 1) ℓ, ‖(c ε : ℂ) *
          ∏ i : Fin (d + 1), (radZeta ℓ ^ (a i).val *
            (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val‖ :=
        norm_sum_le _ _
    _ = ∑ ε : RadIdx (d + 1) ℓ, (|c ε| : ℝ) *
          (monomProd q (fun i => (ε i).val) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [norm_mul, Complex.norm_intCast, norm_prod]
        congr 1
        have hzeta_norm : ‖radZeta ℓ‖ = 1 := by
          dsimp only [radZeta]
          have harg : (2 * Real.pi * Complex.I / (ℓ : ℂ)) =
              (((2 * Real.pi / (ℓ : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hprod_eq : ∏ i : Fin (d + 1), ‖(radZeta ℓ ^ (a i).val *
            (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val‖ =
            ∏ i : Fin (d + 1), ((q i : ℝ) ^ (ε i).val) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [norm_pow, norm_mul, norm_pow, hzeta_norm, one_pow, one_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
              ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_natCast (q i : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
        rw [hprod_eq]
        dsimp only [monomProd]; push_cast
        rw [finset_prod_rpow _ _ _ (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)]
    _ ≤ ∑ ε : RadIdx (d + 1) ℓ, ∑ μ ∈ S_slice ε,
          (|P_slice ε μ| : ℝ) *
          (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
          (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)) := by
        refine Finset.sum_le_sum fun ε _ => ?_
        have hc_abs : (|c ε| : ℝ) ≤
          (∑ μ ∈ S_slice ε, (|P_slice ε μ| : ℝ) *
            (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
            (monomProd q μ : ℝ) ^ (ℓ * m + 1)) *
            (monomProd q (fun i => (ε i).val) : ℝ) ^ m := by
          dsimp only [c]
          rw [Int.cast_mul, abs_mul]
          have hRε_nn : (0 : ℝ) ≤ (((monomProd q (fun i => (ε i).val) : ℤ) ^ m : ℤ) : ℝ) := by
            push_cast; positivity
          rw [abs_of_nonneg hRε_nn]
          push_cast
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc |∑ μ ∈ S_slice ε, ((P_slice ε μ : ℝ) *
                  ∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (ℓ * m + 1)|
              ≤ ∑ μ ∈ S_slice ε, |((P_slice ε μ : ℝ) *
                  ∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (ℓ * m + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ μ ∈ S_slice ε, (|P_slice ε μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (ℓ * m + 1) := by
                  refine Finset.sum_congr rfl fun μ _ => ?_
                  rw [abs_mul, abs_mul, Finset.abs_prod,
                      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (monomProd q μ : ℝ) ^ (ℓ * m + 1))]
                  congr 2
                  refine Finset.prod_congr rfl fun j _ => by rw [abs_pow]
        calc (|c ε| : ℝ) * (monomProd q (fun i => (ε i).val) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))
            ≤ ((∑ μ ∈ S_slice ε, (|P_slice ε μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (ℓ * m + 1)) *
                (monomProd q (fun i => (ε i).val) : ℝ) ^ m) *
                (monomProd q (fun i => (ε i).val) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_right hc_abs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ∑ μ ∈ S_slice ε, (|P_slice ε μ| : ℝ) *
                (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
                (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)) := by
              rw [mul_assoc, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [mul_assoc]; congr 1
              have hRμ_pos : (0 : ℝ) < (monomProd q μ : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              have hRε_pos : (0 : ℝ) < (monomProd q (fun i => (ε i).val) : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
              rw [hmonom_split μ ε]; push_cast
              rw [Real.mul_rpow (pow_nonneg hRμ_pos.le _) hRε_pos.le,
                  ← Real.rpow_natCast (monomProd q μ : ℝ) ℓ,
                  ← Real.rpow_mul hRμ_pos.le,
                  Real.rpow_add hRε_pos, Real.rpow_natCast]
              have hexp : (ℓ : ℝ) * ((m : ℝ) + 1 / (ℓ : ℝ)) = ((ℓ * m + 1 : ℕ) : ℝ) := by
                push_cast; field_simp [hℓ_ne]
              rw [hexp, Real.rpow_natCast]
    _ = ∑ lam ∈ S_box, (|P lam| : ℝ) *
          (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)) := by
        symm
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_box)
          (t := (Finset.univ : Finset (RadIdx (d + 1) ℓ)))
          (g := fun (lam : Fin (d + 1) → ℕ) i => ⟨lam i % ℓ, Nat.mod_lt _ hℓ.pos⟩)
          (f := fun lam => (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
            (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)))
          (fun _ _ => Finset.mem_univ _)).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun ε _ => ?_
        have hfilt_eq : S_box.filter (fun lam => (fun i => (⟨lam i % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ)) = ε) =
            S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val) := by
          ext lam; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (f := fun μ => (|P_slice ε μ| : ℝ) *
          (∏ j : Fin d, (|etaCoord b (fun i => ℓ * μ i + (ε i).val) j| : ℝ) ^ (τ j)) *
          (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ)))
          (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / ℓ) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2
          have hm2 := (Finset.mem_filter.mp h2).2
          funext i
          have hdiv : lam₁ i / ℓ = lam₂ i / ℓ := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) ℓ
          have h2' := Nat.div_add_mod (lam₂ i) ℓ
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          have hmod := (Finset.mem_filter.mp hlam).2
          have hrec : (fun i => ℓ * (lam i / ℓ) + (ε i).val) = lam := by
            funext i; rw [← hmod i]; exact Nat.div_add_mod (lam i) ℓ
          dsimp only [P_slice]; rw [hrec]

-- Phase 2 combines p-adic Hermite evaluation, coprime-root bijection, radMat determinant, and Besicovitch non-vanishing
set_option maxHeartbeats 1200000 in
/-- **정리 28B.11 (`phase2_ell_div_step`, Phase 2 서로소-근 Besicovitch `ℓ`-분할 정리)**:
`ℓ` 소수 (`ℓ ∤ p`, `ℓ ∤ (p - 1)`), `q` 서로 다른 소수 (`p ∤ q_i`),
`h_R ≥ 16`, `Δ ≥ 1`, 모든 `m < h_R`, `|τ'| ≤ T`에서 `PsiIntSE(P, m, τ') = 0`이고,
모든 `m < h0`, `|τ| ≤ T - Δ`에서
`(∑_{λ ∈ S_box} |P(λ)| * (∏ |η_j(λ)|^{τ_j}) * R_λ^{m + 1/ℓ})^{ℓ^{d+1}} < p^{h_R * Δ / 2}`이면:
모든 `ε : RadIdx (d + 1) ℓ`에 대해 분할된 슬라이스 `(S_slice ε, P_slice ε)`가
1. **코셋 불변량 보존**: `∀ μ₁ μ₂ ∈ S_slice ε, p^3 ∣ (R_{μ₁} - R_{μ₂})`,
2. **영점 보존**: `∀ m < h0, ∀ |τ| ≤ T - Δ, PsiIntSE q b (S_slice ε) (P_slice ε) (ℓ * m + 1) τ = 0`! -/
theorem phase2_ell_div_step {p ℓ d h_R h0 Δ T V : ℕ} [Fact p.Prime]
    (hℓ : ℓ.Prime) (hndvd_p : ¬ ℓ ∣ p) (hndvd_pm1 : ¬ ℓ ∣ (p - 1))
    (hhR : 16 ≤ h_R) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : 2 * (h_R * Δ + 2 + padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ))) ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    (lam0 : Fin (d + 1) → ℕ)
    (hcoset : ∀ lam ∈ S_box, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h_R → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiIntSE q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P m τ' = 0)
    (harch : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ))) ^ (ℓ ^ (d + 1)) <
        (p : ℝ) ^ (h_R * Δ / 2)) :
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_slice : RadIdx (d + 1) ℓ → Finset (Fin (d + 1) → ℕ) := fun ε =>
      (S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val)).image (fun lam i => lam i / ℓ)
    let P_slice : RadIdx (d + 1) ℓ → (Fin (d + 1) → ℕ) → ℤ := fun ε μ =>
      P (fun i => ℓ * μ i + (ε i).val)
    (∀ (ε : RadIdx (d + 1) ℓ) (μ₁ μ₂ : Fin (d + 1) → ℕ),
      μ₁ ∈ S_slice ε → μ₂ ∈ S_slice ε →
      ((p : ℤ) ^ 3) ∣ ((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ))) ∧
    (∀ (ε : RadIdx (d + 1) ℓ) (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiIntSE q b (S_slice ε) (P_slice ε) (ℓ * m + 1) τ = 0) := by
  classical
  have hp : p.Prime := Fact.out
  set S : ℕ := h_R * Δ
  set M : ℕ := S / 2
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith
  set e_p : ℕ := padicExp p
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 + r_bd
  set Ltilde : Fin (d + 1) → ℚ := fun i =>
    truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) / (e_p : ℚ)
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    (1 / (b (Fin.last d) : ℚ)) *
      ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * Ltilde j.castSucc
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam =>
    truncLog S_log ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1)
  let S_slice : RadIdx (d + 1) ℓ → Finset (Fin (d + 1) → ℕ) := fun ε =>
    (S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val)).image (fun lam i => lam i / ℓ)
  let P_slice : RadIdx (d + 1) ℓ → (Fin (d + 1) → ℕ) → ℤ := fun ε μ =>
    P (fun i => ℓ * μ i + (ε i).val)
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e => by
    have hcop : Nat.Coprime p (monomProd q e) :=
      Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hcop
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : RadIdx (d + 1) ℓ),
      monomProd q (fun i => ℓ * μ i + (ε i).val) =
        monomProd q μ ^ ℓ * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm ℓ (μ i), pow_mul]
  -- (A) 코셋 불변량 보존!
  have hcoset_pres : ∀ (ε : RadIdx (d + 1) ℓ) (μ₁ μ₂ : Fin (d + 1) → ℕ),
      μ₁ ∈ S_slice ε → μ₂ ∈ S_slice ε →
      ((p : ℤ) ^ 3) ∣ ((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ)) := by
    intro ε μ₁ μ₂ h1 h2
    obtain ⟨lam₁, hlam₁_mem, hlam₁_eq⟩ := Finset.mem_image.mp h1
    obtain ⟨lam₂, hlam₂_mem, hlam₂_eq⟩ := Finset.mem_image.mp h2
    obtain ⟨hlam₁_box, hlam₁_mod⟩ := Finset.mem_filter.mp hlam₁_mem
    obtain ⟨hlam₂_box, hlam₂_mod⟩ := Finset.mem_filter.mp hlam₂_mem
    have hrec₁ : lam₁ = fun i => ℓ * μ₁ i + (ε i).val := by
      funext i; rw [← hlam₁_eq, ← hlam₁_mod i]; exact (Nat.div_add_mod (lam₁ i) ℓ).symm
    have hrec₂ : lam₂ = fun i => ℓ * μ₂ i + (ε i).val := by
      funext i; rw [← hlam₂_eq, ← hlam₂_mod i]; exact (Nat.div_add_mod (lam₂ i) ℓ).symm
    have hd12 : ((p : ℤ) ^ 3) ∣ ((monomProd q lam₁ : ℤ) - (monomProd q lam₂ : ℤ)) := by
      have hsub : (monomProd q lam₁ : ℤ) - (monomProd q lam₂ : ℤ) =
          ((monomProd q lam₁ : ℤ) - (monomProd q lam0 : ℤ)) -
          ((monomProd q lam₂ : ℤ) - (monomProd q lam0 : ℤ)) := by ring
      rw [hsub]; exact dvd_sub (hcoset lam₁ hlam₁_box) (hcoset lam₂ hlam₂_box)
    rw [hrec₁, hrec₂, hmonom_split μ₁ ε, hmonom_split μ₂ ε] at hd12
    have hd_fac : ((p : ℤ) ^ 3) ∣ (((monomProd q μ₁ : ℤ) ^ ℓ - (monomProd q μ₂ : ℤ) ^ ℓ) *
        (monomProd q (fun i => (ε i).val) : ℤ)) := by
      push_cast at hd12; convert hd12 using 1; ring
    have hcop_eps : IsCoprime ((p : ℤ) ^ 3) (monomProd q (fun i => (ε i).val) : ℤ) := by
      have hc : Nat.Coprime (p ^ 3) (monomProd q (fun i => (ε i).val)) :=
        (hp.coprime_iff_not_dvd.mpr (hmonom_ndvd _)).pow_left 3
      exact_mod_cast hc.isCoprime
    have hd_pow : ((p : ℤ) ^ 3) ∣ ((monomProd q μ₁ : ℤ) ^ ℓ - (monomProd q μ₂ : ℤ) ^ ℓ) :=
      hcop_eps.dvd_of_dvd_mul_right hd_fac
    exact int_dvd_sub_of_pow_coprime_dvd hp hℓ hndvd_p hndvd_pm1 (by omega)
      (fun h => hmonom_ndvd μ₁ (Int.natCast_dvd_natCast.mp h))
      (fun h => hmonom_ndvd μ₂ (Int.natCast_dvd_natCast.mp h)) hd_pow
  -- (B) 영점 보존!
  -- 1) 각 q_i 의 정수 ℓ-제곱근 r_i mod p^(2*S) 선택
  have hex_r : ∀ i : Fin (d + 1), ∃ r : ℕ, ¬ p ∣ r ∧ ((p : ℤ) ^ (2 * S)) ∣ ((r : ℤ) ^ ℓ - (q i : ℤ)) :=
    fun i => exists_coprime_pow_root_mod hp hℓ hndvd_p hndvd_pm1 (by omega) (hq i)
  choose r hr_ndvd hr_pow using hex_r
  let rProd : (Fin (d + 1) → ℕ) → ℕ := fun e => ∏ i : Fin (d + 1), r i ^ (e i)
  have hrProd_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ rProd e := fun e => by
    have hcop : Nat.Coprime p (rProd e) :=
      Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hr_ndvd i)).pow_right _
    exact hp.coprime_iff_not_dvd.mp hcop
  have hrProd_pow : ∀ e : Fin (d + 1) → ℕ,
      ((p : ℤ) ^ (2 * S)) ∣ ((rProd e : ℤ) ^ ℓ - (monomProd q e : ℤ)) := fun e => by
    dsimp only [rProd, monomProd]; push_cast
    exact dvd_prod_pow_sub_prod (x := fun i => (r i : ℤ)) (y := fun i => (q i : ℤ)) e hr_pow
  -- 2) 정수 역원 d_ℓ : p^(2*S) ∣ (ℓ * d_ℓ - 1)
  have hcop_ℓp : Nat.Coprime ℓ (p ^ (2 * S)) :=
    (hℓ.coprime_iff_not_dvd.mpr hndvd_p).pow_right (2 * S)
  have hbez := Nat.gcd_eq_gcd_ab ℓ (p ^ (2 * S))
  rw [hcop_ℓp.gcd_eq_one] at hbez
  set d_ℓ : ℤ := Nat.gcdA ℓ (p ^ (2 * S))
  have hdell : ((p : ℤ) ^ (2 * S)) ∣ ((ℓ : ℤ) * d_ℓ - 1) := by
    refine ⟨-Nat.gcdB ℓ (p ^ (2 * S)), ?_⟩
    have hbez' : (1 : ℤ) = (ℓ : ℤ) * d_ℓ + (p : ℤ) ^ (2 * S) * Nat.gcdB ℓ (p ^ (2 * S)) := by
      exact_mod_cast hbez
    linarith
  have hℓ_ndvd_p' : ¬ p ∣ ℓ := fun hd => by
    have heq := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd
    exact hndvd_p (heq ▸ dvd_refl p)
  -- 3) 핵심: 모든 m < h0, |τ| ≤ T - Δ, ε 에 대해 c_ε = 0 증명!
  have hc_zero_all : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      ∀ (ε : RadIdx (d + 1) ℓ),
        ∑ μ ∈ S_slice ε, P_slice ε μ *
          (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
          (monomProd q μ : ℤ) ^ (ℓ * m + 1) = 0 := by
    intro m hm τ hτ
    -- c ε := (∑ μ ∈ S_slice ε, P_slice ε μ * (∏ η(ℓμ+ε)^τ) * R_μ^{ℓm+1}) * R_ε^m
    let c : RadIdx (d + 1) ℓ → ℤ := fun ε =>
      (∑ μ ∈ S_slice ε, P_slice ε μ *
        (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
        (monomProd q μ : ℤ) ^ (ℓ * m + 1)) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m
    -- 3a) truncExpPoly_aux_eval_valGe 를 x0 = m + d_ℓ 에서 호출!
    have hMle := half_h_delta_le (p := p) (h := h_R) (Δ := Δ) hp.two_le hhR
    have heval_all := truncExpPoly_aux_eval_valGe (p := p) (h := h_R) (Δ := Δ) (V := V)
      (by omega) hΔ hS2 hq hbd_ne hdvd hV lam0 hcoset 1 0 τ
      (fun m' τ' hτ' => by
        have : 1 * m'.val + 0 = m'.val := by omega
        rw [this]; exact hzero m'.val m'.isLt τ' (by omega))
    set x0 : ℤ := (m : ℤ) + d_ℓ
    have heval_x0 : ValGe p (M : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          truncExp S ((x0 : ℚ) * α lam)) := by
      have h1 := valGe_mono hMle (heval_all x0)
      dsimp only at h1 ⊢
      simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] using h1
    -- 3b) 각 lam ∈ S_box 에서 truncExp S (x0 * α lam) ≡ (R_lam / R_0)^m * (rProd lam / rProd lam0) (mod p^(2*S))
    have hR0_ne : (monomProd q lam0 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => hmonom_ndvd lam0 (h ▸ dvd_zero p))
    have hr0_ne : (rProd lam0 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => hrProd_ndvd lam0 (h ▸ dvd_zero p))
    have hdiff_sum : ValGe p (2 * (S : ℤ))
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          (truncExp S ((x0 : ℚ) * α lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
              ((rProd lam : ℚ) / (rProd lam0 : ℚ)))) := by
      refine valGe_sum fun lam hlam => ?_
      have hcos_lam : ((p : ℤ) ^ 3) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (lam i)) -
          (∏ i : Fin (d + 1), (q i : ℤ) ^ (lam0 i))) := by
        have h := hcoset lam hlam
        dsimp only [monomProd] at h; push_cast at h; exact h
      have ⟨hβα, hα3⟩ := coset_alpha_congr (p := p) (S := S) (V := V) (by omega)
        hq hbd_ne hdvd hV lam lam0 hcos_lam
      change ValGe p (2 * (S : ℤ) + 2) (β lam - α lam) at hβα
      change ValGe p 3 (α lam) at hα3
      have hγ3 : ValGe p 3 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1) := by
        have hγ_eq : (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) - 1 =
            (((monomProd q lam : ℤ) - (monomProd q lam0 : ℤ) : ℤ) : ℚ) / (monomProd q lam0 : ℚ) := by
          field_simp [hR0_ne]; push_cast; ring
        rw [hγ_eq]
        exact valGe_div_nat_of_not_dvd (valGe_int_of_dvd (hcoset lam hlam)) (hmonom_ndvd lam0)
      have hβ3 : ValGe p 3 (β lam) := valGe_truncLog hγ3 S_log
      have hβℓ3 : ValGe p 3 (β lam / (ℓ : ℚ)) := valGe_div_nat_of_not_dvd hβ3 hℓ_ndvd_p'
      have hmβ3 : ValGe p 3 ((m : ℚ) * β lam) := by
        simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) m) hβ3
      have hx0α3 : ValGe p 3 ((x0 : ℚ) * α lam) := by
        simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) x0) hα3
      have hx0β3 : ValGe p 3 ((x0 : ℚ) * β lam) := by
        simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) x0) hβ3
      have hsumβ3 : ValGe p 3 ((m : ℚ) * β lam + β lam / (ℓ : ℚ)) := valGe_add hmβ3 hβℓ3
      -- (i) truncExp S (x0 * α) ≡ truncExp S (x0 * β)
      have ht1 : ValGe p (2 * (S : ℤ))
          (truncExp S ((x0 : ℚ) * α lam) - truncExp S ((x0 : ℚ) * β lam)) := by
        refine truncExp_sub_valGe S hx0α3 hx0β3 ?_
        have hrew : (x0 : ℚ) * α lam - (x0 : ℚ) * β lam = (x0 : ℚ) * (-(β lam - α lam)) := by ring
        rw [hrew]
        exact valGe_mono (by omega) (valGe_mul (valGe_int_zero (p := p) x0) (valGe_neg hβα))
      -- (ii) truncExp S (x0 * β) ≡ truncExp S (m * β + β / ℓ)
      have ht2 : ValGe p (2 * (S : ℤ))
          (truncExp S ((x0 : ℚ) * β lam) - truncExp S ((m : ℚ) * β lam + β lam / (ℓ : ℚ))) := by
        refine truncExp_sub_valGe S hx0β3 hsumβ3 ?_
        have hℓ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        have hrew : (x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / (ℓ : ℚ)) =
            ((((ℓ : ℤ) * d_ℓ - 1 : ℤ) : ℚ) / (ℓ : ℚ)) * β lam := by
          dsimp only [x0]; push_cast; field_simp [hℓ_ne]; ring
        rw [hrew]
        have hnum : ValGe p (2 * (S : ℤ)) (((ℓ : ℤ) * d_ℓ - 1 : ℤ) : ℚ) := by
          have := valGe_int_of_dvd (p := p) hdell
          exact valGe_mono (by push_cast; omega) this
        exact valGe_mono (by omega) (valGe_mul (valGe_div_nat_of_not_dvd hnum hℓ_ndvd_p') hβ3)
      -- (iii) truncExp S (m * β + β / ℓ) ≡ truncExp S (m * β) * truncExp S (β / ℓ)
      have ht3 : ValGe p (2 * (S : ℤ))
          (truncExp S ((m : ℚ) * β lam + β lam / (ℓ : ℚ)) -
            truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / (ℓ : ℚ))) := by
        convert valGe_neg (truncExp_add_valGe S hmβ3 hβℓ3) using 1; ring
      -- (iv) truncExp S (m * β) ≡ (R_lam / R_0)^m
      have ht4_m : ValGe p (2 * (S : ℤ))
          (truncExp S ((m : ℚ) * β lam) - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
        have hpow : ValGe p (2 * (S : ℤ))
            (truncExp S ((m : ℚ) * β lam) - truncExp S (β lam) ^ m) := by
          convert valGe_neg (truncExp_pow_valGe S hβ3 m) using 1; ring
        have hbase : ValGe p (2 * (S : ℤ))
            (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by
          have h := truncExp_truncLog_le_valGe (p := p) (by omega : 1 ≤ S) (by omega : S ≤ S_log) hγ3
          convert h using 1; ring
        have hdpow : ValGe p (2 * (S : ℤ))
            (truncExp S (β lam) ^ m - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
          have hfac : truncExp S (β lam) ^ m -
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m =
              (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) *
                ∑ j ∈ Finset.range m, truncExp S (β lam) ^ j *
                  ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j) := by
            have := geom_sum₂_mul (truncExp S (β lam))
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) m; linarith
          rw [hfac]
          have hRrat0 : ValGe p 0 ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) :=
            valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) (monomProd q lam)) (hmonom_ndvd lam0)
          have hsum0 : ValGe p 0
              (∑ j ∈ Finset.range m, truncExp S (β lam) ^ j *
                ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j)) :=
            valGe_sum fun j _ => by
              have hp1 : ValGe p 0 (truncExp S (β lam) ^ j) := by
                have := valGe_pow (valGe_truncExp hβ3 S) j; simpa using this
              have hp2 : ValGe p 0 (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ (m - 1 - j)) := by
                have := valGe_pow hRrat0 (m - 1 - j); simpa using this
              simpa only [zero_add] using valGe_mul hp1 hp2
          simpa only [add_zero] using valGe_mul hbase hsum0
        have hrew : truncExp S ((m : ℚ) * β lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m =
            (truncExp S ((m : ℚ) * β lam) - truncExp S (β lam) ^ m) +
            (truncExp S (β lam) ^ m - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by ring
        rw [hrew]; exact valGe_add hpow hdpow
      -- (v) truncExp S (β / ℓ) ≡ rProd lam / rProd lam0 (by valGe_sub_of_pow_coprime_valGe!)
      have ht4_r : ValGe p (2 * (S : ℤ))
          (truncExp S (β lam / (ℓ : ℚ)) - (rProd lam : ℚ) / (rProd lam0 : ℚ)) := by
        have hunit_e := valGe_unit_of_one_add (valGe_truncExp_sub_one (S := S) (by omega) hβℓ3)
        have h1e_eq : (1 : ℚ) + (truncExp S (β lam / (ℓ : ℚ)) - 1) =
            truncExp S (β lam / (ℓ : ℚ)) := by ring
        rw [h1e_eq] at hunit_e
        have hunit_r := valGe_unit_of_nat_div (p := p) (hrProd_ndvd lam) (hrProd_ndvd lam0)
        have hpow_diff : ValGe p ((2 * S : ℕ) : ℤ)
            (truncExp S (β lam / (ℓ : ℚ)) ^ ℓ - ((rProd lam : ℚ) / (rProd lam0 : ℚ)) ^ ℓ) := by
          have hℓ_ne : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
          have hp1 : ValGe p (2 * (S : ℤ))
              (truncExp S (β lam / (ℓ : ℚ)) ^ ℓ - truncExp S (β lam)) := by
            have h := truncExp_pow_valGe S hβℓ3 ℓ
            have hmul : (ℓ : ℚ) * (β lam / (ℓ : ℚ)) = β lam := mul_div_cancel₀ _ hℓ_ne
            rwa [hmul] at h
          have hp2 : ValGe p (2 * (S : ℤ))
              (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by
            have h := truncExp_truncLog_le_valGe (p := p) (by omega : 1 ≤ S) (by omega : S ≤ S_log) hγ3
            convert h using 1; ring
          have hp3 : ValGe p (2 * (S : ℤ))
              (((rProd lam : ℚ) / (rProd lam0 : ℚ)) ^ ℓ -
                (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by
            have hrew : ((rProd lam : ℚ) / (rProd lam0 : ℚ)) ^ ℓ -
                (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ) =
                ((((rProd lam : ℤ) ^ ℓ - (monomProd q lam : ℤ) : ℤ) : ℚ) * (monomProd q lam0 : ℚ) -
                 (monomProd q lam : ℚ) * (((rProd lam0 : ℤ) ^ ℓ - (monomProd q lam0 : ℤ) : ℤ) : ℚ)) /
                (((rProd lam0 ^ ℓ * monomProd q lam0 : ℕ) : ℚ)) := by
              push_cast; rw [div_pow]; field_simp [pow_ne_zero ℓ hr0_ne, hR0_ne]; ring
            rw [hrew]
            have hden_ndvd : ¬ p ∣ (rProd lam0 ^ ℓ * monomProd q lam0) := fun hd => by
              rcases hp.dvd_mul.mp hd with h1 | h2
              · exact hrProd_ndvd lam0 (hp.dvd_of_dvd_pow h1)
              · exact hmonom_ndvd lam0 h2
            have hn1 : ValGe p (2 * (S : ℤ)) (((rProd lam : ℤ) ^ ℓ - (monomProd q lam : ℤ) : ℤ) : ℚ) := by
              have := valGe_int_of_dvd (p := p) (hrProd_pow lam)
              exact valGe_mono (by push_cast; omega) this
            have hn2 : ValGe p (2 * (S : ℤ)) (((rProd lam0 : ℤ) ^ ℓ - (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by
              have := valGe_int_of_dvd (p := p) (hrProd_pow lam0)
              exact valGe_mono (by push_cast; omega) this
            have hnum := valGe_sub
              (by simpa only [add_zero] using valGe_mul hn1 (valGe_nat_zero (p := p) (monomProd q lam0)))
              (by simpa only [zero_add] using valGe_mul (valGe_nat_zero (p := p) (monomProd q lam)) hn2)
            exact valGe_div_nat_of_not_dvd hnum hden_ndvd
          have hrew : truncExp S (β lam / (ℓ : ℚ)) ^ ℓ - ((rProd lam : ℚ) / (rProd lam0 : ℚ)) ^ ℓ =
              (truncExp S (β lam / (ℓ : ℚ)) ^ ℓ - truncExp S (β lam)) +
              (truncExp S (β lam) - (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) -
              (((rProd lam : ℚ) / (rProd lam0 : ℚ)) ^ ℓ -
                (monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) := by ring
          rw [hrew]
          exact valGe_mono (by push_cast; omega) (valGe_sub (valGe_add hp1 hp2) hp3)
        have hres := valGe_sub_of_pow_coprime_valGe (p := p) (ℓ := ℓ) (M := 2 * S)
          hℓ hndvd_p hndvd_pm1 (by omega) hunit_e.2.1 hunit_r.2.1
          hunit_e.2.2 hunit_r.2.2 hunit_e.1 hunit_r.1 hpow_diff
        exact valGe_mono (by push_cast; omega) hres
      -- (i)-(v) 결합!
      have ht_all : ValGe p (2 * (S : ℤ))
          (truncExp S ((x0 : ℚ) * α lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
              ((rProd lam : ℚ) / (rProd lam0 : ℚ))) := by
        have hprod_diff : ValGe p (2 * (S : ℤ))
            (truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / (ℓ : ℚ)) -
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                ((rProd lam : ℚ) / (rProd lam0 : ℚ))) := by
          have hrew : truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / (ℓ : ℚ)) -
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                ((rProd lam : ℚ) / (rProd lam0 : ℚ)) =
              (truncExp S ((m : ℚ) * β lam) - ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) *
                truncExp S (β lam / (ℓ : ℚ)) +
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                (truncExp S (β lam / (ℓ : ℚ)) - (rProd lam : ℚ) / (rProd lam0 : ℚ)) := by ring
          rw [hrew]
          have hRrat0 : ValGe p 0 (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m) := by
            have h := valGe_pow (valGe_div_nat_of_not_dvd (valGe_nat_zero (p := p) (monomProd q lam))
              (hmonom_ndvd lam0)) m
            simpa using h
          exact valGe_add
            (by simpa only [add_zero] using valGe_mul ht4_m (valGe_truncExp hβℓ3 S))
            (by simpa only [zero_add] using valGe_mul hRrat0 ht4_r)
        have hrew : truncExp S ((x0 : ℚ) * α lam) -
            ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
              ((rProd lam : ℚ) / (rProd lam0 : ℚ)) =
            (truncExp S ((x0 : ℚ) * α lam) - truncExp S ((x0 : ℚ) * β lam)) +
            (truncExp S ((x0 : ℚ) * β lam) - truncExp S ((m : ℚ) * β lam + β lam / (ℓ : ℚ))) +
            (truncExp S ((m : ℚ) * β lam + β lam / (ℓ : ℚ)) -
              truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / (ℓ : ℚ))) +
            (truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / (ℓ : ℚ)) -
              ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                ((rProd lam : ℚ) / (rProd lam0 : ℚ))) := by ring
        rw [hrew]; exact valGe_add (valGe_add (valGe_add ht1 ht2) ht3) hprod_diff
      have hcoeff0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j))) := by
        have hprod0 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) := by
          have h := valGe_prod (p := p) (s := Finset.univ)
            (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ (τ j)) (g := fun _ => (0 : ℤ))
            (fun j _ => by
              have := valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j)
              simpa using this)
          simpa using h
        simpa only [zero_add] using valGe_mul (valGe_int_zero (p := p) (P lam)) hprod0
      simpa only [zero_add] using valGe_mul hcoeff0 ht_all
    -- 3c) R_0^m * rProd lam0 를 곱하여 정수합의 p^M 가분성 도출!
    have hdvd_sum_lam : ((p : ℤ) ^ M) ∣
        ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
          (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ) := by
      have hrat : ValGe p (M : ℤ)
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
            (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
              ((rProd lam : ℚ) / (rProd lam0 : ℚ)))) := by
        have hrew :
            ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
              (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                ((rProd lam : ℚ) / (rProd lam0 : ℚ))) =
            (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
              truncExp S ((x0 : ℚ) * α lam)) -
            (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
              (truncExp S ((x0 : ℚ) * α lam) -
                ((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
                  ((rProd lam : ℚ) / (rProd lam0 : ℚ)))) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hrew]
        exact valGe_sub heval_x0 (valGe_mono (by dsimp only [M]; omega) hdiff_sum)
      have hmul0 : ValGe p 0 ((monomProd q lam0 : ℚ) ^ m * (rProd lam0 : ℚ)) := by
        have hp1 : ValGe p 0 ((monomProd q lam0 : ℚ) ^ m) := by
          have := valGe_pow (valGe_nat_zero (p := p) (monomProd q lam0)) m; simpa using this
        simpa only [zero_add] using valGe_mul hp1 (valGe_nat_zero (p := p) (rProd lam0))
      have hmul := valGe_mul hrat hmul0
      have heq : (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ (τ j)) *
          (((monomProd q lam : ℚ) / (monomProd q lam0 : ℚ)) ^ m *
            ((rProd lam : ℚ) / (rProd lam0 : ℚ)))) * ((monomProd q lam0 : ℚ) ^ m * (rProd lam0 : ℚ)) =
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ) : ℤ) : ℚ) := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [div_pow]; field_simp [pow_ne_zero m hR0_ne, hr0_ne]
      rw [heq, add_zero] at hmul
      exact dvd_int_of_valGe hmul
    -- 3d) S_box 를 ε 별로 분할하여 p^M ∣ ∑ ε, c ε * ∏ i, (r i)^(ε i) 도출!
    have hdvd_rad : ((p : ℤ) ^ M) ∣
        ∑ ε : RadIdx (d + 1) ℓ, c ε * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val := by
      have hpart :
          ∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ) =
          ∑ ε : RadIdx (d + 1) ℓ,
            ∑ μ ∈ S_slice ε, P_slice ε μ *
              (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
              (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℤ) ^ m *
              (rProd (fun i => ℓ * μ i + (ε i).val) : ℤ) := by
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_box) (t := (Finset.univ : Finset (RadIdx (d + 1) ℓ)))
          (g := fun (lam : Fin (d + 1) → ℕ) i => ⟨lam i % ℓ, Nat.mod_lt _ hℓ.pos⟩)
          (f := fun lam => P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ))
          (fun _ _ => Finset.mem_univ _)).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun ε _ => ?_
        have hfilt_eq : S_box.filter (fun lam => (fun i => (⟨lam i % ℓ, Nat.mod_lt _ hℓ.pos⟩ : Fin ℓ)) = ε) =
            S_box.filter (fun lam => ∀ i, lam i % ℓ = (ε i).val) := by
          ext lam; simp only [Finset.mem_filter, funext_iff, Fin.ext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (f := fun μ => P_slice ε μ *
          (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ j)) *
          (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℤ) ^ m *
          (rProd (fun i => ℓ * μ i + (ε i).val) : ℤ))
          (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / ℓ) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2
          have hm2 := (Finset.mem_filter.mp h2).2
          funext i
          have hdiv : lam₁ i / ℓ = lam₂ i / ℓ := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) ℓ
          have h2' := Nat.div_add_mod (lam₂ i) ℓ
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          have hmod := (Finset.mem_filter.mp hlam).2
          have hrec : (fun i => ℓ * (lam i / ℓ) + (ε i).val) = lam := by
            funext i; rw [← hmod i]; exact Nat.div_add_mod (lam i) ℓ
          dsimp only [P_slice]; rw [hrec]
      have hdiff_rad : ((p : ℤ) ^ M) ∣
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
              (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ)) -
           (∑ ε : RadIdx (d + 1) ℓ, c ε * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val)) := by
        rw [hpart, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun ε _ => ?_
        dsimp only [c]
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun μ _ => ?_
        have hrm : (monomProd q (fun i => ℓ * μ i + (ε i).val) : ℤ) ^ m =
            (monomProd q μ : ℤ) ^ (ℓ * m) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m := by
          rw [hmonom_split μ ε]; push_cast; rw [mul_pow, ← pow_mul]
        have hrr : (rProd (fun i => ℓ * μ i + (ε i).val) : ℤ) =
            (rProd μ : ℤ) ^ ℓ * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val := by
          dsimp only [rProd]; push_cast; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm ℓ (μ i), pow_mul]
        rw [hrm, hrr]
        have hrew :
            P_slice ε μ * (∏ j : Fin d, etaCoord b (fun i => ℓ * μ i + (ε i).val) j ^ τ j) *
              ((monomProd q μ : ℤ) ^ (ℓ * m) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m) *
              ((rProd μ : ℤ) ^ ℓ * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val) -
            P_slice ε μ * (∏ j : Fin d, etaCoord b (fun i => ℓ * μ i + (ε i).val) j ^ τ j) *
              (monomProd q μ : ℤ) ^ (ℓ * m + 1) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m *
              ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val =
            ((rProd μ : ℤ) ^ ℓ - (monomProd q μ : ℤ)) *
              (P_slice ε μ * (∏ j : Fin d, etaCoord b (fun i => ℓ * μ i + (ε i).val) j ^ τ j) *
                (monomProd q μ : ℤ) ^ (ℓ * m) * (monomProd q (fun i => (ε i).val) : ℤ) ^ m *
                ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val) := by
          rw [pow_succ]; ring
        rw [hrew]
        have hd_M : ((p : ℤ) ^ M) ∣ ((rProd μ : ℤ) ^ ℓ - (monomProd q μ : ℤ)) :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only [M]; omega : M ≤ 2 * S)) (hrProd_pow μ)
        exact dvd_mul_of_dvd_left hd_M _
      have hrew : ∑ ε : RadIdx (d + 1) ℓ, c ε * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val =
          (∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ)) -
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
              (monomProd q lam : ℤ) ^ m * (rProd lam : ℤ)) -
           (∑ ε : RadIdx (d + 1) ℓ, c ε * ∏ i : Fin (d + 1), (r i : ℤ) ^ (ε i).val)) := by ring
      rw [hrew]; exact dvd_sub hdvd_sum_lam hdiff_rad
    -- 3e) radMat_padic_dvd + radMat_det_eq_prod_complex + besicovitch_prime_root_det_ne_zero ⇒ ∀ ε, c ε = 0!
    have hr_pow_M : ∀ i : Fin (d + 1), ((p : ℤ) ^ M) ∣ ((r i : ℤ) ^ ℓ - (q i : ℤ)) := fun i =>
      dvd_trans (pow_dvd_pow (p : ℤ) (by dsimp only [M]; omega : M ≤ 2 * S)) (hr_pow i)
    have hdet_dvd : ((p : ℤ) ^ M) ∣ (radMat hℓ.pos q c).det :=
      radMat_padic_dvd hℓ.pos hr_pow_M hdvd_rad
    have hall_c0 : ∀ ε : RadIdx (d + 1) ℓ, c ε = 0 := by
      by_contra hnot
      push Not at hnot
      have hdet_ne : (radMat hℓ.pos q c).det ≠ 0 :=
        besicovitch_prime_root_det_ne_zero hℓ hq_inj hq_prime hnot
      have hpM_le_det : (p : ℝ) ^ M ≤ ‖((radMat hℓ.pos q c).det : ℂ)‖ := by
        have hle_z : (p : ℤ) ^ M ≤ |(radMat hℓ.pos q c).det| :=
          int_le_abs_of_dvd hdet_ne hdet_dvd
        have hle_r : (p : ℝ) ^ M ≤ (|(radMat hℓ.pos q c).det| : ℝ) := by exact_mod_cast hle_z
        rwa [Complex.norm_intCast]
      rw [radMat_det_eq_prod_complex hℓ.pos (fun i => (hq_prime i).pos) c, norm_prod] at hpM_le_det
      set U_arch : ℝ := ∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / (ℓ : ℝ))
      have heig_le : ∀ a : RadIdx (d + 1) ℓ, ‖radEigenval q c a‖ ≤ U_arch :=
        radEigenval_le_sum_box hℓ (fun i => (hq_prime i).pos) b S_box P m τ
      have hprod_le : (∏ a : RadIdx (d + 1) ℓ, ‖radEigenval q c a‖) ≤ U_arch ^ (ℓ ^ (d + 1)) := by
        have hcard : (Finset.univ : Finset (RadIdx (d + 1) ℓ)).card = ℓ ^ (d + 1) := by
          simp [RadIdx]
        have hprod_step : ∀ s : Finset (RadIdx (d + 1) ℓ),
            (∏ a ∈ s, ‖radEigenval q c a‖) ≤ ∏ _a ∈ s, U_arch := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            exact mul_le_mul (heig_le x) ih
              (Finset.prod_nonneg fun a _ => norm_nonneg _)
              (le_trans (norm_nonneg _) (heig_le x))
        calc (∏ a : RadIdx (d + 1) ℓ, ‖radEigenval q c a‖)
            ≤ ∏ _a : RadIdx (d + 1) ℓ, U_arch := hprod_step Finset.univ
          _ = U_arch ^ (ℓ ^ (d + 1)) := by rw [Finset.prod_const, hcard]
      have hlt := harch m hm τ hτ
      linarith
    intro ε
    have hc0 := hall_c0 ε
    dsimp only [c] at hc0
    have hRε_ne : (monomProd q (fun i => (ε i).val) : ℤ) ^ m ≠ 0 := by
      refine pow_ne_zero m (Nat.cast_ne_zero.mpr ?_)
      exact (Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos _).ne'
    exact (mul_eq_zero.mp hc0).resolve_right hRε_ne
  -- 4) η(ℓμ + ε) = ℓ * η(μ) + η(ε) 이항 전개로 PsiIntSE(S_slice ε, P_slice ε, ℓm + 1, τ) = 0!
  refine ⟨hcoset_pres, ?_⟩
  intro ε m hm τ hτ
  have hgen : ∀ (s : Finset (Fin d)) (τ₁ τ₂ : Fin d → ℕ),
      (∑ j : Fin d, τ₁ j) + (∑ j ∈ s, τ₂ j) ≤ T - Δ →
      ∑ μ ∈ S_slice ε, P_slice ε μ *
        (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ₁ j)) *
        (∏ j ∈ s, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
        (monomProd q μ : ℤ) ^ (ℓ * m + 1) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro τ₁ _ hle
      simp only [Finset.sum_empty, add_zero] at hle
      simp only [Finset.prod_empty, mul_one]
      exact hc_zero_all m hm τ₁ hle ε
    | insert a s has ih =>
      intro τ₁ τ₂ hle
      rw [Finset.sum_insert has] at hle
      have hlin : ∀ μ : Fin (d + 1) → ℕ,
          (ℓ : ℤ) * etaCoord b μ a =
            etaCoord b (fun i => ℓ * μ i + (ε i).val) a -
              etaCoord b (fun i => (ε i).val) a := fun μ => by
        dsimp only [etaCoord]; push_cast; ring
      have hexp : ∀ μ : Fin (d + 1) → ℕ,
          P_slice ε μ *
            (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ₁ j)) *
            (∏ j ∈ insert a s, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
            (monomProd q μ : ℤ) ^ (ℓ * m + 1) =
          ∑ r ∈ Finset.range (τ₂ a + 1),
            ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (ε i).val) a) ^ (τ₂ a - r) *
              (P_slice ε μ *
                (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^
                  (Function.update τ₁ a (τ₁ a + r) j)) *
                (∏ j ∈ s, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                (monomProd q μ : ℤ) ^ (ℓ * m + 1)) := fun μ => by
        rw [Finset.prod_insert has, hlin μ, sub_eq_add_neg, add_pow]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^
              (Function.update τ₁ a (τ₁ a + r) j) =
            (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ₁ j)) *
              (etaCoord b (fun i => ℓ * μ i + (ε i).val) a) ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (Function.update τ₁ a (τ₁ a + r) j) =
              ∏ j ∈ Finset.univ.erase a, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^ (τ₁ j) :=
            Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ μ ∈ S_slice ε, _
          = ∑ μ ∈ S_slice ε, ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (ε i).val) a) ^ (τ₂ a - r) *
                (P_slice ε μ *
                  (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (monomProd q μ : ℤ) ^ (ℓ * m + 1)) :=
            Finset.sum_congr rfl fun μ _ => hexp μ
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (ε i).val) a) ^ (τ₂ a - r) *
                ∑ μ ∈ S_slice ε, P_slice ε μ *
                  (∏ j : Fin d, (etaCoord b (fun i => ℓ * μ i + (ε i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (monomProd q μ : ℤ) ^ (ℓ * m + 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (ε i).val) a) ^ (τ₂ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ τ₂ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ₁ a (τ₁ a + r) j =
                (∑ j : Fin d, τ₁ j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ₁ a (τ₁ a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ₁ j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ₁ a (τ₁ a + r)) τ₂ (by omega)]
        _ = 0 := by simp
  have h0 := hgen Finset.univ 0 τ (by simpa using hτ)
  have hmul_eq : (ℓ : ℤ) ^ (∑ j : Fin d, τ j) * PsiIntSE q b (S_slice ε) (P_slice ε) (ℓ * m + 1) τ = 0 := by
    rw [← h0]
    dsimp only [PsiIntSE]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    have hprod_ℓ : ∏ j : Fin d, ((ℓ : ℤ) * etaCoord b μ j) ^ (τ j) =
        (ℓ : ℤ) ^ (∑ j : Fin d, τ j) * ∏ j : Fin d, (etaCoord b μ j) ^ (τ j) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => mul_pow _ _ _
    rw [hprod_ℓ]; ring
  have hℓ_pow_ne : (ℓ : ℤ) ^ (∑ j : Fin d, τ j) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
  exact (mul_eq_zero.mp hmul_eq).resolve_left hℓ_pow_ne

/-! ## 3. 코셋 비둘기집 · Siegel 구성 · 매개변수 엔진 · `K_halve` 외부 귀납 · 주정리 -/

/-- 서로소 소수 `ℓ` 상계 식: `24 * log(p + 2) * (log(log(p + 4) + 2) + 5) + 44`. -/
noncomputable def coprimePrimeBound (p : ℕ) : ℝ :=
  24 * Real.log ((p : ℝ) + 2) * (Real.log (Real.log ((p : ℝ) + 4) + 2) + 5) + 44

/-- **단일-지수 $p$-진 $n$-로그 Baker 상계 식**:
`2^(32*n + 52) * coprimePrimeBound(p)^n * n^(4*n + 12) * p^3 * (∏ log q_i) * W^(2*n + 8)`. -/
noncomputable def singleExpPadicBakerExpr {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  let Omega : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  let W : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Omega + 2) + Real.log ((p : ℝ) + 2) + 4
  (2 : ℝ) ^ (32 * n + 52) * (coprimePrimeBound p) ^ n * (n : ℝ) ^ (4 * n + 12) *
    (p : ℝ) ^ 3 * Omega * W ^ (2 * n + 8)

/-- **보조정리 28B.12 (`exists_coset_subbox`, 균일 $\bmod p^3$ 코셋 비둘기집)**:
상자 `B0 = ∏_i {0, ..., L_i}` 안에 크기 `B0.card ≤ p^3 * S0.card`이고
모든 두 원소가 `p^3 ∣ (monomProd q lam₁ - monomProd q lam₂)`를 만족하는 단일 코셋 `S0 ⊆ B0`이 존재한다! -/
private lemma exists_coset_subbox {n p : ℕ} (hp : p.Prime) (q : Fin n → ℕ) (L : Fin n → ℕ) :
    let B0 : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n => Finset.range (L i + 1)
    ∃ S0 : Finset (Fin n → ℕ), S0 ⊆ B0 ∧
      B0.card ≤ p ^ 3 * S0.card ∧
      ∀ lam₁ ∈ S0, ∀ lam₂ ∈ S0,
        ((p : ℤ) ^ 3) ∣ ((monomProd q lam₁ : ℤ) - (monomProd q lam₂ : ℤ)) := by
  classical
  haveI : NeZero (p ^ 3) := ⟨(pow_pos hp.pos 3).ne'⟩
  let B0 : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n => Finset.range (L i + 1)
  let fiber : ZMod (p ^ 3) → Finset (Fin n → ℕ) := fun g =>
    B0.filter fun lam => (monomProd q lam : ZMod (p ^ 3)) = g
  have hsum_card : ∑ g : ZMod (p ^ 3), (fiber g).card = B0.card :=
    Finset.sum_card_fiberwise_eq_card_filter B0 Finset.univ
      (fun lam => (monomProd q lam : ZMod (p ^ 3))) |>.trans (by simp)
  have hex_g : ∃ g : ZMod (p ^ 3), B0.card ≤ p ^ 3 * (fiber g).card := by
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ g : ZMod (p ^ 3), p ^ 3 * (fiber g).card <
        ∑ _g : ZMod (p ^ 3), B0.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => hall g
    rw [← Finset.mul_sum, hsum_card, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hlt_sum
    omega
  obtain ⟨g0, hg0⟩ := hex_g
  refine ⟨fiber g0, Finset.filter_subset _ _, hg0, ?_⟩
  intro lam₁ h1 lam₂ h2
  have hg1 : (monomProd q lam₁ : ZMod (p ^ 3)) = g0 := (Finset.mem_filter.mp h1).2
  have hg2 : (monomProd q lam₂ : ZMod (p ^ 3)) = g0 := (Finset.mem_filter.mp h2).2
  have hz0 : (((monomProd q lam₁ : ℤ) - (monomProd q lam₂ : ℤ) : ℤ) : ZMod (p ^ 3)) = 0 := by
    push_cast; rw [hg1, hg2, sub_self]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ((monomProd q lam₁ : ℤ) - (monomProd q lam₂ : ℤ)) (p ^ 3)).mp hz0
  push_cast at hd; exact hd

/-- 보조: 상자 `B0`에서의 단항식·`η` 좌표·아르키메데스 가중합 상계. -/
private lemma arch_weighted_sum_le {d : ℕ} {q : Fin (d + 1) → ℕ} (hq_pos : ∀ i, 0 < q i)
    {b : Fin (d + 1) → ℤ} {B L0 T0 : ℕ} (hB : 1 ≤ B) (hL0 : 1 ≤ L0)
    (hb : ∀ i, |b i| ≤ (B : ℤ))
    {L : Fin (d + 1) → ℕ} (hL_le : ∀ i, L i ≤ L0)
    (hL_log : ∀ i, (L i : ℝ) * Real.log (q i : ℝ) ≤ (L0 : ℝ))
    {S_box : Finset (Fin (d + 1) → ℕ)}
    (hS_box : ∀ lam ∈ S_box, ∀ i, lam i ≤ L i)
    {P : (Fin (d + 1) → ℕ) → ℤ} {H_P : ℝ} (hHP_nn : 0 ≤ H_P)
    (hP : ∀ lam ∈ S_box, (|P lam| : ℝ) ≤ H_P)
    {z_r : ℝ} (hz_nn : 0 ≤ z_r) {τ : Fin d → ℕ} (hτ : (∑ j : Fin d, τ j) ≤ T0) :
    ∑ lam ∈ S_box, (|P lam| : ℝ) *
      (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
      (monomProd q lam : ℝ) ^ z_r ≤
    ((L0 : ℝ) + 1) ^ (d + 1) * H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
      Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by
  have hcard_box : S_box.card ≤ (L0 + 1) ^ (d + 1) := by
    let B0 : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun _ => Finset.range (L0 + 1)
    have hsub : S_box ⊆ B0 := fun lam hlam =>
      Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (by have := hS_box lam hlam i; have := hL_le i; omega)
    calc S_box.card ≤ B0.card := Finset.card_le_card hsub
      _ = (L0 + 1) ^ (d + 1) := by
          dsimp only [B0]; rw [Fintype.card_piFinset]; simp
  have h2BL_ge1 : (1 : ℝ) ≤ 2 * (B : ℝ) * (L0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hL1 : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0
    nlinarith
  have hterm : ∀ lam ∈ S_box,
      (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ z_r ≤
      H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 * Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by
    intro lam hlam
    have hprod_eta : ∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j) ≤
        (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 := by
      have heach : ∀ j : Fin d, (|etaCoord b lam j| : ℝ) ≤ 2 * (B : ℝ) * (L0 : ℝ) := fun j => by
        have h1 : |etaCoord b lam j| ≤ 2 * (B : ℤ) * (L0 : ℤ) := by
          dsimp only [etaCoord]
          have hj_le : (lam j.castSucc : ℤ) ≤ (L0 : ℤ) := by
            exact_mod_cast le_trans (hS_box lam hlam j.castSucc) (hL_le j.castSucc)
          have hd_le : (lam (Fin.last d) : ℤ) ≤ (L0 : ℤ) := by
            exact_mod_cast le_trans (hS_box lam hlam (Fin.last d)) (hL_le (Fin.last d))
          have htri := abs_sub (b (Fin.last d) * (lam j.castSucc : ℤ))
            (b j.castSucc * (lam (Fin.last d) : ℤ))
          have hm1 : |b (Fin.last d) * (lam j.castSucc : ℤ)| ≤ (B : ℤ) * (L0 : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
            exact mul_le_mul (hb (Fin.last d)) hj_le (Nat.cast_nonneg _) (by omega)
          have hm2 : |b j.castSucc * (lam (Fin.last d) : ℤ)| ≤ (B : ℤ) * (L0 : ℤ) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
            exact mul_le_mul (hb j.castSucc) hd_le (Nat.cast_nonneg _) (by omega)
          linarith
        exact_mod_cast h1
      have hprod_step : ∀ s : Finset (Fin d),
          (∏ j ∈ s, (|etaCoord b lam j| : ℝ) ^ (τ j)) ≤
          ∏ j ∈ s, (2 * (B : ℝ) * (L0 : ℝ)) ^ (τ j) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (heach a) _) ih
            (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
      calc ∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)
          ≤ ∏ j : Fin d, (2 * (B : ℝ) * (L0 : ℝ)) ^ (τ j) := hprod_step Finset.univ
        _ = (2 * (B : ℝ) * (L0 : ℝ)) ^ (∑ j : Fin d, τ j) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 := pow_le_pow_right₀ h2BL_ge1 hτ
    have hmonom_le : (monomProd q lam : ℝ) ^ z_r ≤
        Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by
      have hR_pos : (0 : ℝ) < (monomProd q lam : ℝ) := by
        exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
      rw [← Real.exp_log (Real.rpow_pos_of_pos hR_pos z_r)]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_rpow hR_pos]
      have hlogR : Real.log (monomProd q lam : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) := by
        dsimp only [monomProd]
        rw [Nat.cast_prod, Real.log_prod fun i _ =>
          by rw [Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hq_pos i).ne')]
        calc ∑ i : Fin (d + 1), Real.log (((q i ^ lam i : ℕ) : ℝ))
            = ∑ i : Fin (d + 1), (lam i : ℝ) * Real.log (q i : ℝ) :=
              Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.log_pow]
          _ ≤ ∑ _i : Fin (d + 1), (L0 : ℝ) :=
              Finset.sum_le_sum fun i _ => le_trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_box lam hlam i)
                  (Real.log_nonneg (by exact_mod_cast hq_pos i)))
                (hL_log i)
          _ = ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc z_r * Real.log (monomProd q lam : ℝ)
          ≤ z_r * (((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := mul_le_mul_of_nonneg_left hlogR hz_nn
        _ = z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) := by ring
    exact mul_le_mul
      (mul_le_mul (hP lam hlam) hprod_eta (Finset.prod_nonneg fun _ _ => by positivity) hHP_nn)
      hmonom_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  calc ∑ lam ∈ S_box, (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ z_r
      ≤ ∑ _lam ∈ S_box, H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
          Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (S_box.card : ℝ) * (H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
          Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ))) := by simp
    _ ≤ ((L0 : ℝ) + 1) ^ (d + 1) * (H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
          Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcr : (S_box.card : ℝ) ≤ (((L0 + 1) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_box
        push_cast at hcr; exact hcr
    _ = ((L0 : ℝ) + 1) ^ (d + 1) * H_P * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
          Real.exp (z_r * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by ring

/-- **매개변수 묶음 구조체 (`SingleExpParams`)**:
모든 매개변수 부등식을 한 번에 증명하고 `whnf` 전개를 차단한다. -/
private structure SingleExpParams (d : ℕ) where
  L0 : ℕ
  L : Fin (d + 1) → ℕ
  K_halve : ℕ
  R : ℕ
  δ : ℕ
  T0 : ℕ
  U_log : ℕ
  h0 : ℕ


/-- 보조: 모든 `x > 0`에 대해 `Real.log x ≤ x`. -/
private lemma real_log_le_self_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- 보조: 실수 유한곱이 모두 `1` 이상이면 곱도 `1` 이상이다. -/
private lemma real_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- 보조: `SingleExpParams`의 구체적 구성자 (전개 차단용). -/
private noncomputable def mkSingleExpParams {d : ℕ} (p ℓ B : ℕ)
    (q : Fin (d + 1) → ℕ) : SingleExpParams d :=
  let n : ℕ := d + 1
  let Omega : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ)
  let A_c : Fin (d + 1) → ℝ := fun i => max (Real.log (q i : ℝ)) 1
  let Omega1 : ℝ := ∏ i : Fin (d + 1), A_c i
  let W0 : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Omega + 2) + Real.log ((p : ℝ) + 2) + 4
  let L0 : ℕ := Nat.ceil ((p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * n + 10) *
    (n : ℝ) ^ (4 * n + 5) * W0 ^ (2 * n + 4))
  let L : Fin (d + 1) → ℕ := fun i => Nat.floor ((L0 : ℝ) / A_c i)
  let K_halve : ℕ := Nat.ceil (30 * (n : ℝ) ^ 2 * W0) + 10
  let R : ℕ := n * (Nat.log 2 ℓ + 1) + 10
  let δ : ℕ := 100 * n * L0
  let T0 : ℕ := 4 * K_halve * (R + 2) * δ
  let U_log : ℕ := Nat.ceil (25 * (n : ℝ) ^ 2 * W0)
  let h0 : ℕ := 200 * K_halve * (R + 2) * U_log + 64
  ⟨L0, L, K_halve, R, δ, T0, U_log, h0⟩

-- Algebraic verification of parameter bounds for SingleExpParams
set_option maxHeartbeats 1200000 in
/-- 보조정리 28B.13a: 불투명(existential) `SingleExpParams` 존재성 및 7대 매개변수 부등식. -/
private lemma exists_singleExpParams {d p ℓ B : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hℓ : ℓ.Prime) (hℓ_ub : (ℓ : ℝ) ≤ coprimePrimeBound p) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime) :
    ∃ P : SingleExpParams d,
      1 ≤ P.L0 ∧ 16 ≤ P.h0 ∧ 1 ≤ P.δ ∧ 1 ≤ P.K_halve ∧
      (∀ i, P.L i ≤ P.L0) ∧
      (∀ i, (P.L i : ℝ) * Real.log (q i : ℝ) ≤ (P.L0 : ℝ)) ∧
      2 * P.h0 * (P.T0 + 1) ^ d * p ^ 3 ≤ ∏ i : Fin (d + 1), (P.L i + 1) ∧
      P.L0 < ℓ ^ P.K_halve ∧
      1024 * ℓ ^ (d + 1) ≤ 2 ^ P.R ∧
      P.K_halve * (P.R + 2) * P.δ ≤ P.T0 ∧
      (∀ (h : ℕ) (z_r : ℝ), P.h0 ≤ h → 0 ≤ z_r → z_r ≤ 2 * (h : ℝ) →
        2 * ((d + 1 : ℕ) : ℝ) * Real.log ((P.L0 : ℝ) + 1) + 2 +
          2 * (P.T0 : ℝ) * Real.log (2 * (B : ℝ) * (P.L0 : ℝ)) +
          ((P.h0 : ℝ) + z_r) * ((d + 1 : ℕ) : ℝ) * (P.L0 : ℝ) <
          (((h * P.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) ∧
      (∀ (z_r : ℝ), 0 ≤ z_r → z_r ≤ (P.h0 : ℝ) →
        ((ℓ ^ (d + 1) : ℕ) : ℝ) *
          (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((P.L0 : ℝ) + 1) + 2 +
            2 * (P.T0 : ℝ) * Real.log (2 * (B : ℝ) * (P.L0 : ℝ)) +
            ((P.h0 : ℝ) + z_r) * ((d + 1 : ℕ) : ℝ) * (P.L0 : ℝ)) <
          ((((2 ^ P.R * P.h0) * P.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) ∧
      (2 * ((2 ^ P.R * P.h0 * P.δ + 2 : ℕ) : ℝ) + 2 * (Nat.log 2 (2 * B) : ℝ) + 4) ≤
        singleExpPadicBakerExpr p q B := by
  set nr : ℝ := ((d + 1 : ℕ) : ℝ)
  have hnr2 : (2 : ℝ) ≤ nr := by dsimp only [nr]; exact_mod_cast (by omega : 2 ≤ d + 1)
  have hnr_pos : 0 < nr := by linarith only [hnr2]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
  have hBr : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith only [hBr]
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.7 : ℝ) := by linarith [Real.log_two_lt_d9]
  set Omega : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ) with hOm_def
  set A_c : Fin (d + 1) → ℝ := fun i => max (Real.log (q i : ℝ)) 1
  set Omega1 : ℝ := ∏ i : Fin (d + 1), A_c i with hOm1_def
  have hlogq_ge : ∀ i : Fin (d + 1), (0.69 : ℝ) ≤ Real.log (q i : ℝ) := fun i => by
    have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2]
  have hOm_pos : 0 < Omega := Finset.prod_pos fun i _ => by linarith [hlogq_ge i]
  have hAc_ge1 : ∀ i : Fin (d + 1), 1 ≤ A_c i := fun i => le_max_right _ _
  have hAc_le : ∀ i : Fin (d + 1), A_c i ≤ 2 * Real.log (q i : ℝ) := fun i =>
    max_le (by linarith [hlogq_ge i]) (by linarith [hlogq_ge i])
  have hOm1_ge1 : 1 ≤ Omega1 := real_one_le_prod Finset.univ A_c (fun i _ => hAc_ge1 i)
  have hOm1_pos : 0 < Omega1 := by linarith only [hOm1_ge1]
  have hOm1_le : Omega1 ≤ (2 : ℝ) ^ (d + 1) * Omega := by
    have hstep : ∀ s : Finset (Fin (d + 1)),
        (∏ i ∈ s, A_c i) ≤ ∏ i ∈ s, (2 * Real.log (q i : ℝ)) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        exact mul_le_mul (hAc_le a) ih
          (Finset.prod_nonneg fun i _ => le_trans zero_le_one (hAc_ge1 i))
          (by linarith [hlogq_ge a])
    calc Omega1 ≤ ∏ i : Fin (d + 1), (2 * Real.log (q i : ℝ)) := hstep Finset.univ
      _ = (2 : ℝ) ^ (d + 1) * Omega := by rw [Finset.prod_mul_distrib, Finset.prod_const]; simp [Omega]
  set W0 : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Omega + 2) + Real.log ((p : ℝ) + 2) + 4 with hW0_def
  have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hlogOm_nn : 0 ≤ Real.log (Omega + 2) := Real.log_nonneg (by linarith)
  have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hW0_ge4 : 4 ≤ W0 := by dsimp only [W0]; linarith
  have hW0_pos : 0 < W0 := by linarith only [hW0_ge4]
  have hlogp_le_W0 : Real.log (p : ℝ) ≤ W0 := by
    have := Real.log_le_log (by linarith : (0 : ℝ) < (p : ℝ)) (by linarith : (p : ℝ) ≤ (p : ℝ) + 2)
    dsimp only [W0]; linarith
  have hlogB_le_W0 : Real.log (B : ℝ) ≤ W0 := by
    have := Real.log_le_log (by linarith : (0 : ℝ) < (B : ℝ)) (by linarith : (B : ℝ) ≤ (B : ℝ) + 2)
    dsimp only [W0]; linarith
  have hlogOm_le_W0 : Real.log Omega ≤ W0 := by
    have := Real.log_le_log hOm_pos (by linarith only [hOm_pos] : Omega ≤ Omega + 2)
    dsimp only [W0]; linarith only [this, hlogB_nn, hlogp_nn]
  -- 선형 보조 부등식 5개 (n ≥ 2, W0 ≥ 4)
  have hn2_ge4 : (4 : ℝ) ≤ nr ^ 2 := by nlinarith only [hnr2]
  have hnW_16 : (16 : ℝ) ≤ nr ^ 2 * W0 := by nlinarith only [hn2_ge4, hW0_ge4]
  have hnW_W : 4 * W0 ≤ nr ^ 2 * W0 := by nlinarith only [hn2_ge4, hW0_ge4]
  have hnW_n : 8 * nr ≤ nr ^ 2 * W0 := by nlinarith only [hnr2, hW0_ge4]
  have hnW_n2 : 4 * nr ^ 2 ≤ nr ^ 2 * W0 := by nlinarith only [hn2_ge4, hW0_ge4]
  have hnW_nW : 2 * nr * W0 ≤ nr ^ 2 * W0 := by
    have h2n : 2 * nr ≤ nr ^ 2 := by nlinarith only [hnr2]
    nlinarith only [h2n, hW0_ge4]
  have hcpb_le : coprimePrimeBound p ≤ 400 * W0 ^ 2 := by
    dsimp only [coprimePrimeBound]
    have hp4_le : Real.log ((p : ℝ) + 4) ≤ W0 := by
      have h1 : (p : ℝ) + 4 ≤ 2 * ((p : ℝ) + 2) := by linarith only [hp2]
      have h2 := Real.log_le_log (by linarith only [hp2] : (0 : ℝ) < (p : ℝ) + 4) h1
      rw [Real.log_mul (by norm_num) (by linarith only [hp2])] at h2
      dsimp only [W0]; linarith only [h2, hlog2_lt, hlogB_nn, hlogOm_nn]
    have hll_nn : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
      Real.log_nonneg (by linarith only [Real.log_nonneg (by linarith only [hp2] : (1 : ℝ) ≤ (p : ℝ) + 4)])
    have hll_le : Real.log (Real.log ((p : ℝ) + 4) + 2) ≤ W0 + 2 := by
      have hpos : 0 < Real.log ((p : ℝ) + 4) + 2 := by
        have hnn : 0 ≤ Real.log ((p : ℝ) + 4) := Real.log_nonneg (by linarith only [hp2])
        linarith only [hnn]
      linarith only [real_log_le_self_pos hpos, hp4_le]
    have hlogp2_le : Real.log ((p : ℝ) + 2) ≤ W0 := by
      dsimp only [W0]; linarith only [hlogB_nn, hlogOm_nn]
    nlinarith only [hll_nn, hll_le, hlogp_nn, hlogp2_le, hW0_ge4]
  have hℓ_le_400 : (ℓ : ℝ) ≤ 400 * W0 ^ 2 := le_trans hℓ_ub hcpb_le
  set L0_real : ℝ :=
    (p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4) with hL0r_def
  have hL0r_ge : (2 : ℝ) ^ 4 ≤ L0_real := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hp2])
    have h2 : (1 : ℝ) ≤ nr ^ (4 * (d + 1) + 5) := one_le_pow₀ (by linarith only [hnr2])
    have h3 : (1 : ℝ) ≤ W0 ^ (2 * (d + 1) + 4) := one_le_pow₀ (by linarith only [hW0_ge4])
    have h4 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (28 * (d + 1) + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm1 : (1 : ℝ) ≤ (p : ℝ) ^ 3 * Omega1 := by nlinarith only [h1, hOm1_ge1]
    have hm2 : (2 : ℝ) ^ 4 ≤ (p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * (d + 1) + 10) := by
      calc (2 : ℝ) ^ 4 = 1 * (2 : ℝ) ^ 4 := (one_mul _).symm
        _ ≤ (p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * (d + 1) + 10) :=
          mul_le_mul hm1 h4 (by positivity) (by positivity)
    have hm3 : (2 : ℝ) ^ 4 ≤ (p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) := by
      calc (2 : ℝ) ^ 4 = (2 : ℝ) ^ 4 * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul hm2 h2 zero_le_one (by positivity)
    calc (2 : ℝ) ^ 4 = (2 : ℝ) ^ 4 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hm3 h3 zero_le_one (by positivity)
  set L0 : ℕ := Nat.ceil L0_real
  have hL0r_le_L0 : L0_real ≤ (L0 : ℝ) := Nat.le_ceil _
  have hL0_ge : 2 ^ 4 ≤ L0 := by
    have h1 : ((2 ^ 4 : ℕ) : ℝ) ≤ (L0 : ℝ) := by
      calc ((2 ^ 4 : ℕ) : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ L0_real := hL0r_ge
        _ ≤ (L0 : ℝ) := hL0r_le_L0
    exact_mod_cast h1
  have hL0_pos : 1 ≤ L0 := le_trans (by norm_num : 1 ≤ 2 ^ 4) hL0_ge
  have hL0_le : (L0 : ℝ) + 1 ≤ 2 * L0_real := by
    have hceil : (L0 : ℝ) < L0_real + 1 := Nat.ceil_lt_add_one (by linarith only [hL0r_ge])
    linarith only [hceil, hL0r_ge]
  set L : Fin (d + 1) → ℕ := fun i => Nat.floor ((L0 : ℝ) / A_c i)
  have hL_le_L0 : ∀ i, L i ≤ L0 := fun i =>
    Nat.floor_le_of_le (div_le_self (Nat.cast_nonneg _) (hAc_ge1 i))
  have hL_log_L0 : ∀ i, (L i : ℝ) * Real.log (q i : ℝ) ≤ (L0 : ℝ) := fun i => by
    have h1 : (Nat.floor ((L0 : ℝ) / A_c i) : ℝ) ≤ (L0 : ℝ) / A_c i :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (by linarith only [hAc_ge1 i]))
    have hAc_pos : 0 < A_c i := by linarith only [hAc_ge1 i]
    calc (Nat.floor ((L0 : ℝ) / A_c i) : ℝ) * Real.log (q i : ℝ)
        ≤ ((L0 : ℝ) / A_c i) * A_c i :=
          mul_le_mul h1 (le_max_left _ _) (by linarith only [hlogq_ge i]) (div_nonneg (Nat.cast_nonneg _) hAc_pos.le)
      _ = (L0 : ℝ) := div_mul_cancel₀ _ hAc_pos.ne'
  have hprod_ge : (L0 : ℝ) ^ (d + 1) / Omega1 ≤ ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
    push_cast
    have hdiv_eq : (L0 : ℝ) ^ (d + 1) / Omega1 = ∏ i : Fin (d + 1), ((L0 : ℝ) / A_c i) := by
      dsimp only [Omega1]; rw [Finset.prod_div_distrib, Finset.prod_const]; simp
    rw [hdiv_eq]
    have hstep : ∀ s : Finset (Fin (d + 1)),
        (∏ i ∈ s, ((L0 : ℝ) / A_c i)) ≤ ∏ i ∈ s, ((L i : ℝ) + 1) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        exact mul_le_mul (Nat.lt_floor_add_one _).le ih
          (Finset.prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (by linarith only [hAc_ge1 i]))
          (by positivity)
    exact hstep Finset.univ
  set K_halve : ℕ := Nat.ceil (30 * nr ^ 2 * W0) + 10
  have hK_ge_30 : 30 * nr ^ 2 * W0 + 10 ≤ (K_halve : ℝ) := by
    dsimp only [K_halve]; push_cast; linarith only [Nat.le_ceil (30 * nr ^ 2 * W0)]
  have hK_le : (K_halve : ℝ) ≤ 32 * nr ^ 2 * W0 := by
    have hc : ((Nat.ceil (30 * nr ^ 2 * W0) : ℕ) : ℝ) < 30 * nr ^ 2 * W0 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [K_halve]; push_cast; linarith only [hc, hnW_16]
  have hK_pos : 1 ≤ K_halve := by dsimp only [K_halve]; omega
  set R : ℕ := (d + 1) * (Nat.log 2 ℓ + 1) + 10 with hR_def
  set δ : ℕ := 100 * (d + 1) * L0 with hδ_def
  set T0 : ℕ := 4 * K_halve * (R + 2) * δ with hT0_def
  set U_log : ℕ := Nat.ceil (25 * nr ^ 2 * W0)
  have hU_ge_25 : 25 * nr ^ 2 * W0 ≤ (U_log : ℝ) := Nat.le_ceil _
  have hU_le : (U_log : ℝ) ≤ 26 * nr ^ 2 * W0 := by
    have hc : (U_log : ℝ) < 25 * nr ^ 2 * W0 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hc, hnW_16]
  set h0 : ℕ := 200 * K_halve * (R + 2) * U_log + 64 with hh0_def
  have hδ_pos : 1 ≤ δ := by
    rw [hδ_def]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hL0_pos
  have hh0_16 : 16 ≤ h0 := by rw [hh0_def]; omega
  -- 모든 12중 set 본체를 소거하여 isDefEq/whnf 폭주를 원천 차단!
  clear_value Omega Omega1 W0 L0_real L0 L K_halve R δ T0 U_log h0
  -- 핵심 로그 상계: log(L0 + 1) ≤ 20 * nr^2 * W0
  have hlogL0 : Real.log ((L0 : ℝ) + 1) ≤ 20 * nr ^ 2 * W0 := by
    have hL0r_pos : 0 < L0_real := lt_of_lt_of_le (by norm_num) hL0r_ge
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (L0 : ℝ) + 1) hL0_le
    rw [Real.log_mul (by norm_num) hL0r_pos.ne'] at h1
    have hlog_Om1 : Real.log Omega1 ≤ nr * Real.log 2 + W0 := by
      have h := Real.log_le_log (by linarith only [hOm1_ge1] : 0 < Omega1) hOm1_le
      rw [Real.log_mul (pow_ne_zero _ (by norm_num)) hOm_pos.ne', Real.log_pow] at h
      dsimp only [nr]; linarith only [h, hlogOm_le_W0]
    have hlog_L0r : Real.log L0_real =
        3 * Real.log (p : ℝ) + Real.log Omega1 +
          (28 * nr + 10) * Real.log 2 +
          (4 * nr + 5) * Real.log nr +
          (2 * nr + 4) * Real.log W0 := by
      have hp3_ne : (p : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (by linarith only [hp2])
      have hOm1_ne : Omega1 ≠ 0 := by linarith only [hOm1_ge1]
      have h2p_ne : (2 : ℝ) ^ (28 * (d + 1) + 10) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hnp_ne : nr ^ (4 * (d + 1) + 5) ≠ 0 := pow_ne_zero _ (by linarith only [hnr2])
      have hWp_ne : W0 ^ (2 * (d + 1) + 4) ≠ 0 := pow_ne_zero _ (by linarith only [hW0_ge4])
      rw [hL0r_def]
      rw [Real.log_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hp3_ne hOm1_ne) h2p_ne) hnp_ne) hWp_ne,
          Real.log_mul (mul_ne_zero (mul_ne_zero hp3_ne hOm1_ne) h2p_ne) hnp_ne,
          Real.log_mul (mul_ne_zero hp3_ne hOm1_ne) h2p_ne,
          Real.log_mul hp3_ne hOm1_ne,
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      dsimp only [nr]; push_cast; ring
    have hlogn : Real.log nr ≤ nr := real_log_le_self_pos (by linarith only [hnr2])
    have hlogW : Real.log W0 ≤ W0 := real_log_le_self_pos (by linarith only [hW0_ge4])
    rw [hlog_L0r] at h1
    have hmul_n : (4 * nr + 5) * Real.log nr ≤ 4 * nr ^ 2 + 5 * nr := by
      have := mul_le_mul_of_nonneg_left hlogn (by linarith only [hnr2] : (0 : ℝ) ≤ 4 * nr + 5)
      linarith only [this]
    have hmul_W : (2 * nr + 4) * Real.log W0 ≤ 2 * nr * W0 + 4 * W0 := by
      have := mul_le_mul_of_nonneg_left hlogW (by linarith only [hnr2] : (0 : ℝ) ≤ 2 * nr + 4)
      linarith only [this]
    have hmul_2 : (28 * nr + 10) * Real.log 2 ≤ 20 * nr + 7 := by
      have hlog2 : Real.log 2 ≤ 0.7 := by linarith only [Real.log_two_lt_d9]
      nlinarith only [hnr2, hlog2]
    have hmul_n2 : nr * Real.log 2 ≤ nr := by
      have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      nlinarith only [hnr2, hlog2]
    linarith only [h1, hlog_Om1, hlogp_le_W0, hlog2_lt, hmul_n, hmul_W, hmul_2, hmul_n2,
      hnW_16, hnW_W, hnW_n, hnW_n2, hnW_nW]
  have hlog2BL : Real.log (2 * (B : ℝ) * (L0 : ℝ)) ≤ (U_log : ℝ) := by
    have hL0r_1 : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0_pos
    have h1 : Real.log (2 * (B : ℝ) * (L0 : ℝ)) = Real.log 2 + Real.log (B : ℝ) + Real.log (L0 : ℝ) := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) (by linarith only [hBr])) (by linarith only [hL0r_1]),
          Real.log_mul (by norm_num) (by linarith only [hBr])]
    have h2 : Real.log (L0 : ℝ) ≤ Real.log ((L0 : ℝ) + 1) :=
      Real.log_le_log (by linarith only [hL0r_1]) (by linarith only [hL0r_1])
    linarith only [h1, h2, hlog2_lt, hlogB_le_W0, hlogL0, hU_ge_25, hnW_16, hnW_W]
  have hR_le : ((R + 2 : ℕ) : ℝ) ≤ 8 * nr * W0 := by
    have hlog2_ell : (Nat.log 2 ℓ : ℝ) * Real.log 2 ≤ Real.log (ℓ : ℝ) := by
      have hp_le : ((2 ^ Nat.log 2 ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 hℓ.ne_zero
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 ℓ : ℕ) : ℝ)) hp_le
      push_cast at h; rwa [Real.log_pow] at h
    have hlog_ell : Real.log (ℓ : ℝ) ≤ 7 + 2 * W0 := by
      have h1 := Real.log_le_log (by exact_mod_cast hℓ.pos : (0 : ℝ) < (ℓ : ℝ)) hℓ_le_400
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hW0_pos.ne'), Real.log_pow] at h1
      push_cast at h1
      have h400 : Real.log 400 ≤ 7 := by
        have hlt : (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 400) hlt
        rw [Real.log_pow] at this; push_cast at this; linarith only [this, hlog2_lt]
      have hlogW : Real.log W0 ≤ W0 := real_log_le_self_pos (by linarith only [hW0_ge4])
      linarith only [h1, h400, hlogW]
    have hnl : (Nat.log 2 ℓ : ℝ) + 1 ≤ 6 * W0 := by nlinarith only [hlog2_ell, hlog_ell, hlog2_gt, hW0_ge4]
    have h12 : (12 : ℝ) ≤ 2 * nr * W0 := by nlinarith only [hnr2, hW0_ge4]
    have hmul : nr * ((Nat.log 2 ℓ : ℝ) + 1) ≤ 6 * nr * W0 := by
      have := mul_le_mul_of_nonneg_left hnl (by linarith only [hnr2] : (0 : ℝ) ≤ nr)
      linarith only [this]
    have hReq : ((R + 2 : ℕ) : ℝ) = nr * ((Nat.log 2 ℓ : ℝ) + 1) + 12 := by
      rw [hR_def]; dsimp only [nr]; push_cast; ring
    linarith only [hmul, h12, hReq]
  have hKR_le : (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ 256 * nr ^ 3 * W0 ^ 2 := by
    have h := mul_le_mul hK_le hR_le (by positivity) (by positivity)
    have heq : (32 * nr ^ 2 * W0) * (8 * nr * W0) = 256 * nr ^ 3 * W0 ^ 2 := by ring
    linarith only [h, heq]
  have hh0_le : (h0 : ℝ) ≤ (2 : ℝ) ^ 24 * nr ^ 5 * W0 ^ 3 := by
    have h2 : (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) ≤ 6656 * nr ^ 5 * W0 ^ 3 := by
      have h := mul_le_mul hKR_le hU_le (by positivity) (by positivity)
      have heq : 256 * nr ^ 3 * W0 ^ 2 * (26 * nr ^ 2 * W0) = 6656 * nr ^ 5 * W0 ^ 3 := by ring
      linarith only [h, heq]
    have h64 : (64 : ℝ) ≤ nr ^ 5 * W0 ^ 3 := by
      have h1 : (32 : ℝ) ≤ nr ^ 5 := by
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ nr ^ 5 := pow_le_pow_left₀ (by norm_num) hnr2 5
      have h2' : (64 : ℝ) ≤ W0 ^ 3 := by
        calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
          _ ≤ W0 ^ 3 := pow_le_pow_left₀ (by norm_num) hW0_ge4 3
      nlinarith only [h1, h2']
    have hh0_eq : (h0 : ℝ) = 200 * ((K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ)) + 64 := by
      rw [hh0_def]; push_cast; ring
    linarith only [h2, h64, hh0_eq]
  refine ⟨⟨L0, L, K_halve, R, δ, T0, U_log, h0⟩, hL0_pos, hh0_16, hδ_pos, hK_pos, hL_le_L0, hL_log_L0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Siegel: 2 * h0 * (T0 + 1)^d * p^3 ≤ ∏ (L i + 1)
    have hT0_over_L0 : ((T0 : ℝ) + 1) ≤ ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) * (L0 : ℝ) := by
      have hT0_eq : (T0 : ℝ) = (400 * nr * ((K_halve : ℝ) * ((R + 2 : ℕ) : ℝ))) * (L0 : ℝ) := by
        rw [hT0_def, hδ_def]; dsimp only [nr]; push_cast; ring
      have h1 : 400 * nr * ((K_halve : ℝ) * ((R + 2 : ℕ) : ℝ)) ≤ 102400 * nr ^ 4 * W0 ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hKR_le (by linarith only [hnr2] : (0 : ℝ) ≤ 400 * nr)
        have heq : 400 * nr * (256 * nr ^ 3 * W0 ^ 2) = 102400 * nr ^ 4 * W0 ^ 2 := by ring
        linarith only [h, heq]
      have hL0_1 : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0_pos
      have h102 : 102400 * nr ^ 4 * W0 ^ 2 + 1 ≤ (2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2 := by
        have h1' : (1 : ℝ) ≤ nr ^ 4 * W0 ^ 2 := by
          have ha : (1 : ℝ) ≤ nr ^ 4 := one_le_pow₀ (by linarith only [hnr2])
          have hb : (1 : ℝ) ≤ W0 ^ 2 := one_le_pow₀ (by linarith only [hW0_ge4])
          nlinarith only [ha, hb]
        linarith only [h1']
      have hm1 : (T0 : ℝ) ≤ (102400 * nr ^ 4 * W0 ^ 2) * (L0 : ℝ) := by
        rw [hT0_eq]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L0)
      have hm2 : (102400 * nr ^ 4 * W0 ^ 2 + 1) * (L0 : ℝ) ≤
          ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) * (L0 : ℝ) :=
        mul_le_mul_of_nonneg_right h102 (Nat.cast_nonneg L0)
      linarith only [hm1, hm2, hL0_1]
    have hsieg_r : ((2 * h0 * (T0 + 1) ^ d * p ^ 3 : ℕ) : ℝ) ≤ ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
      have hLHS_le : ((2 * h0 * (T0 + 1) ^ d * p ^ 3 : ℕ) : ℝ) * Omega1 ≤ (L0 : ℝ) ^ (d + 1) := by
        push_cast
        have hTd : ((T0 : ℝ) + 1) ^ d ≤ ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) ^ d * (L0 : ℝ) ^ d := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hT0_over_L0 d
        have hfactor : 2 * (h0 : ℝ) * ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) ^ d * (p : ℝ) ^ 3 * Omega1 ≤ (L0 : ℝ) := by
          have hpow_d : ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) ^ d =
              (2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          rw [hpow_d]
          have hsub : 2 * (h0 : ℝ) * ((2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d)) ≤
              (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh0_le (by norm_num : (0 : ℝ) ≤ 2))
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d))
            have e1 : (2 : ℝ) * (2 : ℝ) ^ 24 * (2 : ℝ) ^ (18 * d) = (2 : ℝ) ^ (18 * d + 25) := by
              rw [← pow_succ', ← pow_add]; congr 1; omega
            have e2 : nr ^ 5 * nr ^ (4 * d) = nr ^ (4 * d + 5) := by
              rw [← pow_add]; congr 1; omega
            have e3 : W0 ^ 3 * W0 ^ (2 * d) = W0 ^ (2 * d + 3) := by
              rw [← pow_add]; congr 1; omega
            have hrew : 2 * ((2 : ℝ) ^ 24 * nr ^ 5 * W0 ^ 3) *
                ((2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d)) =
                (2 : ℝ) ^ (18 * d + 25) * nr ^ (4 * d + 5) * W0 ^ (2 * d + 3) := by
              calc 2 * ((2 : ℝ) ^ 24 * nr ^ 5 * W0 ^ 3) *
                    ((2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d))
                  = ((2 : ℝ) * (2 : ℝ) ^ 24 * (2 : ℝ) ^ (18 * d)) *
                    (nr ^ 5 * nr ^ (4 * d)) * (W0 ^ 3 * W0 ^ (2 * d)) := by ring
                _ = _ := by rw [e1, e2, e3]
            rw [hrew] at h1
            refine le_trans h1 ?_
            have hp2' : (2 : ℝ) ^ (18 * d + 25) ≤ (2 : ℝ) ^ (28 * (d + 1) + 10) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hpn' : nr ^ (4 * d + 5) ≤ nr ^ (4 * (d + 1) + 5) :=
              pow_le_pow_right₀ (by linarith only [hnr2]) (by omega)
            have hpW' : W0 ^ (2 * d + 3) ≤ W0 ^ (2 * (d + 1) + 4) :=
              pow_le_pow_right₀ (by linarith only [hW0_ge4]) (by omega)
            exact mul_le_mul (mul_le_mul hp2' hpn' (by positivity) (by positivity)) hpW'
              (by positivity) (by positivity)
          have hmul_pO := mul_le_mul_of_nonneg_right hsub
            (mul_nonneg (pow_nonneg (by linarith only [hp2]) 3) (by linarith only [hOm1_ge1]))
          have hL0r_eq : ((2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4)) *
              ((p : ℝ) ^ 3 * Omega1) = L0_real := by rw [hL0r_def]; ring
          have hassoc : 2 * (h0 : ℝ) * ((2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d)) * ((p : ℝ) ^ 3 * Omega1) =
              2 * (h0 : ℝ) * ((2 : ℝ) ^ (18 * d) * nr ^ (4 * d) * W0 ^ (2 * d)) * (p : ℝ) ^ 3 * Omega1 := by ring
          linarith only [hmul_pO, hL0r_le_L0, hL0r_eq, hassoc]
        rw [pow_succ' (L0 : ℝ) d]
        have hm1 := mul_le_mul_of_nonneg_left hTd (by positivity : (0 : ℝ) ≤ 2 * (h0 : ℝ))
        have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3 * Omega1)
        have hm3 := mul_le_mul_of_nonneg_right hfactor (by positivity : (0 : ℝ) ≤ (L0 : ℝ) ^ d)
        calc 2 * (h0 : ℝ) * ((T0 : ℝ) + 1) ^ d * (p : ℝ) ^ 3 * Omega1
            = (2 * (h0 : ℝ) * ((T0 : ℝ) + 1) ^ d) * ((p : ℝ) ^ 3 * Omega1) := by ring
          _ ≤ (2 * (h0 : ℝ) * (((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) ^ d * (L0 : ℝ) ^ d)) *
                ((p : ℝ) ^ 3 * Omega1) := hm2
          _ = (2 * (h0 : ℝ) * ((2 : ℝ) ^ 18 * nr ^ 4 * W0 ^ 2) ^ d * (p : ℝ) ^ 3 * Omega1) *
                (L0 : ℝ) ^ d := by ring
          _ ≤ (L0 : ℝ) * (L0 : ℝ) ^ d := hm3
      exact le_trans ((le_div_iff₀ (by linarith only [hOm1_ge1] : (0 : ℝ) < Omega1)).mpr hLHS_le) hprod_ge
    exact_mod_cast hsieg_r
  · -- (2) L0 < ℓ ^ K_halve
    have hlt : Real.log ((L0 : ℝ) + 1) < (K_halve : ℝ) * Real.log 2 := by
      nlinarith only [hlogL0, hK_ge_30, hlog2_gt, hnW_16]
    have hexp : (L0 : ℝ) + 1 < (2 : ℝ) ^ K_halve := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (L0 : ℝ) + 1),
          ← Real.rpow_natCast (2 : ℝ) K_halve, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_exp.mpr (by linarith only [hlt])
    have h2K : L0 < 2 ^ K_halve := by
      have : (L0 : ℝ) < ((2 ^ K_halve : ℕ) : ℝ) := by push_cast; linarith only [hexp]
      exact_mod_cast this
    exact lt_of_lt_of_le h2K (Nat.pow_le_pow_left hℓ.two_le K_halve)
  · -- (3) 1024 * ℓ ^ (d + 1) ≤ 2 ^ R
    have hℓ_lt : ℓ < 2 ^ (Nat.log 2 ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
    have hpow : ℓ ^ (d + 1) ≤ 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hℓ_lt.le (d + 1)
    calc 1024 * ℓ ^ (d + 1)
        ≤ 1024 * 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1)) := Nat.mul_le_mul_left 1024 hpow
      _ = 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1) + 10) := by rw [pow_add]; ring
      _ = 2 ^ R := by rw [hR_def]
  · -- (4) K_halve * (R + 2) * δ ≤ T0
    rw [hT0_def]
    have h1 : 1 * (K_halve * (R + 2) * δ) ≤ 4 * (K_halve * (R + 2) * δ) :=
      Nat.mul_le_mul_right _ (by norm_num)
    linarith only [h1]
  · -- (5) Phase 1 / Phase 3 통합 아르키메데스 부등식
    intro h z_r hh hz0 hz_le
    have hhr : (h0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hlogp_ge : (0.69 : ℝ) ≤ Real.log (p : ℝ) := by
      linarith only [hlog2_gt, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2]
    have hT0_term : 2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) ≤ 0.04 * (h : ℝ) * (δ : ℝ) := by
      have h1 : 2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) ≤ 2 * (T0 : ℝ) * (U_log : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2BL (by positivity)
      have h2 : 2 * (T0 : ℝ) * (U_log : ℝ) = 8 * (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) * (δ : ℝ) := by
        rw [hT0_def]; push_cast; ring
      have h3 : 200 * (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) ≤ (h0 : ℝ) := by
        rw [hh0_def]; push_cast; linarith only []
      have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, h3, hhr, hδ_nn]
    have hZ_term : ((h0 : ℝ) + z_r) * nr * (L0 : ℝ) ≤ 0.03 * (h : ℝ) * (δ : ℝ) := by
      have hδ_eq : (δ : ℝ) = 100 * nr * (L0 : ℝ) := by rw [hδ_def]; dsimp only [nr]; push_cast; ring
      have hnrL_nn : (0 : ℝ) ≤ nr * (L0 : ℝ) := by positivity
      nlinarith only [hhr, hz_le, hδ_eq, hnrL_nn]
    have hC_term : 2 * nr * Real.log ((L0 : ℝ) + 1) + 2 ≤ 0.01 * (h : ℝ) * (δ : ℝ) := by
      have h1 : 2 * nr * Real.log ((L0 : ℝ) + 1) ≤ 40 * nr ^ 3 * W0 := by
        have := mul_le_mul_of_nonneg_left hlogL0 (by linarith only [hnr2] : (0 : ℝ) ≤ 2 * nr)
        linarith only [this]
      have h2 : 40 * nr ^ 3 * W0 ≤ 2 * nr * (K_halve : ℝ) := by
        have hK_ge : 30 * nr ^ 2 * W0 ≤ (K_halve : ℝ) := by linarith only [hK_ge_30]
        have hm := mul_le_mul_of_nonneg_left hK_ge (by linarith only [hnr2] : (0 : ℝ) ≤ 2 * nr)
        have hpos : (0 : ℝ) ≤ nr ^ 3 * W0 := by positivity
        linarith only [hm, hpos]
      have h3 : (K_halve : ℝ) ≤ (h0 : ℝ) := by
        have hR1 : (1 : ℝ) ≤ ((R + 2 : ℕ) : ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) R]
        have hU1 : (1 : ℝ) ≤ (U_log : ℝ) :=
          le_trans (by linarith only [hnW_16] : (1 : ℝ) ≤ 25 * nr ^ 2 * W0) hU_ge_25
        have hRU : (1 : ℝ) ≤ ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) := by nlinarith only [hR1, hU1]
        have hK_nn : (0 : ℝ) ≤ (K_halve : ℝ) := Nat.cast_nonneg _
        have hKR : (K_halve : ℝ) ≤ (K_halve : ℝ) * (((R + 2 : ℕ) : ℝ) * (U_log : ℝ)) := by
          nlinarith only [hRU, hK_nn]
        have hh0_eq : (h0 : ℝ) = 200 * ((K_halve : ℝ) * (((R + 2 : ℕ) : ℝ) * (U_log : ℝ))) + 64 := by
          rw [hh0_def]; push_cast; ring
        linarith only [hKR, hh0_eq, hK_nn]
      have hδ_ge : 1000 * nr ≤ (δ : ℝ) := by
        have hL10 : (10 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast le_trans (by norm_num : 10 ≤ 2 ^ 4) hL0_ge
        have hδ_eq : (δ : ℝ) = 100 * nr * (L0 : ℝ) := by rw [hδ_def]; dsimp only [nr]; push_cast; ring
        nlinarith only [hL10, hδ_eq, hnr2]
      have hh_ge64 : (64 : ℝ) ≤ (h : ℝ) := by
        have h64 : (64 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast (by rw [hh0_def]; omega : 64 ≤ h0)
        linarith only [h64, hhr]
      have hKh_nn : (0 : ℝ) ≤ (K_halve : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, h3, hhr, hδ_ge, hnr2, hh_ge64, hKh_nn]
    have hhalf : (h : ℝ) * (δ : ℝ) / 2 - 1 ≤ (((h * δ / 2 : ℕ) : ℝ)) := by
      have hdiv : h * δ ≤ 2 * (h * δ / 2) + 1 := by omega
      have hdiv_r : (h : ℝ) * (δ : ℝ) ≤ 2 * (((h * δ / 2 : ℕ) : ℝ)) + 1 := by exact_mod_cast hdiv
      linarith only [hdiv_r]
    have hhd_ge : (1000 : ℝ) ≤ (h : ℝ) * (δ : ℝ) := by
      have h1 : (64 : ℝ) ≤ (h : ℝ) := by
        have h64 : (64 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast (by rw [hh0_def]; omega : 64 ≤ h0)
        linarith only [h64, hhr]
      have h2 : (100 : ℝ) ≤ (δ : ℝ) := by
        have h100 : 100 ≤ δ := by
          rw [hδ_def, mul_assoc]; exact Nat.le_mul_of_pos_right 100 (Nat.mul_pos (Nat.succ_pos d) hL0_pos)
        exact_mod_cast h100
      nlinarith only [h1, h2]
    dsimp only [nr] at hZ_term hC_term
    nlinarith only [hT0_term, hZ_term, hC_term, hhalf, hhd_ge, hlogp_ge]
  · -- (6) Phase 2 Besicovitch ℓ-분할 아르키메데스 부등식
    intro z_r hz0 hz_le
    have hlogp_ge : (0.69 : ℝ) ≤ Real.log (p : ℝ) := by
      linarith only [hlog2_gt, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp2]
    have hT0_term : 2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) ≤ 0.04 * (h0 : ℝ) * (δ : ℝ) := by
      have h1 : 2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) ≤ 2 * (T0 : ℝ) * (U_log : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2BL (by positivity)
      have h2 : 2 * (T0 : ℝ) * (U_log : ℝ) = 8 * (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) * (δ : ℝ) := by
        rw [hT0_def]; push_cast; ring
      have h3 : 200 * (K_halve : ℝ) * ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) ≤ (h0 : ℝ) := by
        rw [hh0_def]; push_cast; linarith only []
      have hδ_nn : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, h3, hδ_nn]
    have hZ_term : ((h0 : ℝ) + z_r) * nr * (L0 : ℝ) ≤ 0.03 * (h0 : ℝ) * (δ : ℝ) := by
      have hδ_eq : (δ : ℝ) = 100 * nr * (L0 : ℝ) := by rw [hδ_def]; dsimp only [nr]; push_cast; ring
      have hnrL_nn : (0 : ℝ) ≤ nr * (L0 : ℝ) := by positivity
      nlinarith only [hz_le, hδ_eq, hnrL_nn]
    have hC_term : 2 * nr * Real.log ((L0 : ℝ) + 1) + 2 ≤ 0.01 * (h0 : ℝ) * (δ : ℝ) := by
      have h1 : 2 * nr * Real.log ((L0 : ℝ) + 1) ≤ 40 * nr ^ 3 * W0 := by
        have := mul_le_mul_of_nonneg_left hlogL0 (by linarith only [hnr2] : (0 : ℝ) ≤ 2 * nr)
        linarith only [this]
      have h2 : 40 * nr ^ 3 * W0 ≤ 2 * nr * (K_halve : ℝ) := by
        have hK_ge : 30 * nr ^ 2 * W0 ≤ (K_halve : ℝ) := by linarith only [hK_ge_30]
        have hm := mul_le_mul_of_nonneg_left hK_ge (by linarith only [hnr2] : (0 : ℝ) ≤ 2 * nr)
        have hpos : (0 : ℝ) ≤ nr ^ 3 * W0 := by positivity
        linarith only [hm, hpos]
      have h3 : (K_halve : ℝ) ≤ (h0 : ℝ) := by
        have hR1 : (1 : ℝ) ≤ ((R + 2 : ℕ) : ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) R]
        have hU1 : (1 : ℝ) ≤ (U_log : ℝ) :=
          le_trans (by linarith only [hnW_16] : (1 : ℝ) ≤ 25 * nr ^ 2 * W0) hU_ge_25
        have hRU : (1 : ℝ) ≤ ((R + 2 : ℕ) : ℝ) * (U_log : ℝ) := by nlinarith only [hR1, hU1]
        have hK_nn : (0 : ℝ) ≤ (K_halve : ℝ) := Nat.cast_nonneg _
        have hKR : (K_halve : ℝ) ≤ (K_halve : ℝ) * (((R + 2 : ℕ) : ℝ) * (U_log : ℝ)) := by
          nlinarith only [hRU, hK_nn]
        have hh0_eq : (h0 : ℝ) = 200 * ((K_halve : ℝ) * (((R + 2 : ℕ) : ℝ) * (U_log : ℝ))) + 64 := by
          rw [hh0_def]; push_cast; ring
        linarith only [hKR, hh0_eq, hK_nn]
      have hδ_ge : 1000 * nr ≤ (δ : ℝ) := by
        have hL10 : (10 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast le_trans (by norm_num : 10 ≤ 2 ^ 4) hL0_ge
        have hδ_eq : (δ : ℝ) = 100 * nr * (L0 : ℝ) := by rw [hδ_def]; dsimp only [nr]; push_cast; ring
        nlinarith only [hL10, hδ_eq, hnr2]
      have hh0_ge64 : (64 : ℝ) ≤ (h0 : ℝ) := by
        exact_mod_cast (by rw [hh0_def]; omega : 64 ≤ h0)
      have hKh_nn : (0 : ℝ) ≤ (K_halve : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, h3, hδ_ge, hnr2, hh0_ge64, hKh_nn]
    have h2R_ge : 1024 * ((ℓ ^ (d + 1) : ℕ) : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by
      have hℓ_lt : ℓ < 2 ^ (Nat.log 2 ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
      have hpow : ℓ ^ (d + 1) ≤ 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1)) := by
        rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hℓ_lt.le (d + 1)
      have hnat : 1024 * ℓ ^ (d + 1) ≤ 2 ^ R := by
        calc 1024 * ℓ ^ (d + 1)
            ≤ 1024 * 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1)) := Nat.mul_le_mul_left 1024 hpow
          _ = 2 ^ ((d + 1) * (Nat.log 2 ℓ + 1) + 10) := by rw [pow_add]; ring
          _ = 2 ^ R := by rw [hR_def]
      exact_mod_cast hnat
    have hhalf : ((2 ^ R : ℕ) : ℝ) * (h0 : ℝ) * (δ : ℝ) / 2 - 1 ≤
        ((((2 ^ R * h0) * δ / 2 : ℕ) : ℝ)) := by
      have hdiv : (2 ^ R * h0) * δ ≤ 2 * ((2 ^ R * h0) * δ / 2) + 1 := by omega
      have hdiv_r : (((2 ^ R * h0) * δ : ℕ) : ℝ) ≤ 2 * ((((2 ^ R * h0) * δ / 2 : ℕ) : ℝ)) + 1 := by
        exact_mod_cast hdiv
      rw [Nat.cast_mul, Nat.cast_mul] at hdiv_r; linarith only [hdiv_r]
    have hhd_ge : (1000 : ℝ) ≤ (h0 : ℝ) * (δ : ℝ) := by
      have h1 : (64 : ℝ) ≤ (h0 : ℝ) := by
        exact_mod_cast (by rw [hh0_def]; omega : 64 ≤ h0)
      have h2 : (100 : ℝ) ≤ (δ : ℝ) := by
        have h100 : 100 ≤ δ := by
          rw [hδ_def, mul_assoc]; exact Nat.le_mul_of_pos_right 100 (Nat.mul_pos (Nat.succ_pos d) hL0_pos)
        exact_mod_cast h100
      nlinarith only [h1, h2]
    have hℓn_pos : (1 : ℝ) ≤ ((ℓ ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hℓ.one_lt.le
    dsimp only [nr] at hZ_term hC_term
    have hinner : 2 * ((d + 1 : ℕ) : ℝ) * Real.log ((L0 : ℝ) + 1) + 2 +
        2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) +
        ((h0 : ℝ) + z_r) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) ≤ 0.08 * (h0 : ℝ) * (δ : ℝ) := by
      linarith only [hT0_term, hZ_term, hC_term]
    have hmul_ℓ := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ ((ℓ ^ (d + 1) : ℕ) : ℝ))
    have hmul_2R := mul_le_mul_of_nonneg_right h2R_ge (by positivity : (0 : ℝ) ≤ (h0 : ℝ) * (δ : ℝ))
    nlinarith only [hmul_ℓ, hmul_2R, hhalf, hhd_ge, hℓn_pos, hlogp_ge]
  · -- (7) 최종 V 상계
    dsimp only [singleExpPadicBakerExpr]
    have h2R_le : ((2 ^ R : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1 + 10) * (coprimePrimeBound p) ^ (d + 1) := by
      have h1 : 2 ^ (Nat.log 2 ℓ + 1) ≤ 2 * ℓ := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hℓ.ne_zero)
      have h2 : 2 ^ R ≤ 2 ^ 10 * (2 * ℓ) ^ (d + 1) := by
        rw [hR_def, pow_add, mul_comm (d + 1), pow_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 (d + 1))
      have h2r : ((2 ^ R : ℕ) : ℝ) ≤ (2 : ℝ) ^ 10 * (2 * (ℓ : ℝ)) ^ (d + 1) := by exact_mod_cast h2
      calc ((2 ^ R : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ 10 * (2 * (ℓ : ℝ)) ^ (d + 1) := h2r
        _ = (2 : ℝ) ^ (d + 1 + 10) * (ℓ : ℝ) ^ (d + 1) := by
            rw [mul_pow, ← mul_assoc, ← pow_add, add_comm 10 (d + 1)]
        _ ≤ (2 : ℝ) ^ (d + 1 + 10) * (coprimePrimeBound p) ^ (d + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_ub (d + 1)) (by positivity)
    have hδ_le : (δ : ℝ) ≤ (2 : ℝ) ^ (29 * (d + 1) + 18) * nr ^ (4 * (d + 1) + 6) *
        (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 4) := by
      have hL0r_Om : L0_real ≤ (p : ℝ) ^ 3 * ((2 : ℝ) ^ (d + 1) * Omega) *
          (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4) := by
        rw [hL0r_def]
        have hm1 := mul_le_mul_of_nonneg_left hOm1_le (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3)
        have hm2 := mul_le_mul_of_nonneg_right hm1
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4))
        have heq1 : (p : ℝ) ^ 3 * Omega1 * ((2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4)) =
            (p : ℝ) ^ 3 * Omega1 * (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4) := by ring
        have heq2 : (p : ℝ) ^ 3 * ((2 : ℝ) ^ (d + 1) * Omega) * ((2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4)) =
            (p : ℝ) ^ 3 * ((2 : ℝ) ^ (d + 1) * Omega) * (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4) := by ring
        linarith only [hm2, heq1, heq2]
      have hδ_eq : (δ : ℝ) = 100 * nr * (L0 : ℝ) := by rw [hδ_def]; dsimp only [nr]; push_cast; ring
      rw [hδ_eq]
      have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
      have hL0_comb : (L0 : ℝ) ≤ 2 * ((p : ℝ) ^ 3 * ((2 : ℝ) ^ (d + 1) * Omega) *
          (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4)) := by
        linarith only [hL0_le, hL0r_Om]
      have e1 : (2 : ℝ) ^ 7 * 2 * (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (28 * (d + 1) + 10) =
          (2 : ℝ) ^ (29 * (d + 1) + 18) := by
        rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
      have e2 : nr * nr ^ (4 * (d + 1) + 5) = nr ^ (4 * (d + 1) + 6) := by
        rw [← pow_succ']
      calc 100 * nr * (L0 : ℝ)
          ≤ (2 : ℝ) ^ 7 * nr * (2 * ((p : ℝ) ^ 3 * ((2 : ℝ) ^ (d + 1) * Omega) *
              (2 : ℝ) ^ (28 * (d + 1) + 10) * nr ^ (4 * (d + 1) + 5) * W0 ^ (2 * (d + 1) + 4))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h100 (by positivity)) hL0_comb (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ 7 * 2 * (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (28 * (d + 1) + 10)) *
              (nr * nr ^ (4 * (d + 1) + 5)) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 4) := by ring
        _ = _ := by rw [e1, e2]
    have hcpb_ge1 : 1 ≤ coprimePrimeBound p := by
      dsimp only [coprimePrimeBound]
      have h1 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp2])
      have h2 : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
        Real.log_nonneg (by linarith only [Real.log_nonneg (by linarith only [hp2] : (1 : ℝ) ≤ (p : ℝ) + 4)])
      nlinarith only [h1, h2]
    have hcpb_pos : 0 < coprimePrimeBound p := by linarith only [hcpb_ge1]
    have hmain_prod : 2 * (((2 ^ R : ℕ) : ℝ) * (h0 : ℝ) * (δ : ℝ)) ≤
        (2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) *
          (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by
      have hm1 := mul_le_mul h2R_le hh0_le (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hδ_le (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 2)
      have e1 : (2 : ℝ) * (2 : ℝ) ^ (d + 1 + 10) * (2 : ℝ) ^ 24 * (2 : ℝ) ^ (29 * (d + 1) + 18) =
          (2 : ℝ) ^ (30 * (d + 1) + 53) := by
        rw [← pow_succ', ← pow_add, ← pow_add]; congr 1; omega
      have e2 : nr ^ 5 * nr ^ (4 * (d + 1) + 6) = nr ^ (4 * (d + 1) + 11) := by
        rw [← pow_add]; congr 1; omega
      have e3 : W0 ^ 3 * W0 ^ (2 * (d + 1) + 4) = W0 ^ (2 * (d + 1) + 7) := by
        rw [← pow_add]; congr 1; omega
      have hrew : 2 * ((2 : ℝ) ^ (d + 1 + 10) * (coprimePrimeBound p) ^ (d + 1) *
            ((2 : ℝ) ^ 24 * nr ^ 5 * W0 ^ 3) *
            ((2 : ℝ) ^ (29 * (d + 1) + 18) * nr ^ (4 * (d + 1) + 6) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 4))) =
          (2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) *
            (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by
        calc _ = ((2 : ℝ) * (2 : ℝ) ^ (d + 1 + 10) * (2 : ℝ) ^ 24 * (2 : ℝ) ^ (29 * (d + 1) + 18)) *
              (coprimePrimeBound p) ^ (d + 1) * (nr ^ 5 * nr ^ (4 * (d + 1) + 6)) *
              (p : ℝ) ^ 3 * Omega * (W0 ^ 3 * W0 ^ (2 * (d + 1) + 4)) := by ring
          _ = _ := by rw [e1, e2, e3]
      linarith only [hm3, hrew]
    have hlog2B : 2 * (Nat.log 2 (2 * B) : ℝ) + 8 ≤ 8 * W0 := by
      have h1 : (Nat.log 2 (2 * B) : ℝ) * Real.log 2 ≤ Real.log ((2 * B : ℕ) : ℝ) := by
        have hp_le : ((2 ^ Nat.log 2 (2 * B) : ℕ) : ℝ) ≤ ((2 * B : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 (2 * B) : ℕ) : ℝ)) hp_le
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h; exact h
      have h2 : Real.log ((2 * B : ℕ) : ℝ) = Real.log 2 + Real.log (B : ℝ) := by
        push_cast; exact Real.log_mul (by norm_num) (by linarith only [hBr])
      have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      nlinarith only [h1, h2, hlogB_le_W0, hlog2_le, hlog2_gt, hW0_ge4]
    have hOm_ge : (2 : ℝ) ^ (d + 1) * Omega ≥ 1 := le_trans hOm1_ge1 hOm1_le
    have hsmall : 8 * W0 ≤
        (2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) *
          (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by
      have h1 : (2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega) ≥ 8 := by
        have hp53 : (8 : ℝ) ≤ (2 : ℝ) ^ (29 * (d + 1) + 53) := by
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (2 : ℝ) ^ (29 * (d + 1) + 53) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith only [hp53, hOm_ge]
      have h2 : (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 ≥ 1 := by
        have a1 : (1 : ℝ) ≤ (coprimePrimeBound p) ^ (d + 1) := one_le_pow₀ hcpb_ge1
        have a2 : (1 : ℝ) ≤ nr ^ (4 * (d + 1) + 11) := one_le_pow₀ (by linarith only [hnr2])
        have a3 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hp2])
        have a12 : (1 : ℝ) ≤ (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) := by nlinarith only [a1, a2]
        nlinarith only [a12, a3]
      have h3 : W0 ≤ W0 ^ (2 * (d + 1) + 7) := by
        calc W0 = W0 ^ 1 := (pow_one W0).symm
          _ ≤ W0 ^ (2 * (d + 1) + 7) := pow_le_pow_right₀ (by linarith only [hW0_ge4]) (by omega)
      have hsplit : (2 : ℝ) ^ (30 * (d + 1) + 53) * Omega =
          (2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      have hcomb := mul_le_mul h1 h3 (by linarith only [hW0_ge4]) (by linarith only [h1])
      have hcomb2 : ((2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega)) * W0 ^ (2 * (d + 1) + 7) ≤
          ((2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega)) * W0 ^ (2 * (d + 1) + 7) *
            ((coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3) := by
        calc _ = _ * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      have hrew : ((2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega)) * W0 ^ (2 * (d + 1) + 7) *
            ((coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3) =
          (2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) *
            (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by
        calc _ = ((2 : ℝ) ^ (29 * (d + 1) + 53) * ((2 : ℝ) ^ (d + 1) * Omega)) *
              (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 *
              W0 ^ (2 * (d + 1) + 7) := by ring
          _ = ((2 : ℝ) ^ (30 * (d + 1) + 53) * Omega) *
              (coprimePrimeBound p) ^ (d + 1) * nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 *
              W0 ^ (2 * (d + 1) + 7) := by rw [← hsplit]
          _ = _ := by ring
      linarith only [hcomb, hcomb2, hrew]
    have h2fold : 2 * ((2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) *
          nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7)) ≤
        (2 : ℝ) ^ (32 * (d + 1) + 52) * (coprimePrimeBound p) ^ (d + 1) *
          nr ^ (4 * (d + 1) + 12) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 8) := by
      have hp2' : (2 : ℝ) ^ (30 * (d + 1) + 54) ≤ (2 : ℝ) ^ (32 * (d + 1) + 52) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpn' : nr ^ (4 * (d + 1) + 11) ≤ nr ^ (4 * (d + 1) + 12) :=
        pow_le_pow_right₀ (by linarith only [hnr2]) (by omega)
      have hpW' : W0 ^ (2 * (d + 1) + 7) ≤ W0 ^ (2 * (d + 1) + 8) :=
        pow_le_pow_right₀ (by linarith only [hW0_ge4]) (by omega)
      have e : (2 : ℝ) * (2 : ℝ) ^ (30 * (d + 1) + 53) = (2 : ℝ) ^ (30 * (d + 1) + 54) := by
        rw [← pow_succ']
      have hrew : 2 * ((2 : ℝ) ^ (30 * (d + 1) + 53) * (coprimePrimeBound p) ^ (d + 1) *
            nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7)) =
          (2 : ℝ) ^ (30 * (d + 1) + 54) * (coprimePrimeBound p) ^ (d + 1) *
            nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by
        calc _ = ((2 : ℝ) * (2 : ℝ) ^ (30 * (d + 1) + 53)) * (coprimePrimeBound p) ^ (d + 1) *
              nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by ring
          _ = _ := by rw [e]
      rw [hrew]
      have hm1 := mul_le_mul_of_nonneg_right hp2' (pow_nonneg (by linarith only [hcpb_ge1]) (d + 1))
      have hm2 := mul_le_mul hm1 hpn' (by positivity) (by positivity)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (mul_nonneg (pow_nonneg (by linarith only [hp2]) 3) hOm_pos.le)
      have hm4 := mul_le_mul hm3 hpW' (by positivity) (by positivity)
      have hass1 : (2 : ℝ) ^ (30 * (d + 1) + 54) * coprimePrimeBound p ^ (d + 1) *
            nr ^ (4 * (d + 1) + 11) * ((p : ℝ) ^ 3 * Omega) * W0 ^ (2 * (d + 1) + 7) =
          (2 : ℝ) ^ (30 * (d + 1) + 54) * coprimePrimeBound p ^ (d + 1) *
            nr ^ (4 * (d + 1) + 11) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 7) := by ring
      have hass2 : (2 : ℝ) ^ (32 * (d + 1) + 52) * coprimePrimeBound p ^ (d + 1) *
            nr ^ (4 * (d + 1) + 12) * ((p : ℝ) ^ 3 * Omega) * W0 ^ (2 * (d + 1) + 8) =
          (2 : ℝ) ^ (32 * (d + 1) + 52) * coprimePrimeBound p ^ (d + 1) *
            nr ^ (4 * (d + 1) + 12) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 8) := by ring
      linarith only [hm4, hass1, hass2]
    have hlhs_eq : 2 * ((2 ^ R * h0 * δ + 2 : ℕ) : ℝ) + 2 * (Nat.log 2 (2 * B) : ℝ) + 4 =
        2 * (((2 ^ R : ℕ) : ℝ) * (h0 : ℝ) * (δ : ℝ)) + (2 * (Nat.log 2 (2 * B) : ℝ) + 8) := by
      push_cast; ring
    have hsum_le : 2 * (((2 ^ R : ℕ) : ℝ) * (h0 : ℝ) * (δ : ℝ)) + (2 * (Nat.log 2 (2 * B) : ℝ) + 8) ≤
        (2 : ℝ) ^ (32 * (d + 1) + 52) * (coprimePrimeBound p) ^ (d + 1) *
          nr ^ (4 * (d + 1) + 12) * (p : ℝ) ^ 3 * Omega * W0 ^ (2 * (d + 1) + 8) := by
      linarith only [hmain_prod, hlog2B, hsmall, h2fold]
    rw [hlhs_eq, ← hOm_def, ← hW0_def]
    exact hsum_le

/-- 보조: `H_P`의 지수 통합 항등식 (Phase 1/2/3 공용, `congrArg Real.exp`로 `whnf` 방지). -/
private lemma arch_exp_product_eq {d B L0 T0 h0 : ℕ} (hB : 1 ≤ B) (hL0 : 1 ≤ L0) (z : ℝ) :
    ((L0 : ℝ) + 1) ^ (d + 1) *
      (((L0 : ℝ) + 1) ^ (d + 1) * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
        Real.exp ((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2)) *
      (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
      Real.exp (z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) =
    Real.exp (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((L0 : ℝ) + 1) + 2 +
      2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ)) +
      ((h0 : ℝ) + z) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by
  have h1 : ((L0 : ℝ) + 1) ^ (d + 1) * ((L0 : ℝ) + 1) ^ (d + 1) =
      Real.exp (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((L0 : ℝ) + 1)) := by
    rw [← pow_add, ← Real.exp_log (pow_pos (by positivity : (0 : ℝ) < (L0 : ℝ) + 1) _), Real.log_pow]
    exact congrArg Real.exp (by rw [Nat.cast_add]; ring)
  have h2BL_pos : (0 : ℝ) < 2 * (B : ℝ) * (L0 : ℝ) := by
    have hBp : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hLp : (0 : ℝ) < (L0 : ℝ) := by exact_mod_cast hL0
    positivity
  have h2 : (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 =
      Real.exp (2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ))) := by
    rw [← pow_add, ← Real.exp_log (pow_pos h2BL_pos _), Real.log_pow]
    exact congrArg Real.exp (by rw [Nat.cast_add]; ring)
  have h3 : Real.exp ((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2) *
      Real.exp (z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) =
      Real.exp (((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2) + z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) :=
    (Real.exp_add _ _).symm
  calc ((L0 : ℝ) + 1) ^ (d + 1) *
        (((L0 : ℝ) + 1) ^ (d + 1) * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
          Real.exp ((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2)) *
        (2 * (B : ℝ) * (L0 : ℝ)) ^ T0 *
        Real.exp (z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ))
      = (((L0 : ℝ) + 1) ^ (d + 1) * ((L0 : ℝ) + 1) ^ (d + 1)) *
        ((2 * (B : ℝ) * (L0 : ℝ)) ^ T0 * (2 * (B : ℝ) * (L0 : ℝ)) ^ T0) *
        (Real.exp ((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2) *
          Real.exp (z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ))) := by ring
    _ = Real.exp (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((L0 : ℝ) + 1)) *
        Real.exp (2 * (T0 : ℝ) * Real.log (2 * (B : ℝ) * (L0 : ℝ))) *
        Real.exp (((h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ) + 2) + z * ((d + 1 : ℕ) : ℝ) * (L0 : ℝ)) := by
        rw [h1, h2, h3]
    _ = Real.exp _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact congrArg Real.exp (by ring)

-- Core contradiction proof combining coset Siegel, R-step Phase 1 doubling, Phase 2 Besicovitch ell-division, and Phase 3 reset
set_option maxHeartbeats 800000 in
/-- 핵심 반증 보조정리: 마지막 좌표 `u (Fin.last d) ≠ v (Fin.last d)`일 때 `single_exp_padic_n_log_baker`. -/
private theorem single_exp_padic_n_log_baker_last_ne {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp : p.Prime)
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hlast_ne : u (Fin.last d) ≠ v (Fin.last d)) :
    (padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) : ℝ) ≤
      singleExpPadicBakerExpr p q B := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hbd_ne : b (Fin.last d) ≠ 0 := by dsimp only [b]; omega
  have hb_le : ∀ i, |b i| ≤ (B : ℤ) := fun i => by
    dsimp only [b]; rw [abs_le]; have := hu i; have := hv i; omega
  -- 1) 서로소 소수 ℓ 및 불투명 매개변수 묶음 추출
  obtain ⟨ℓ, hℓ, hndvd_p, hndvd_pm1, hℓ_ub⟩ := exists_coprime_prime_le hp
  obtain ⟨P_par, hL0_pos, hh0_16, hδ_pos, hK_pos, hL_le, hL_log, hsieg_card,
    hK_term, hR_ge, hT0_ge, harch_13, harch_2, hV_ub⟩ :=
    exists_singleExpParams hd hp hℓ hℓ_ub hB hprime
  -- 반증 가정: V > singleExpPadicBakerExpr
  by_contra hgt
  push Not at hgt
  set V : ℕ := padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
    ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i))
  have hdvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) :=
    (padicValInt_dvd_iff V _).mpr (Or.inr le_rfl)
  have hrbd_le : padicValInt p (b (Fin.last d)) ≤ Nat.log 2 (2 * B) := by
    have hnat_le : (b (Fin.last d)).natAbs ≤ 2 * B := by
      have h1 : ((b (Fin.last d)).natAbs : ℤ) ≤ (2 * B : ℤ) := by
        rw [Int.natCast_natAbs]; linarith [hb_le (Fin.last d), (by omega : (0 : ℤ) ≤ (B : ℤ))]
      exact_mod_cast h1
    have hpos_abs : 0 < (b (Fin.last d)).natAbs := Int.natAbs_pos.mpr hbd_ne
    have hpow_le : 2 ^ padicValInt p (b (Fin.last d)) ≤ (b (Fin.last d)).natAbs := by
      have hp_dvd : (p : ℤ) ^ padicValInt p (b (Fin.last d)) ∣ b (Fin.last d) :=
        (padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)
      have hp_dvd_nat : p ^ padicValInt p (b (Fin.last d)) ∣ (b (Fin.last d)).natAbs := by
        exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_dvd
      calc 2 ^ padicValInt p (b (Fin.last d))
          ≤ p ^ padicValInt p (b (Fin.last d)) := Nat.pow_le_pow_left hp.two_le _
        _ ≤ (b (Fin.last d)).natAbs := Nat.le_of_dvd hpos_abs hp_dvd_nat
    exact Nat.le_log_of_pow_le (by norm_num) (le_trans hpow_le hnat_le)
  have hV_ge_max : 2 * (2 ^ P_par.R * P_par.h0 * P_par.δ + 2 + padicValInt p (b (Fin.last d))) ≤ V := by
    have h1 : ((2 * (2 ^ P_par.R * P_par.h0 * P_par.δ + 2 + padicValInt p (b (Fin.last d))) : ℕ) : ℝ) ≤
        2 * ((2 ^ P_par.R * P_par.h0 * P_par.δ + 2 : ℕ) : ℝ) + 2 * (Nat.log 2 (2 * B) : ℝ) + 4 := by
      have hr : (padicValInt p (b (Fin.last d)) : ℝ) ≤ (Nat.log 2 (2 * B) : ℝ) := by exact_mod_cast hrbd_le
      push_cast; linarith
    have h2 : ((2 * (2 ^ P_par.R * P_par.h0 * P_par.δ + 2 + padicValInt p (b (Fin.last d))) : ℕ) : ℝ) ≤ (V : ℝ) :=
      le_trans h1 (le_trans hV_ub hgt.le)
    exact_mod_cast h2
  -- 2) 코셋 비둘기집 S0 ⊆ B0 구성
  obtain ⟨S0, hS0_sub, hS0_card, hS0_coset⟩ := exists_coset_subbox hp q P_par.L
  have hS0_le : ∀ lam ∈ S0, ∀ i, lam i ≤ P_par.L i := fun lam hlam i =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp (hS0_sub hlam) i))
  -- 3) Siegel 보조정리로 비영 P0 구성!
  set E_sieg : ℕ := P_par.h0 * (P_par.T0 + 1) ^ d
  have hE_pos : 1 ≤ E_sieg := Nat.mul_pos (by omega) (pow_pos (by omega) d)
  have h2E_le_N : 2 * E_sieg ≤ S0.card := by
    have hB0_card : (Fintype.piFinset fun i : Fin (d + 1) => Finset.range (P_par.L i + 1)).card =
        ∏ i : Fin (d + 1), (P_par.L i + 1) := by
      rw [Fintype.card_piFinset]; simp
    rw [hB0_card] at hS0_card
    have hmul : p ^ 3 * (2 * E_sieg) ≤ p ^ 3 * S0.card := by
      calc p ^ 3 * (2 * E_sieg) = 2 * P_par.h0 * (P_par.T0 + 1) ^ d * p ^ 3 := by dsimp only [E_sieg]; ring
        _ ≤ ∏ i : Fin (d + 1), (P_par.L i + 1) := hsieg_card
        _ ≤ p ^ 3 * S0.card := hS0_card
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos hp.pos 3)
  let eqEquiv : (Fin P_par.h0 × (Fin d → Fin (P_par.T0 + 1))) ≃ Fin E_sieg :=
    Fintype.equivFinOfCardEq (by simp [E_sieg])
  let unkEquiv : S0 ≃ Fin S0.card := Fintype.equivFinOfCardEq (by simp)
  set M_sieg : ℕ := (2 * B * P_par.L0) ^ P_par.T0 *
    Nat.ceil (Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)))
  have hMsieg_pos : 1 ≤ M_sieg := Nat.mul_pos
    (pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hL0_pos) _)
    (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne')
  let A_mat : Fin E_sieg → Fin S0.card → ℤ := fun row col =>
    let eq := eqEquiv.symm row
    let lam := (unkEquiv.symm col).val
    let τ : Fin d → ℕ := fun j => (eq.2 j).val
    if (∑ j : Fin d, τ j) ≤ P_par.T0 then
      (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) * (monomProd q lam : ℤ) ^ eq.1.val
    else 0
  have hA_bound : ∀ row col, |A_mat row col| ≤ (M_sieg : ℤ) := by
    intro row col
    dsimp only [A_mat]
    split_ifs with hτ
    · set lam := (unkEquiv.symm col).val
      have hlam_mem : lam ∈ S0 := (unkEquiv.symm col).property
      have h1 : |∏ j : Fin d, (etaCoord b lam j) ^ ((eqEquiv.symm row).2 j).val| ≤
          ((2 * B * P_par.L0) ^ P_par.T0 : ℤ) := by
        have h1r : (|∏ j : Fin d, (etaCoord b lam j) ^ ((eqEquiv.symm row).2 j).val| : ℝ) ≤
            (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 := by
          rw [Finset.abs_prod]; push_cast
          have h2BL : (1 : ℝ) ≤ 2 * (B : ℝ) * (P_par.L0 : ℝ) := by
            have hL1 : (1 : ℝ) ≤ (P_par.L0 : ℝ) := by exact_mod_cast hL0_pos
            have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
            nlinarith only [hL1, hB2]
          have heach : ∀ j : Fin d, (|etaCoord b lam j| : ℝ) ≤ 2 * (B : ℝ) * (P_par.L0 : ℝ) := fun j => by
            have hle : |etaCoord b lam j| ≤ 2 * (B : ℤ) * (P_par.L0 : ℤ) := by
              dsimp only [etaCoord]
              have hj : (lam j.castSucc : ℤ) ≤ (P_par.L0 : ℤ) := by
                exact_mod_cast le_trans (hS0_le lam hlam_mem j.castSucc) (hL_le j.castSucc)
              have hd' : (lam (Fin.last d) : ℤ) ≤ (P_par.L0 : ℤ) := by
                exact_mod_cast le_trans (hS0_le lam hlam_mem (Fin.last d)) (hL_le (Fin.last d))
              have hm1 : |b (Fin.last d) * (lam j.castSucc : ℤ)| ≤ (B : ℤ) * (P_par.L0 : ℤ) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
                exact mul_le_mul (hb_le (Fin.last d)) hj (Nat.cast_nonneg _) (by omega)
              have hm2 : |b j.castSucc * (lam (Fin.last d) : ℤ)| ≤ (B : ℤ) * (P_par.L0 : ℤ) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]
                exact mul_le_mul (hb_le j.castSucc) hd' (Nat.cast_nonneg _) (by omega)
              linarith [abs_sub (b (Fin.last d) * (lam j.castSucc : ℤ))
                (b j.castSucc * (lam (Fin.last d) : ℤ))]
            exact_mod_cast hle
          have hstep : ∀ s : Finset (Fin d),
              (∏ j ∈ s, (|etaCoord b lam j| : ℝ) ^ ((eqEquiv.symm row).2 j).val) ≤
              ∏ j ∈ s, (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ ((eqEquiv.symm row).2 j).val := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s has ih =>
              rw [Finset.prod_insert has, Finset.prod_insert has]
              exact mul_le_mul (pow_le_pow_left₀ (by positivity) (heach a) _) ih
                (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          have hrew : (∏ j : Fin d, |((etaCoord b lam j : ℝ) ^ ((eqEquiv.symm row).2 j).val)|) =
              ∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ ((eqEquiv.symm row).2 j).val :=
            Finset.prod_congr rfl fun j _ => by rw [abs_pow]
          rw [hrew]
          calc ∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ ((eqEquiv.symm row).2 j).val
              ≤ ∏ j : Fin d, (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ ((eqEquiv.symm row).2 j).val := hstep Finset.univ
            _ = (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ (∑ j : Fin d, ((eqEquiv.symm row).2 j).val) := by
                rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 := pow_le_pow_right₀ h2BL hτ
        have h1r' : ((|∏ j : Fin d, (etaCoord b lam j) ^ ((eqEquiv.symm row).2 j).val| : ℤ) : ℝ) ≤
            ((((2 * B * P_par.L0) ^ P_par.T0 : ℕ) : ℤ) : ℝ) := by push_cast; exact h1r
        exact_mod_cast h1r'
      have h2 : |(monomProd q lam : ℤ) ^ (eqEquiv.symm row).1.val| ≤
          (Nat.ceil (Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) : ℤ) := by
        rw [abs_of_nonneg (by positivity)]
        have hR_pos : (0 : ℝ) < (monomProd q lam : ℝ) := by
          exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
        have hlogR : Real.log (monomProd q lam : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ) := by
          dsimp only [monomProd]
          rw [Nat.cast_prod, Real.log_prod fun i _ =>
            by rw [Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hprime i).pos.ne')]
          calc ∑ i : Fin (d + 1), Real.log (((q i ^ lam i : ℕ) : ℝ))
              = ∑ i : Fin (d + 1), (lam i : ℝ) * Real.log (q i : ℝ) :=
                Finset.sum_congr rfl fun i _ => by rw [Nat.cast_pow, Real.log_pow]
            _ ≤ ∑ _i : Fin (d + 1), (P_par.L0 : ℝ) :=
                Finset.sum_le_sum fun i _ => le_trans
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hS0_le lam hlam_mem i)
                    (Real.log_nonneg (by exact_mod_cast (hprime i).pos)))
                  (hL_log i)
            _ = ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpow_le : ((monomProd q lam : ℝ) ^ (eqEquiv.symm row).1.val) ≤
            Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) := by
          rw [← Real.exp_log (pow_pos hR_pos _)]
          refine Real.exp_le_exp.mpr ?_
          rw [Real.log_pow]
          have hm_le : ((eqEquiv.symm row).1.val : ℝ) ≤ (P_par.h0 : ℝ) := by
            exact_mod_cast (eqEquiv.symm row).1.isLt.le
          have hlogR_nn : 0 ≤ Real.log (monomProd q lam : ℝ) := by
            have h1 : (1 : ℕ) ≤ monomProd q lam := Finset.one_le_prod' fun i _ => one_le_pow₀ (hprime i).pos
            exact Real.log_nonneg (by exact_mod_cast h1)
          calc ((eqEquiv.symm row).1.val : ℝ) * Real.log (monomProd q lam : ℝ)
              ≤ (P_par.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) :=
                mul_le_mul hm_le hlogR hlogR_nn (by positivity)
            _ = (P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ) := by ring
        have hr_le : (((monomProd q lam : ℤ) ^ (eqEquiv.symm row).1.val : ℤ) : ℝ) ≤
            ((Nat.ceil (Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) : ℤ) : ℝ) := by
          rw [Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
          exact le_trans hpow_le (Nat.le_ceil _)
        exact_mod_cast hr_le
      rw [abs_mul]
      have hM_eq : (M_sieg : ℤ) = ((2 * B * P_par.L0) ^ P_par.T0 : ℤ) *
          (Nat.ceil (Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) : ℤ) := by
        dsimp only [M_sieg]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      rw [hM_eq]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · simp
  obtain ⟨p_vec, ⟨col0, hcol0_ne⟩, hp_bound, hp_zero⟩ :=
    siegel_lemma_int A_mat hE_pos h2E_le_N hMsieg_pos hA_bound
  let P0 : (Fin (d + 1) → ℕ) → ℤ := fun lam => if h : lam ∈ S0 then p_vec (unkEquiv ⟨lam, h⟩) else 0
  set H_P : ℝ := ((P_par.L0 : ℝ) + 1) ^ (d + 1) * (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 *
    Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ) + 2)
  have hHP_nn : 0 ≤ H_P := by positivity
  have hP0_bound : ∀ lam ∈ S0, (|P0 lam| : ℝ) ≤ H_P := by
    intro lam hlam
    dsimp only [P0]; rw [dif_pos hlam]
    have h1 : (|p_vec (unkEquiv ⟨lam, hlam⟩)| : ℝ) ≤ (2 : ℝ) * (S0.card : ℝ) * (M_sieg : ℝ) := by
      exact_mod_cast hp_bound (unkEquiv ⟨lam, hlam⟩)
    have hS0_card_le : (S0.card : ℝ) ≤ ((P_par.L0 : ℝ) + 1) ^ (d + 1) := by
      let B0 : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun _ => Finset.range (P_par.L0 + 1)
      have hsub : S0 ⊆ B0 := fun l hl =>
        Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (by have := hS0_le l hl i; have := hL_le i; omega)
      have hle : S0.card ≤ (P_par.L0 + 1) ^ (d + 1) :=
        le_trans (Finset.card_le_card hsub) (by dsimp only [B0]; rw [Fintype.card_piFinset]; simp)
      have hler : (S0.card : ℝ) ≤ (((P_par.L0 + 1) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hler; exact hler
    have hceil_le : (Nat.ceil (Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) : ℝ) ≤
        2 * Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) := by
      have h1' : (1 : ℝ) ≤ Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) :=
        Real.one_le_exp (by positivity)
      linarith [Nat.ceil_lt_add_one (Real.exp_pos ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))).le]
    have h4_le_e2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [he, h2]
    calc (|p_vec (unkEquiv ⟨lam, hlam⟩)| : ℝ)
        ≤ 2 * (S0.card : ℝ) * (M_sieg : ℝ) := h1
      _ ≤ 2 * ((P_par.L0 : ℝ) + 1) ^ (d + 1) *
            ((2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 *
              (2 * Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)))) := by
          dsimp only [M_sieg]
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hS0_card_le (by norm_num))
            (mul_le_mul_of_nonneg_left hceil_le (by positivity)) (by positivity) (by positivity)
      _ = 4 * ((P_par.L0 : ℝ) + 1) ^ (d + 1) * (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 *
            Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) := by ring
      _ ≤ Real.exp 2 * ((P_par.L0 : ℝ) + 1) ^ (d + 1) * (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 *
            Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h4_le_e2
            (by positivity : (0 : ℝ) ≤ ((P_par.L0 : ℝ) + 1) ^ (d + 1) *
              (2 * (B : ℝ) * (P_par.L0 : ℝ)) ^ P_par.T0 *
              Real.exp ((P_par.h0 : ℝ) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)))
          linarith
      _ = H_P := by dsimp only [H_P]; rw [Real.exp_add]; ring
  have hP0_zero : ∀ m < P_par.h0, ∀ τ : Fin d → ℕ, (∑ j : Fin d, τ j) ≤ P_par.T0 →
      PsiIntSE q b S0 P0 m τ = 0 := by
    intro m hm τ hτ
    have hτ_lt : ∀ j : Fin d, τ j < P_par.T0 + 1 := fun j =>
      Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) hτ)
    let row : Fin E_sieg := eqEquiv (⟨m, hm⟩, fun j => ⟨τ j, hτ_lt j⟩)
    have hz := hp_zero row
    have heq : PsiIntSE q b S0 P0 m τ = ∑ col : Fin S0.card, A_mat row col * p_vec col := by
      dsimp only [PsiIntSE, A_mat]
      rw [← Finset.sum_attach S0]
      exact Fintype.sum_equiv unkEquiv
        (fun x : S0 => P0 x.val * (∏ j : Fin d, (etaCoord b x.val j) ^ (τ j)) * (monomProd q x.val : ℤ) ^ m)
        (fun col : Fin S0.card =>
          (if ∑ j : Fin d, ((eqEquiv.symm row).2 j).val ≤ P_par.T0 then
            (∏ j : Fin d, etaCoord b (unkEquiv.symm col).val j ^ ((eqEquiv.symm row).2 j).val) *
              (monomProd q (unkEquiv.symm col).val : ℤ) ^ (eqEquiv.symm row).1.val
          else 0) * p_vec col) (fun x => by
          have hsymm : eqEquiv.symm row = (⟨m, hm⟩, fun j => ⟨τ j, hτ_lt j⟩) := eqEquiv.symm_apply_apply _
          rw [hsymm, Equiv.symm_apply_apply]
          dsimp only [P0]; rw [dif_pos x.property, if_pos hτ]; ring)
    rw [heq, hz]
  -- 통합 아르키메데스 로그 상계 (Phase 1 & Phase 3)
  have harch_sum_lt_phase13 : ∀ (S_k : Finset (Fin (d + 1) → ℕ)) (P_k : (Fin (d + 1) → ℕ) → ℤ)
      (h : ℕ) (m : ℕ) (τ : Fin d → ℕ),
      P_par.h0 ≤ h → m < 2 * h → (∑ j : Fin d, τ j) ≤ P_par.T0 →
      (∀ lam ∈ S_k, ∀ i, lam i ≤ P_par.L i) →
      (∀ lam ∈ S_k, (|P_k lam| : ℝ) ≤ H_P) →
      (|PsiIntSE q b S_k P_k m τ| : ℝ) < (p : ℝ) ^ (h * P_par.δ / 2) := by
    intro S_k P_k h m τ hh hm hτ hSk_le hPk_le
    have habs_le : (|PsiIntSE q b S_k P_k m τ| : ℝ) ≤
        ∑ lam ∈ S_k, (|P_k lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ (m : ℝ) := by
      dsimp only [PsiIntSE]
      rw [← Int.cast_abs]
      have h1 : (|∑ lam ∈ S_k, P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| : ℤ) ≤
          ∑ lam ∈ S_k, |P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| := Finset.abs_sum_le_sum_abs _ _
      have h1r : ((|∑ lam ∈ S_k, P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| : ℤ) : ℝ) ≤
          ∑ lam ∈ S_k, ((|P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| : ℤ) : ℝ) := by
        have hcast : ((∑ lam ∈ S_k, |P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| : ℤ) : ℝ) =
            ∑ lam ∈ S_k, ((|P_k lam * (∏ j : Fin d, (etaCoord b lam j) ^ (τ j)) *
            (monomProd q lam : ℤ) ^ m| : ℤ) : ℝ) := Int.cast_sum _ _
        rw [← hcast]; exact_mod_cast h1
      refine le_trans h1r (le_of_eq (Finset.sum_congr rfl fun lam _ => ?_))
      rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (monomProd q lam)),
          Int.cast_mul, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast,
          Real.rpow_natCast, Int.cast_abs]
      have hp_eq : (∏ i : Fin d, ((|etaCoord b lam i ^ τ i| : ℤ) : ℝ)) =
          ∏ j : Fin d, (|(etaCoord b lam j : ℝ)|) ^ τ j :=
        Finset.prod_congr rfl fun j _ => by rw [abs_pow, Int.cast_pow, Int.cast_abs]
      rw [hp_eq]
    have hsum_le := arch_weighted_sum_le (fun i => (hprime i).pos) (by omega : 1 ≤ B) hL0_pos
      hb_le hL_le hL_log hSk_le hHP_nn hPk_le (Nat.cast_nonneg m) hτ
    have hexp_eq := arch_exp_product_eq (d := d) (by omega : 1 ≤ B) hL0_pos (m : ℝ)
      (T0 := P_par.T0) (h0 := P_par.h0)
    have hlt_exp := harch_13 h (m : ℝ) hh (Nat.cast_nonneg m) (by exact_mod_cast hm.le)
    have hp_exp : (p : ℝ) ^ (h * P_par.δ / 2) =
        Real.exp ((((h * P_par.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
      rw [← Real.rpow_natCast (p : ℝ), Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
      exact congrArg Real.exp (mul_comm _ _)
    calc (|PsiIntSE q b S_k P_k m τ| : ℝ)
        ≤ _ := le_trans habs_le hsum_le
      _ = Real.exp _ := hexp_eq
      _ < Real.exp ((((h * P_par.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) := Real.exp_lt_exp.mpr hlt_exp
      _ = (p : ℝ) ^ (h * P_par.δ / 2) := hp_exp.symm
  -- 4) K_halve-단계 외부 귀납법!
  have houter : ∀ k : ℕ, k ≤ P_par.K_halve →
      ∃ (S_k : Finset (Fin (d + 1) → ℕ)) (P_k : (Fin (d + 1) → ℕ) → ℤ) (lam_k : Fin (d + 1) → ℕ),
        lam_k ∈ S_k ∧ P_k lam_k ≠ 0 ∧
        (∀ lam ∈ S_k, ∀ i, lam i ≤ P_par.L i / ℓ ^ k) ∧
        (∀ lam ∈ S_k, (|P_k lam| : ℝ) ≤ H_P) ∧
        (∀ lam ∈ S_k, ((p : ℤ) ^ 3) ∣ ((monomProd q lam : ℤ) - (monomProd q lam_k : ℤ))) ∧
        (∀ m < P_par.h0, ∀ τ : Fin d → ℕ, (∑ j : Fin d, τ j) ≤ P_par.T0 - k * (P_par.R + 2) * P_par.δ →
          PsiIntSE q b S_k P_k m τ = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨S0, P0, (unkEquiv.symm col0).val, (unkEquiv.symm col0).property, ?_, ?_, hP0_bound, ?_, ?_⟩
      · dsimp only [P0]; rw [dif_pos (unkEquiv.symm col0).property, Equiv.apply_symm_apply]; exact hcol0_ne
      · intro lam hlam i; simpa using hS0_le lam hlam i
      · intro lam hlam; exact hS0_coset lam hlam _ (unkEquiv.symm col0).property
      · intro m hm τ hτ; exact hP0_zero m hm τ (by simpa using hτ)
    | succ k ih =>
      intro hk_le
      obtain ⟨S_k, P_k, lam_k, hlamk_mem, hPk_ne, hSk_div, hPk_bound, hSk_coset, hSk_zero⟩ :=
        ih (by omega)
      have hSk_leL : ∀ lam ∈ S_k, ∀ i, lam i ≤ P_par.L i := fun lam hlam i =>
        le_trans (hSk_div lam hlam i) (Nat.div_le_self _ _)
      set T_k : ℕ := P_par.T0 - k * (P_par.R + 2) * P_par.δ
      have hTk_ge : (P_par.R + 2) * P_par.δ ≤ T_k := by
        have h1 : (k + 1) * (P_par.R + 2) * P_par.δ ≤ P_par.K_halve * (P_par.R + 2) * P_par.δ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk_le)
        have h2 : k * (P_par.R + 2) * P_par.δ + (P_par.R + 2) * P_par.δ =
            (k + 1) * (P_par.R + 2) * P_par.δ := by ring
        dsimp only [T_k]; omega
      -- Phase 1: j = 0 .. R 정수 배가 내부 귀납!
      have hphase1 : ∀ j : ℕ, j ≤ P_par.R →
          ∀ m < 2 ^ j * P_par.h0, ∀ τ : Fin d → ℕ, (∑ i : Fin d, τ i) ≤ T_k - j * P_par.δ →
            PsiIntSE q b S_k P_k m τ = 0 := by
        intro j
        induction j with
        | zero => intro _ m hm τ hτ; exact hSk_zero m (by simpa using hm) τ (by simpa using hτ)
        | succ j ihj =>
          intro hj_le
          have hstep := phase1_double_step (p := p) (h := 2 ^ j * P_par.h0) (Δ := P_par.δ)
            (T := T_k - j * P_par.δ) (V := V)
            (le_trans hh0_16 (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) j)))
            hδ_pos (by
              have : (j + 1) * P_par.δ ≤ (P_par.R + 2) * P_par.δ :=
                Nat.mul_le_mul_right _ (by omega)
              have : j * P_par.δ + P_par.δ = (j + 1) * P_par.δ := by ring
              omega)
            hndvd hbd_ne hdvd
            (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.mul_le_mul_right P_par.δ
                (Nat.mul_le_mul_right P_par.h0 (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ P_par.R)))) 2) _))
              hV_ge_max)
            lam_k hSk_coset (ihj (by omega))
            (fun m hm τ hτ => harch_sum_lt_phase13 S_k P_k (2 ^ j * P_par.h0) m τ
              (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) j)) hm
              (le_trans hτ (by omega)) hSk_leL hPk_bound)
          intro m hm τ hτ
          have h2eq : 2 ^ (j + 1) * P_par.h0 = 2 * (2 ^ j * P_par.h0) := by rw [pow_succ']; ring
          have hTeq : T_k - (j + 1) * P_par.δ = T_k - j * P_par.δ - P_par.δ := by
            have : (j + 1) * P_par.δ = j * P_par.δ + P_par.δ := by ring
            omega
          rw [h2eq] at hm; rw [hTeq] at hτ
          exact hstep m hm τ hτ
      -- Phase 2: Besicovitch ℓ-분할!
      have hphase2 := phase2_ell_div_step (p := p) (ℓ := ℓ) (h_R := 2 ^ P_par.R * P_par.h0)
        (h0 := P_par.h0) (Δ := P_par.δ) (T := T_k - P_par.R * P_par.δ) (V := V)
        hℓ hndvd_p hndvd_pm1
        (le_trans hh0_16 (Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) P_par.R)))
        hδ_pos (by
          have : (P_par.R + 2) * P_par.δ = P_par.R * P_par.δ + 2 * P_par.δ := by ring
          omega)
        hinj hprime hndvd hbd_ne hdvd hV_ge_max lam_k hSk_coset (hphase1 P_par.R le_rfl)
        (fun m hm τ hτ => by
          have hz_le : (m : ℝ) + (1 : ℝ) / (ℓ : ℝ) ≤ (P_par.h0 : ℝ) := by
            have hm1 : (m : ℝ) + 1 ≤ (P_par.h0 : ℝ) := by exact_mod_cast hm
            have h1ℓ : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ.one_lt.le) (by positivity)
            linarith
          have hsum_le := arch_weighted_sum_le (fun i => (hprime i).pos) (by omega : 1 ≤ B) hL0_pos
            hb_le hL_le hL_log hSk_leL hHP_nn hPk_bound (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / (ℓ : ℝ))
            (le_trans hτ (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))))
          have hexp_eq := arch_exp_product_eq (d := d) (by omega : 1 ≤ B) hL0_pos
            ((m : ℝ) + 1 / (ℓ : ℝ)) (T0 := P_par.T0) (h0 := P_par.h0)
          have hsum_exp : ∑ lam ∈ S_k, (|P_k lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
                (monomProd q lam : ℝ) ^ ((m : ℝ) + 1 / (ℓ : ℝ)) ≤
              Real.exp (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((P_par.L0 : ℝ) + 1) + 2 +
                2 * (P_par.T0 : ℝ) * Real.log (2 * (B : ℝ) * (P_par.L0 : ℝ)) +
                ((P_par.h0 : ℝ) + ((m : ℝ) + 1 / (ℓ : ℝ))) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ)) := by
            exact le_trans hsum_le (le_of_eq hexp_eq)
          have hlt_exp := harch_2 ((m : ℝ) + 1 / (ℓ : ℝ)) (by positivity) hz_le
          have hp_exp : (p : ℝ) ^ ((2 ^ P_par.R * P_par.h0) * P_par.δ / 2) =
              Real.exp (((((2 ^ P_par.R * P_par.h0) * P_par.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) := by
            rw [← Real.rpow_natCast (p : ℝ), Real.rpow_def_of_pos (by exact_mod_cast hp.pos)]
            exact congrArg Real.exp (mul_comm _ _)
          calc (∑ lam ∈ S_k, (|P_k lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
                  (monomProd q lam : ℝ) ^ ((m : ℝ) + 1 / (ℓ : ℝ))) ^ (ℓ ^ (d + 1))
              ≤ (Real.exp (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((P_par.L0 : ℝ) + 1) + 2 +
                  2 * (P_par.T0 : ℝ) * Real.log (2 * (B : ℝ) * (P_par.L0 : ℝ)) +
                  ((P_par.h0 : ℝ) + ((m : ℝ) + 1 / (ℓ : ℝ))) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) ^ (ℓ ^ (d + 1)) :=
                pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_exp _
            _ = Real.exp (((ℓ ^ (d + 1) : ℕ) : ℝ) *
                  (2 * ((d + 1 : ℕ) : ℝ) * Real.log ((P_par.L0 : ℝ) + 1) + 2 +
                    2 * (P_par.T0 : ℝ) * Real.log (2 * (B : ℝ) * (P_par.L0 : ℝ)) +
                    ((P_par.h0 : ℝ) + ((m : ℝ) + 1 / (ℓ : ℝ))) * ((d + 1 : ℕ) : ℝ) * (P_par.L0 : ℝ))) := by
                rw [← Real.exp_nat_mul]
            _ < Real.exp (((((2 ^ P_par.R * P_par.h0) * P_par.δ / 2 : ℕ) : ℝ)) * Real.log (p : ℝ)) :=
                Real.exp_lt_exp.mpr hlt_exp
            _ = (p : ℝ) ^ ((2 ^ P_par.R * P_par.h0) * P_par.δ / 2) := hp_exp.symm)
      -- 비영 슬라이스 ε0 선택!
      let ε0 : RadIdx (d + 1) ℓ := fun i => ⟨lam_k i % ℓ, Nat.mod_lt _ hℓ.pos⟩
      let S_next : Finset (Fin (d + 1) → ℕ) :=
        (S_k.filter (fun lam => ∀ i, lam i % ℓ = (ε0 i).val)).image (fun lam i => lam i / ℓ)
      let P_next : (Fin (d + 1) → ℕ) → ℤ := fun μ => P_k (fun i => ℓ * μ i + (ε0 i).val)
      let μ_k : Fin (d + 1) → ℕ := fun i => lam_k i / ℓ
      have hμk_mem : μ_k ∈ S_next :=
        Finset.mem_image.mpr ⟨lam_k, Finset.mem_filter.mpr ⟨hlamk_mem, fun _ => rfl⟩, rfl⟩
      have hrec_k : (fun i => ℓ * μ_k i + (ε0 i).val) = lam_k := by
        funext i; exact Nat.div_add_mod (lam_k i) ℓ
      have hPnext_ne : P_next μ_k ≠ 0 := by dsimp only [P_next]; rw [hrec_k]; exact hPk_ne
      have hSnext_div : ∀ μ ∈ S_next, ∀ i, μ i ≤ P_par.L i / ℓ ^ (k + 1) := by
        intro μ hμ i
        obtain ⟨lam, hlam_f, hlam_eq⟩ := Finset.mem_image.mp hμ
        have hlam_k := (Finset.mem_filter.mp hlam_f).1
        have hμi : μ i = lam i / ℓ := (congrFun hlam_eq i).symm
        rw [hμi, pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (hSk_div lam hlam_k i)
      have hSnext_leL : ∀ μ ∈ S_next, ∀ i, μ i ≤ P_par.L i := fun μ hμ i =>
        le_trans (hSnext_div μ hμ i) (Nat.div_le_self _ _)
      have hPnext_bound : ∀ μ ∈ S_next, (|P_next μ| : ℝ) ≤ H_P := by
        intro μ hμ
        obtain ⟨lam, hlam_f, hlam_eq⟩ := Finset.mem_image.mp hμ
        obtain ⟨hlam_k, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
        have hrec : (fun i => ℓ * μ i + (ε0 i).val) = lam := by
          funext i; rw [← hlam_eq, ← hlam_mod i]; exact Nat.div_add_mod (lam i) ℓ
        dsimp only [P_next]; rw [hrec]; exact hPk_bound lam hlam_k
      have hSnext_coset : ∀ μ ∈ S_next, ((p : ℤ) ^ 3) ∣ ((monomProd q μ : ℤ) - (monomProd q μ_k : ℤ)) :=
        fun μ hμ => hphase2.1 ε0 μ μ_k hμ hμk_mem
      -- Phase 3: 1-단계 연속노드 리셋!
      have hphase3 := phase3_reset_step (p := p) (ℓ := ℓ) (h := P_par.h0) (Δ := P_par.δ)
        (T := T_k - P_par.R * P_par.δ - P_par.δ) (V := V)
        hℓ hndvd_p hh0_16 hδ_pos (by
          have : P_par.R * P_par.δ + 2 * P_par.δ = (P_par.R + 2) * P_par.δ := by ring
          omega)
        hndvd hbd_ne hdvd
        (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.mul_le_mul_right P_par.δ
            (Nat.le_mul_of_pos_left P_par.h0 (pow_pos (by norm_num) P_par.R))) 2) _)) hV_ge_max)
        μ_k hSnext_coset (hphase2.2 ε0)
        (fun m' hm' τ hτ => harch_sum_lt_phase13 S_next P_next P_par.h0 m' τ le_rfl (by omega)
          (le_trans hτ (by omega)) hSnext_leL hPnext_bound)
      refine ⟨S_next, P_next, μ_k, hμk_mem, hPnext_ne, hSnext_div, hPnext_bound, hSnext_coset, ?_⟩
      intro m' hm' τ hτ
      have hTeq : P_par.T0 - (k + 1) * (P_par.R + 2) * P_par.δ =
          T_k - P_par.R * P_par.δ - P_par.δ - P_par.δ := by
        have h1 : (k + 1) * (P_par.R + 2) * P_par.δ =
            k * (P_par.R + 2) * P_par.δ + P_par.R * P_par.δ + P_par.δ + P_par.δ := by ring
        dsimp only [T_k]; omega
      rw [hTeq] at hτ
      exact hphase3 m' hm' τ hτ
  -- 5) k = K_halve 에서 1-점 상자 {0} 모순!
  obtain ⟨S_end, P_end, lam_end, hlam_mem, hPend_ne, hSend_div, _, _, hSend_zero⟩ :=
    houter P_par.K_halve le_rfl
  have hlam_all0 : ∀ lam ∈ S_end, lam = 0 := fun lam hlam => by
    funext i
    have h1 := hSend_div lam hlam i
    have hlt : P_par.L i < ℓ ^ P_par.K_halve := lt_of_le_of_lt (hL_le i) hK_term
    rw [Nat.div_eq_of_lt hlt] at h1
    exact Nat.eq_zero_of_le_zero h1
  have hSend_eq : S_end = {0} := by
    ext lam; simp only [Finset.mem_singleton]
    exact ⟨hlam_all0 lam, fun h => h ▸ (hlam_all0 lam_end hlam_mem ▸ hlam_mem)⟩
  have hz0 := hSend_zero 0 (by omega) 0 (by simp)
  rw [hSend_eq] at hz0
  dsimp only [PsiIntSE] at hz0
  simp only [Finset.sum_singleton, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hz0
  exact hPend_ne (hlam_all0 lam_end hlam_mem ▸ hz0)

/-- **정리 28B.13 (`single_exp_padic_n_log_baker`, 단일-지수 $p$-진 $n$-로그 Baker 정리)**:
임의의 $n \ge 2$, 소수 $p$, 서로 다른 소수 $q_0, \dots, q_{n-1}$ ($p \nmid q_i$),
지수 $u_i, v_i \le B$ ($B \ge 2$)에 대해 $\prod q_i^{u_i} \neq \prod q_i^{v_i}$이면:
$$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} - \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le 2^{32 n + 52} \cdot \ell_p^n \cdot n^{4 n + 12} \cdot p^3 \cdot \Omega \cdot W^{2 n + 8}!$$ -/
theorem single_exp_padic_n_log_baker {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (u i)) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) : ℝ) ≤
      singleExpPadicBakerExpr p q B := by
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
    have hexpr_eq : singleExpPadicBakerExpr p (q ∘ σ) B = singleExpPadicBakerExpr p q B := by
      dsimp only [singleExpPadicBakerExpr]
      have hOm : (∏ i : Fin (d + 1), Real.log ((q (σ i) : ℕ) : ℝ)) =
          ∏ i : Fin (d + 1), Real.log ((q i : ℕ) : ℝ) :=
        Equiv.prod_comp σ (fun i => Real.log ((q i : ℕ) : ℝ))
      simp only [Function.comp_apply, hOm]
    have hres := single_exp_padic_n_log_baker_last_ne hd hp
      (hinj.comp σ.injective) (fun i => hprime (σ i)) (fun i => hndvd (σ i))
      hB (fun i => hu (σ i)) (fun i => hv (σ i))
      (by dsimp only [σ]; rw [Equiv.swap_apply_right]; exact hi0)
    rw [hexpr_eq] at hres
    simp only [Function.comp_apply] at hres
    rwa [hprod_u, hprod_v] at hres

/-- **정리 28B.14 (`single_exp_padic_n_log_baker_sum`, 합 형태 단일-지수 $p$-진 $n$-로그 Baker 정리)**:
`u = v` 여부와 무관하게 모든 $u_i, v_i \le B$ ($B \ge 2$)에 대해:
$$\operatorname{padicValNat}\ p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} + \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le \mathrm{singleExpPadicBakerExpr}\ p\ q\ (2 B)!$$ -/
theorem single_exp_padic_n_log_baker_sum {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B) :
    (padicValNat p ((∏ i : Fin n, q i ^ (u i)) + ∏ i : Fin n, q i ^ (v i)) : ℝ) ≤
      singleExpPadicBakerExpr p q (2 * B) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set A_n : ℕ := ∏ i : Fin n, q i ^ (u i)
  set B_n : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hA_pos : 0 < A_n := Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
  have hB_pos : 0 < B_n := Finset.prod_pos fun i _ => pow_pos (hprime i).pos _
  by_cases heq : A_n = B_n
  · have hA_ndvd : ¬ p ∣ A_n := by
      have hcop : Nat.Coprime p A_n :=
        Nat.Coprime.prod_right fun i _ => (hp.coprime_iff_not_dvd.mpr (hndvd i)).pow_right _
      exact hp.coprime_iff_not_dvd.mp hcop
    have hmult_le1 : padicValNat p (A_n + B_n) ≤ 1 := by
      rw [← heq, show A_n + A_n = 2 * A_n by ring, ← Nat.factorization_def _ hp,
          Nat.factorization_mul (by norm_num) hA_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hA_ndvd, add_zero]
      by_cases hp2 : p = 2
      · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two]
      · have hnd2 : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd2]; omega
    have hexpr_ge1 : (1 : ℝ) ≤ singleExpPadicBakerExpr p q (2 * B) := by
      dsimp only [singleExpPadicBakerExpr]
      have hlogq : ∀ i : Fin n, (0.5 : ℝ) ≤ Real.log (q i : ℝ) := fun i => by
        have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
        linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2]
      have hOm_ge : (2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) ≥ 1 := by
        have h2n : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
        rw [h2n, ← Finset.prod_mul_distrib]
        exact real_one_le_prod Finset.univ _ fun i _ => by linarith [hlogq i]
      have hOm_pos : 0 < ∏ i : Fin n, Real.log (q i : ℝ) :=
        Finset.prod_pos fun i _ => by linarith [hlogq i]
      have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      set W_sum : ℝ := Real.log (((2 * B : ℕ) : ℝ) + 2) +
          Real.log ((∏ i : Fin n, Real.log (q i : ℝ)) + 2) + Real.log ((p : ℝ) + 2) + 4
      have hW_ge1 : (1 : ℝ) ≤ W_sum := by
        dsimp only [W_sum]
        have h1 : 0 ≤ Real.log (((2 * B : ℕ) : ℝ) + 2) :=
          Real.log_nonneg (by have : (0 : ℝ) ≤ ((2 * B : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
        have h2 : 0 ≤ Real.log ((∏ i : Fin n, Real.log (q i : ℝ)) + 2) := Real.log_nonneg (by linarith)
        have h3 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith)
        linarith
      have hcpb_ge1 : 1 ≤ coprimePrimeBound p := by
        dsimp only [coprimePrimeBound]
        have h1 : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith)
        have h2 : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
          Real.log_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (p : ℝ) + 4)])
        nlinarith only [h1, h2]
      have h2split : (2 : ℝ) ^ (32 * n + 52) * (∏ i : Fin n, Real.log (q i : ℝ)) =
          (2 : ℝ) ^ (31 * n + 52) * ((2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ))) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ (31 * n + 52) * ((2 : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ))) := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (31 * n + 52) := one_le_pow₀ (by norm_num)
        nlinarith only [h2p, hOm_ge]
      have ha2 : (1 : ℝ) ≤ (coprimePrimeBound p) ^ n := one_le_pow₀ hcpb_ge1
      have ha3 : (1 : ℝ) ≤ (n : ℝ) ^ (4 * n + 12) := one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hn)
      have ha4 : (1 : ℝ) ≤ (p : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have ha5 : (1 : ℝ) ≤ W_sum ^ (2 * n + 8) := one_le_pow₀ hW_ge1
      have hprod1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (32 * n + 52) * (∏ i : Fin n, Real.log (q i : ℝ))) *
          (coprimePrimeBound p) ^ n * (n : ℝ) ^ (4 * n + 12) * (p : ℝ) ^ 3 * W_sum ^ (2 * n + 8) := by
        rw [h2split]
        have m1 := mul_le_mul ha1 ha2 zero_le_one (by positivity)
        have m2 := mul_le_mul m1 ha3 zero_le_one (by positivity)
        have m3 := mul_le_mul m2 ha4 zero_le_one (by positivity)
        have m4 := mul_le_mul m3 ha5 zero_le_one (by positivity)
        linarith only [m4]
      dsimp only [W_sum] at hprod1
      linarith only [hprod1]
    exact le_trans (by exact_mod_cast hmult_le1) hexpr_ge1
  · have h2u_ne : (∏ i : Fin n, q i ^ (2 * u i)) ≠ ∏ i : Fin n, q i ^ (2 * v i) := by
      have hAu : (∏ i : Fin n, q i ^ (2 * u i)) = A_n ^ 2 := by
        dsimp only [A_n]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      have hBv : (∏ i : Fin n, q i ^ (2 * v i)) = B_n ^ 2 := by
        dsimp only [B_n]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => by rw [mul_comm 2, pow_mul]
      rw [hAu, hBv]; intro hsq
      exact heq (by nlinarith)
    have hdiff_ne : (∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i) ≠ 0 := by
      intro h0
      have h1 : ((∏ i : Fin n, q i ^ (2 * u i) : ℕ) : ℤ) = ((∏ i : Fin n, q i ^ (2 * v i) : ℕ) : ℤ) := by
        push_cast; linarith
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
    have hbak := single_exp_padic_n_log_baker hn hp hinj hprime hndvd
      (B := 2 * B) (by omega) (fun i => by have := hu i; omega) (fun i => by have := hv i; omega) h2u_ne
    exact le_trans (by exact_mod_cast hmult_le) hbak

end AbcResearch
