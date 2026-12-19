/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Baker.SingleExpPadicBaker
import AbcResearch.Core.SignedQuadraticBesicovitch

/-!
# 모듈 32B1: 부호 이차(`ℓ = 2`) 및 선형 `mod p` 코셋 3-단계 엔진 (`SignedPadicPhases`)

모듈 32A(`SignedQuadraticBesicovitch`)의 `Zsqrtd g` 제곱근 리프팅, `signedRadMat` ($\ell = 2$),
그리고 `p ≥ 5` 선형 `ValGe p 1` $p$-진 지수·로그·Hermite 보간 툴킷을 결합하여,
모든 소수 $p \ge 5$에 대한 **부호 보조함수 `PsiSigned`**의 3-단계 강하 엔진을 완성한다 (`sorry` 0개):

1. **`coset_alpha_congr_p5`**:
   $e_p = p - 1$ (짝수, $p \nmid e_p$!)과 선형 코셋 조건 $p \mid (s_\lambda R_\lambda - s_{\lambda_0} R_{\lambda_0})$만으로
   `ValGe p (S - S / 4) (β lam - α lam)` 증명 (코셋 크기 $p^3 \to p^1$로 절감!).
2. **`signed_phase1_double_step`**:
   정수 노드 배가 $h \to 2h$, 임의의 미분 차수 하락 $\Delta$, 아르키메데스 한계 $p^{h \Delta / 4}$!
3. **`signed_phase2_halving_step`**:
   고정 소수 $\ell = 2$ (소수 $p$에 무관!)로 $S_{\text{box}}$를 $2^{d+2}$개 부호-나머지 슬라이스로 분할하고,
   `Zsqrtd g` 위 `signedRadMat`으로 (a) **선형 $\bmod p$ 코셋 불변량 자동 보존** 및
   (b) **홀수 노드 $2m + 1$ 영점 보존**을 동시 증명!
4. **`signed_phase3_reset_step`**:
   $2m + 1 \to m$ 1-단계 연속노드 리셋 (임의의 $\Delta$, $p^{h \Delta / 4}$)!
-/

namespace AbcResearch

open Finset Matrix Polynomial

/-! ## 1. `p ≥ 5` `ValGe p 1` 단사성 · 근사정수 · 선형화 엔진 -/

/-- 보조: `a ∣ b`이고 `b ≠ 0`이면 `a ≤ |b|`. -/
private lemma sqp_int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  have hd_abs : a ∣ |b| := by
    rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1]
    · rw [h1]; exact dvd_neg.mpr hd
  exact Int.le_of_dvd (abs_pos.mpr hb) hd_abs

/-- 보조: `ValGe p 0 x`이면 임의의 `M : ℕ`에 대해 `ValGe p M (x - (e : ℚ))`인 정수 `e : ℤ`가 존재한다. -/
lemma exists_int_approx_of_valGe0 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) (M : ℕ) :
    ∃ e : ℤ, ValGe p (M : ℤ) (x - (e : ℚ)) := by
  have hp : p.Prime := Fact.out
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, by simp [valGe_zero]⟩
  · have hden_ndvd : ¬ p ∣ x.den := by
      intro hd
      have hge := hx.resolve_left hx0
      have hnum_ndvd : ¬ p ∣ x.num.natAbs := fun hnum =>
        hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hnum hd)
      have hnum_ne : (x.num : ℚ) ≠ 0 := by
        intro h0; exact hx0 (by rw [← Rat.num_div_den x, h0, zero_div])
      have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hvr : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
        conv_lhs => rw [← Rat.num_div_den x]
        rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
      have hvnum : padicValInt p x.num = 0 := by
        rw [padicValInt]
        by_contra hne
        exact hnum_ndvd (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hne))
      have hvden : 1 ≤ padicValNat p x.den :=
        one_le_padicValNat_of_dvd x.den_nz hd
      omega
    have hcop : Nat.Coprime x.den (p ^ M) :=
      (hp.coprime_iff_not_dvd.mpr hden_ndvd).symm.pow_right M
    have hbez := Nat.gcd_eq_gcd_ab x.den (p ^ M)
    rw [hcop.gcd_eq_one] at hbez
    set inv : ℤ := Nat.gcdA x.den (p ^ M)
    have hinv : ((p : ℤ) ^ M) ∣ ((x.den : ℤ) * inv - 1) :=
      ⟨-Nat.gcdB x.den (p ^ M), by
        have h1 : (1 : ℤ) = (x.den : ℤ) * inv + (p : ℤ) ^ M * Nat.gcdB x.den (p ^ M) := by
          exact_mod_cast hbez
        linarith only [h1]⟩
    refine ⟨x.num * inv, ?_⟩
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrew : x - ((x.num * inv : ℤ) : ℚ) =
        ((-(x.num * ((x.den : ℤ) * inv - 1)) : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => arg 1; rw [hx_eq]
      rw [Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_sub, Int.cast_mul,
          Int.cast_natCast, Int.cast_one]
      field_simp [hden_ne]; ring
    rw [hrew]
    have hnum_val : ValGe p (M : ℤ) ((-(x.num * ((x.den : ℤ) * inv - 1)) : ℤ) : ℚ) :=
      valGe_int_of_dvd (dvd_neg.mpr (dvd_mul_of_dvd_right hinv _))
    exact valGe_div_nat_of_not_dvd hnum_val hden_ndvd

/-- 보조: `5 ≤ p`, `ValGe p 1 a`, `ValGe p 1 b`, `k ≥ 2`이면 `ValGe p 1 ((∑_{j < k} a^j * b^{k-1-j}) / k!)`. -/
private lemma valGe1_geom_sum_div_factorial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) {k : ℕ} (hk : 2 ≤ k) :
    ValGe p 1 ((∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ)) := by
  rw [Finset.sum_div]
  refine valGe_sum fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have h1 := valGe_pow ha j
  have h2 := valGe_pow hb (k - 1 - j)
  have hmul : ValGe p ((k - 1 : ℕ) : ℤ) (a ^ j * b ^ (k - 1 - j)) := by
    refine valGe_mono ?_ (valGe_mul h1 h2); omega
  have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) hmul
  have hfac := four_mul_padicValNat_factorial_le (p := p) (n := k) hp5
  refine valGe_mono ?_ hdiv; omega

/-- `5 ≤ p`, `2 ≤ S`, `ValGe p 1 a`, `ValGe p 1 b`이면
`truncExp S a - truncExp S b = (a - b) * (1 + e)` with `ValGe p 1 e`! -/
lemma valGe1_truncExp_sub_eq_mul_unit {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 2 ≤ S) {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) :
    ∃ e : ℚ, ValGe p 1 e ∧ truncExp S a - truncExp S b = (a - b) * (1 + e) := by
  refine ⟨∑ k ∈ Finset.Ico 2 S,
      (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ), ?_, ?_⟩
  · exact valGe_sum fun k hk => valGe1_geom_sum_div_factorial hp5 ha hb (Finset.mem_Ico.mp hk).1
  · unfold truncExp
    rw [← Finset.sum_sub_distrib]
    have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, zero_add,
      pow_one, Nat.factorial_one]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← sub_div, mul_div_assoc']
    congr 1
    have hgeom : (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) = a ^ k - b ^ k := by
      have := geom_sum₂_mul a b k
      rw [mul_comm] at this; exact this
    exact hgeom.symm

/-- **보조정리 32B1.1 (`valGe1_truncExp_inj`, `p ≥ 5` 절단 지수 단사성)**:
`5 ≤ p`, `2 ≤ S`, `ValGe p 1 a`, `ValGe p 1 b`, `ValGe p K (truncExp S a - truncExp S b)`이면
`ValGe p K (a - b)`! -/
lemma valGe1_truncExp_inj {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 2 ≤ S) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 1 a) (hb : ValGe p 1 b)
    (hdiff : ValGe p K (truncExp S a - truncExp S b)) :
    ValGe p K (a - b) := by
  obtain ⟨e, he, heq⟩ := valGe1_truncExp_sub_eq_mul_unit hp5 hS ha hb
  rw [heq] at hdiff
  by_cases hab0 : a - b = 0
  · rw [hab0]; exact valGe_zero p K
  · have h1e_ne : 1 + e ≠ 0 := by
      intro h0
      have he_eq : e = -1 := by linarith
      rw [he_eq] at he
      rcases he with h | h
      · norm_num at h
      · rw [padicValRat.neg, padicValRat.one] at h; omega
    have hmul_ne : (a - b) * (1 + e) ≠ 0 := mul_ne_zero hab0 h1e_ne
    have hge := hdiff.resolve_left hmul_ne
    rw [padicValRat.mul hab0 h1e_ne, (padicValRat_one_add_of_valGe_one he).2, add_zero] at hge
    exact Or.inr hge

/-- `5 ≤ p`, `ValGe p 1 a`, `ValGe p 1 b`, `ValGe p K (a - b)`이면
`ValGe p K (truncExp S a - truncExp S b)`! -/
lemma valGe1_truncExp_sub {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 1 a) (hb : ValGe p 1 b) (hab : ValGe p K (a - b)) :
    ValGe p K (truncExp S a - truncExp S b) := by
  by_cases hS0 : S = 0
  · subst hS0; simp [truncExp, valGe_zero]
  by_cases hS1 : S = 1
  · subst hS1; simp [truncExp, valGe_zero]
  obtain ⟨e, he, heq⟩ := valGe1_truncExp_sub_eq_mul_unit hp5 (by omega : 2 ≤ S) ha hb
  rw [heq]
  have h1e : ValGe p 0 (1 + e) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) he)
  simpa using valGe_mul hab h1e

/-- `5 ≤ p`, `1 ≤ S ≤ S'`, `ValGe p 1 γ`이면 `ValGe p (S - S / 4) (truncLog S' γ - truncLog S γ)`. -/
lemma valGe1_truncLog_sub_of_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S') {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncLog S' γ - truncLog S γ) := by
  unfold truncLog
  have hsplit : Finset.Ico 1 S' = Finset.Ico 1 S ∪ Finset.Ico S S' := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 S) (Finset.Ico S S') := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine valGe_sum fun k hk => ?_
  have hkS : S ≤ k := (Finset.mem_Ico.mp hk).1
  exact valGe_mono (by omega) (valGe1_log_term hp5 hγ (by omega))

/-- `5 ≤ p`, `1 ≤ S ≤ S'`, `ValGe p 1 γ`이면 `ValGe p (S - S / 4) (truncExp S (truncLog S' γ) - (1 + γ))`. -/
lemma valGe1_truncExp_truncLog_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S') {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S (truncLog S' γ) - (1 + γ)) := by
  have h1 := valGe1_truncExp_sub hp5 S (valGe1_truncLog hp5 hγ S') (valGe1_truncLog hp5 hγ S)
    (valGe1_truncLog_sub_of_le hp5 hS hSS' hγ)
  have h2 := valGe1_truncExp_truncLog hp5 S hγ
  have hrew : truncExp S (truncLog S' γ) - (1 + γ) =
      (truncExp S (truncLog S' γ) - truncExp S (truncLog S γ)) +
      (truncExp S (truncLog S γ) - (1 + γ)) := by ring
  rw [hrew]; exact valGe_add h1 h2

/-- `5 ≤ p`, `1 ≤ S`, `ValGe p 1 (γ i)`이면
`ValGe p (S - S / 4) (truncExp S (∑ c_i * truncLog S (γ i)) - ∏ (1 + γ i)^{c_i})`. -/
lemma valGe1_truncExp_sum_truncLog_prod {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 1 ≤ S) {γ : Fin n → ℚ} (hγ : ∀ i, ValGe p 1 (γ i)) (c : Fin n → ℕ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ)
      (truncExp S (∑ i : Fin n, (c i : ℚ) * truncLog S (γ i)) -
        ∏ i : Fin n, (1 + γ i) ^ c i) := by
  have hstep : ∀ s : Finset (Fin n),
      ValGe p ((S - S / 4 : ℕ) : ℤ)
        (truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
          ∏ i ∈ s, (1 + γ i) ^ c i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h0, sub_self]; exact valGe_zero _ _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hLa : ValGe p 1 (truncLog S (γ a)) := valGe1_truncLog hp5 (hγ a) S
      have hca : ValGe p 1 ((c a : ℚ) * truncLog S (γ a)) := by
        simpa using valGe_mul (valGe_nat_zero (p := p) (c a)) hLa
      have hsum_s : ValGe p 1 (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) :=
        valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (c i)) (valGe1_truncLog hp5 (hγ i) S)
      have hadd := valGe_neg (valGe1_truncExp_add hp5 S hca hsum_s)
      have hpow := valGe_neg (valGe1_truncExp_pow hp5 S hLa (c a))
      have hinv := valGe1_truncExp_truncLog hp5 S (hγ a)
      have hpow_diff : ValGe p ((S - S / 4 : ℕ) : ℤ)
          ((truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a) := by
        have h1 : ValGe p 0 (truncExp S (truncLog S (γ a))) := valGe1_truncExp hp5 hLa S
        have h2 : ValGe p 0 (1 + γ a) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) (hγ a))
        have hfact : (truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a =
            (truncExp S (truncLog S (γ a)) - (1 + γ a)) *
            ∑ j ∈ Finset.range (c a), (truncExp S (truncLog S (γ a))) ^ j * (1 + γ a) ^ (c a - 1 - j) := by
          cases hc : c a with
          | zero => simp
          | succ m =>
            have := geom_sum₂_mul (truncExp S (truncLog S (γ a))) (1 + γ a) (m + 1)
            rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hgeom0 : ValGe p 0 (∑ j ∈ Finset.range (c a),
            (truncExp S (truncLog S (γ a))) ^ j * (1 + γ a) ^ (c a - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow h1 j) (valGe_pow h2 _)
        simpa using valGe_mul hinv hgeom0
      have hca_eq : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a) := by
        have hrew : truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a =
            -((truncExp S (truncLog S (γ a))) ^ c a - truncExp S ((c a : ℚ) * truncLog S (γ a))) +
            ((truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a) := by ring
        rw [hrew]; exact valGe_add hpow hpow_diff
      have hprod_val0 : ValGe p 0 (∏ i ∈ s, (1 + γ i) ^ c i) := by
        have := valGe_prod (p := p) (s := s) (f := fun i => (1 + γ i) ^ c i) (g := fun _ => 0)
          (fun i _ => by simpa using valGe_pow (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) (hγ i))) (c i))
        simpa using this
      have hrew : truncExp S ((c a : ℚ) * truncLog S (γ a) + ∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
          (1 + γ a) ^ c a * ∏ i ∈ s, (1 + γ i) ^ c i =
          -(truncExp S ((c a : ℚ) * truncLog S (γ a)) * truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
            truncExp S ((c a : ℚ) * truncLog S (γ a) + ∑ i ∈ s, (c i : ℚ) * truncLog S (γ i))) +
          truncExp S ((c a : ℚ) * truncLog S (γ a)) *
            (truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) - ∏ i ∈ s, (1 + γ i) ^ c i) +
          (truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a) * ∏ i ∈ s, (1 + γ i) ^ c i := by
        ring
      rw [hrew]
      refine valGe_add (valGe_add hadd ?_) ?_
      · simpa using valGe_mul (valGe1_truncExp hp5 hca S) ih
      · simpa using valGe_mul hca_eq hprod_val0
  exact hstep Finset.univ

/-- 보조: `p ∤ m0`이고 `p ∣ (m - m0)`이면 `ValGe p 1 ((m : ℚ) / (m0 : ℚ) - 1)`. -/
private lemma valGe1_int_ratio_sub_one {p : ℕ} [Fact p.Prime] {m m0 : ℤ}
    (hm0 : ¬ (p : ℤ) ∣ m0) (hcoset : (p : ℤ) ∣ (m - m0)) :
    ValGe p 1 ((m : ℚ) / (m0 : ℚ) - 1) := by
  have hm0_ne : (m0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hm0 (h0 ▸ dvd_zero _))
  have hrew : (m : ℚ) / (m0 : ℚ) - 1 = ((m - m0 : ℤ) : ℚ) * ((m0 : ℚ))⁻¹ := by
    rw [Int.cast_sub, sub_mul, mul_inv_cancel₀ hm0_ne, div_eq_mul_inv]
  rw [hrew]
  have hnum : ValGe p 1 ((m - m0 : ℤ) : ℚ) := by
    have := valGe_int_of_dvd (p := p) (k := 1) (by simpa only [pow_one] using hcoset)
    simpa only [Nat.cast_one] using this
  have hinv := valGe_inv_of_not_dvd_int (p := p) hm0
  simpa only [add_zero] using valGe_mul hnum hinv

/-- `p ≥ 5` 선형 코셋 로그 대리자 `LtildeP5`, `betaP5`, `alphaP5`. -/
def LtildeP5 (p S_log : ℕ) (q : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℚ :=
  truncLog S_log (((q i ^ (p - 1) : ℕ) : ℚ) - 1) / ((p - 1 : ℕ) : ℚ)

def betaP5 (S_log : ℕ) (q : Fin (d + 1) → ℕ) (s s0 : ℤ) (lam lam0 : Fin (d + 1) → ℕ) : ℚ :=
  truncLog S_log (((s * (monomProd q lam : ℤ) : ℤ) : ℚ) /
    ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1)

def alphaP5 (p S_log : ℕ) (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    (lam lam0 : Fin (d + 1) → ℕ) : ℚ :=
  (1 / (b (Fin.last d) : ℚ)) *
    ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc

/-- **정리 32B1.2 (`coset_alpha_congr_p5`, `p ≥ 5` 선형 `mod p` 코셋 로그 선형화)**:
$p \ge 5$ 소수, $e_p = p - 1$, $s, s_0 \in \{+1, -1\}$,
$p \mid (s R_\lambda - s_0 R_{\lambda_0})$, $p^V \mid (\prod q_i^{u_i} - \prod q_i^{v_i})$,
$S_{\log} = S + 2 r_{bd} + 4 \le V$이면:
`ValGe p 1 (betaP5 ...) ∧ ValGe p 1 (alphaP5 ...) ∧ ValGe p (S - S / 4) (betaP5 ... - alphaP5 ...)`! -/
theorem coset_alpha_congr_p5 {p d S V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hS : 2 ≤ S)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : S + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {lam lam0 : Fin (d + 1) → ℕ} {s s0 : ℤ}
    (hs : s = 1 ∨ s = -1) (hs0 : s0 = 1 ∨ s0 = -1)
    (hcoset : (p : ℤ) ∣ (s * (monomProd q lam : ℤ) - s0 * (monomProd q lam0 : ℤ))) :
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
    ValGe p 1 (betaP5 S_log q s s0 lam lam0) ∧
    ValGe p 1 (alphaP5 p S_log q b lam lam0) ∧
    ValGe p ((S - S / 4 : ℕ) : ℤ) (betaP5 S_log q s s0 lam lam0 - alphaP5 p S_log q b lam lam0) := by
  have hp : p.Prime := Fact.out
  set e_p : ℕ := p - 1
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set Ltilde : Fin (d + 1) → ℚ := fun i => LtildeP5 p S_log q i
  set γ_lam : ℚ := ((s * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1
  set β : ℚ := betaP5 S_log q s s0 lam lam0
  set α : ℚ := alphaP5 p S_log q b lam lam0
  have hep_ndvd : ¬ p ∣ e_p := by
    intro hd
    have : p ∣ 1 := by
      have heq : 1 = p - e_p := by omega
      rw [heq]; exact Nat.dvd_sub (dvd_refl p) hd
    exact hp.not_dvd_one this
  have hep_even : Even e_p := by
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hspow : s ^ e_p = 1 ∧ s0 ^ e_p = 1 := by
    rcases hep_even with ⟨k, hk⟩
    have h1 : s ^ e_p = 1 := by
      rw [hk, ← two_mul, pow_mul]; rcases hs with rfl | rfl <;> norm_num
    have h2 : s0 ^ e_p = 1 := by
      rw [hk, ← two_mul, pow_mul]; rcases hs0 with rfl | rfl <;> norm_num
    exact ⟨h1, h2⟩
  have hγq : ∀ i : Fin (d + 1), ValGe p 1 (((q i ^ e_p : ℕ) : ℚ) - 1) := fun i => by
    haveI : Fact p.Prime := ⟨hp⟩
    have hq0 : (q i : ZMod p) ≠ 0 := fun h0 => hq i ((ZMod.natCast_eq_zero_iff (q i) p).mp h0)
    have hflt : (q i : ZMod p) ^ e_p = 1 := ZMod.pow_card_sub_one_eq_one hq0
    have hdvd_p : (p : ℤ) ∣ (((q i ^ e_p : ℕ) : ℤ) - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast; rw [hflt, sub_self]
    have h1 := valGe_int_of_dvd (p := p) (k := 1) (by simpa using hdvd_p)
    simpa using h1
  have hLt_val : ∀ i : Fin (d + 1), ValGe p 1 (Ltilde i) := fun i =>
    valGe_div_nat_of_not_dvd (valGe1_truncLog hp5 (hγq i) S_log) hep_ndvd
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (s0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hs0 with rfl | rfl
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hγ_lam : ValGe p 1 γ_lam := valGe1_int_ratio_sub_one hs0_ndvd hcoset
  have hβ_val : ValGe p 1 β := valGe1_truncLog hp5 hγ_lam S_log
  have hlin : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) (∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) := by
    have hU := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq u
    have hV' := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq v
    have hsumU : ∑ i : Fin (d + 1), (u i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    have hsumV : ∑ i : Fin (d + 1), (v i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    rw [hsumU] at hU; rw [hsumV] at hV'
    have hprod_u : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ u i =
        ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p := by
      push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    have hprod_v : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ v i =
        ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p := by
      push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    rw [hprod_u] at hU; rw [hprod_v] at hV'
    have hUV_dvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i) ^ e_p -
        (∏ i : Fin (d + 1), (q i : ℤ) ^ v i) ^ e_p) :=
      dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ e_p)
    have hUV_val : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p -
          ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) := by
      have h1 := valGe_int_of_dvd (p := p) hUV_dvd
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow] at h1
      have hle : ((S_log - S_log / 4 : ℕ) : ℤ) ≤ (V : ℤ) := by
        have hSlog_le : S_log ≤ V := hV
        omega
      exact valGe_mono hle h1
    have hexp_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i)) := by
      have hrew : truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) =
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p) -
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) +
          (((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) := by ring
      rw [hrew]; exact valGe_add (valGe_sub hU hV') hUV_val
    have haU : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (hLt_val i))
    have haV : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (hLt_val i))
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S_log) haU haV hexp_diff
    have hfactor : (e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i -
        (e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp only [b]; push_cast; ring
    rw [hfactor] at hinj
    have hdiv := valGe_div_nat_of_not_dvd hinj hep_ndvd
    have hep_ne : (e_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [mul_div_cancel_left₀ _ hep_ne] using hdiv
  have hβ_lin : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
      (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) := by
    have hL1 := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq lam
    have hL0 := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq lam0
    have hsum1 : ∑ i : Fin (d + 1), (lam i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    have hsum0 : ∑ i : Fin (d + 1), (lam0 i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    rw [hsum1] at hL1; rw [hsum0] at hL0
    have hprod1 : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ lam i =
        ((monomProd q lam : ℚ)) ^ e_p := by
      dsimp only [monomProd]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    have hprod0 : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ lam0 i =
        ((monomProd q lam0 : ℚ)) ^ e_p := by
      dsimp only [monomProd]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    rw [hprod1] at hL1; rw [hprod0] at hL0
    have hβ_pow := valGe1_truncExp_pow hp5 S_log hβ_val e_p
    have hβ_inv := valGe1_truncExp_truncLog hp5 S_log hγ_lam
    have h1γ_eq : (1 + γ_lam) ^ e_p = ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p := by
      dsimp only [γ_lam]
      rw [add_sub_cancel, div_pow, Int.cast_mul, Int.cast_mul, mul_pow, mul_pow,
          ← Int.cast_pow s e_p, ← Int.cast_pow s0 e_p, hspow.1, hspow.2]
      simp
    have hβ_exp : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * β) - ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p) := by
      rw [← h1γ_eq]
      have h1 : ValGe p 0 (truncExp S_log β) := valGe1_truncExp hp5 hβ_val S_log
      have h2 : ValGe p 0 (1 + γ_lam) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
      have hpow_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) ((truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p) := by
        have hfact : (truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p =
            (truncExp S_log β - (1 + γ_lam)) *
            ∑ j ∈ Finset.range e_p, (truncExp S_log β) ^ j * (1 + γ_lam) ^ (e_p - 1 - j) := by
          have := geom_sum₂_mul (truncExp S_log β) (1 + γ_lam) e_p
          rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hgeom0 : ValGe p 0 (∑ j ∈ Finset.range e_p, (truncExp S_log β) ^ j * (1 + γ_lam) ^ (e_p - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow h1 j) (valGe_pow h2 _)
        have hβ_inv' : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) (truncExp S_log β - (1 + γ_lam)) := hβ_inv
        simpa using valGe_mul hβ_inv' hgeom0
      have hrew : truncExp S_log ((e_p : ℚ) * β) - (1 + γ_lam) ^ e_p =
          -((truncExp S_log β) ^ e_p - truncExp S_log ((e_p : ℚ) * β)) +
          ((truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p) := by ring
      rw [hrew]; exact valGe_add (valGe_neg hβ_pow) hpow_diff
    have ha_β : ValGe p 1 ((e_p : ℚ) * β) := by simpa using valGe_mul (valGe_nat_zero (p := p) e_p) hβ_val
    have ha_0 : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (lam0 i)) (hLt_val i))
    have ha_1 : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (lam i)) (hLt_val i))
    have hadd_β0 := valGe1_truncExp_add hp5 S_log ha_β ha_0
    have hR0_ne : ((monomProd q lam0 : ℚ)) ^ e_p ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr this)
    have hR0_val0 : ValGe p 0 (((monomProd q lam0 : ℚ)) ^ e_p) := by
      simpa using valGe_pow (valGe_nat_zero (p := p) (monomProd q lam0)) e_p
    have hexp_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i)) := by
      have hrew : truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) =
          -(truncExp S_log ((e_p : ℚ) * β) * truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
            truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i)) +
          truncExp S_log ((e_p : ℚ) * β) *
            (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) - ((monomProd q lam0 : ℚ)) ^ e_p) +
          (truncExp S_log ((e_p : ℚ) * β) - ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p) *
            ((monomProd q lam0 : ℚ)) ^ e_p -
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) - ((monomProd q lam : ℚ)) ^ e_p) := by
        field_simp [hR0_ne]; ring
      rw [hrew]
      refine valGe_sub (valGe_add (valGe_add (valGe_neg hadd_β0) ?_) ?_) hL1
      · simpa using valGe_mul (valGe1_truncExp hp5 ha_β S_log) hL0
      · simpa using valGe_mul hβ_exp hR0_val0
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S_log) (valGe_add ha_β ha_0) ha_1 hexp_diff
    have hfactor : (e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i -
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i =
        (e_p : ℚ) * (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) := by
      have hsub : ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i =
          (∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) - ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hsub]; ring
    rw [hfactor] at hinj
    have hdiv := valGe_div_nat_of_not_dvd hinj hep_ndvd
    have hep_ne : (e_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [mul_div_cancel_left₀ _ hep_ne] using hdiv
  have halg : (∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α =
      (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℚ) / (b (Fin.last d) : ℚ)) *
        (∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) := by
    dsimp only [α, alphaP5, Ltilde]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbd_q : (b (Fin.last d) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbd_ne
    have hsum_eq : ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc =
        (b (Fin.last d) : ℚ) * (∑ j : Fin d, ((lam j.castSucc : ℤ) - (lam0 j.castSucc : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc) -
        ((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℚ) *
          (∑ j : Fin d, (b j.castSucc : ℚ) * LtildeP5 p S_log q j.castSucc) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [etaCoord]; push_cast; ring
    rw [hsum_eq]; field_simp [hbd_q]; ring
  have hdiff_sub : ValGe p ((S - S / 4 : ℕ) : ℤ)
      ((∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α) := by
    rw [halg]
    have hnum : ValGe p 0 (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) := valGe_int_zero _
    have hmul := valGe_mul (by push_cast at hnum; exact hnum) hlin
    have hbd_ne' : b (Fin.last d) ≠ 0 := hbd_ne
    have hdiv := valGe_div_int (p := p) hbd_ne' hmul
    rw [zero_add] at hdiv
    rw [div_mul_eq_mul_div]
    refine valGe_mono ?_ hdiv
    dsimp only [S_log, r_bd]; omega
  have hβα : ValGe p ((S - S / 4 : ℕ) : ℤ) (β - α) := by
    have hrew : β - α = (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) +
        ((∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α) := by ring
    rw [hrew]; exact valGe_add (valGe_mono (by dsimp only [S_log]; omega) hβ_lin) hdiff_sub
  have hα_val : ValGe p 1 α := by
    have hrew : α = β - (β - α) := by ring
    rw [hrew]; exact valGe_sub hβ_val (valGe_mono (by omega) hβα)
  exact ⟨hβ_val, hα_val, hβα⟩

/-! ## 2. 부호 보조함수 `PsiSigned` 및 Hermite 외삽 핵심 정리 (`p ≥ 5`) -/

/-- 부호 `sgn lam ∈ {+1, -1}`을 포함한 보조함수 `PsiSigned`:
$$\Psi_{\text{signed}}(m, \tau) = \sum_{\lambda \in S_{\text{box}}} P(\lambda)
  \left(\prod_{j < d} \eta_j(\lambda)^{\tau_j}\right) (s_\lambda R_\lambda)^m.$$ -/
def PsiSigned {d : ℕ} (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    (S_box : Finset (Fin (d + 1) → ℕ)) (P : (Fin (d + 1) → ℕ) → ℤ)
    (sgn : (Fin (d + 1) → ℕ) → ℤ) (m : ℕ) (τ : Fin d → ℕ) : ℤ :=
  ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
    (sgn lam * (monomProd q lam : ℤ)) ^ m

/-- 보조: `PsiSigned` 이동 항등식 (`etaCoord b lam j` → `etaCoord b lam j - etaCoord b lam0 j`). -/
lemma psiSigned_shift_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ) {m T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiSigned q b S_box P sgn m τ' = 0)
    (τ σ : Fin d → ℕ) (hτσ : (∑ j : Fin d, τ j) + (∑ j : Fin d, σ j) ≤ T) :
    ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
      (∏ j : Fin d, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
      (sgn lam * (monomProd q lam : ℤ)) ^ m = 0 := by
  have hgen : ∀ (s : Finset (Fin d)) (τ' : Fin d → ℕ),
      (∑ j : Fin d, τ' j) + (∑ j ∈ s, σ j) ≤ T →
      ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ' j) *
        (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
        (sgn lam * (monomProd q lam : ℤ)) ^ m = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro τ' hle
      simp only [Finset.sum_empty, add_zero] at hle
      simp only [Finset.prod_empty, mul_one]
      exact hzero τ' hle
    | insert a s has ih =>
      intro τ' hle
      rw [Finset.sum_insert has] at hle
      have hexp : ∀ lam : Fin (d + 1) → ℕ,
          P lam * (∏ j : Fin d, etaCoord b lam j ^ τ' j) *
            (∏ j ∈ insert a s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m =
          ∑ r ∈ Finset.range (σ a + 1),
            ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
              (P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                (sgn lam * (monomProd q lam : ℤ)) ^ m) := fun lam => by
        rw [Finset.prod_insert has, sub_eq_add_neg, add_pow]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j =
            (∏ j : Fin d, etaCoord b lam j ^ τ' j) * etaCoord b lam a ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j =
              ∏ j ∈ Finset.univ.erase a, etaCoord b lam j ^ τ' j :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ lam ∈ S_box, _
          = ∑ lam ∈ S_box, ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
                (P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                  (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                  (sgn lam * (monomProd q lam : ℤ)) ^ m) :=
            Finset.sum_congr rfl fun lam _ => hexp lam
        _ = ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
                ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                  (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                  (sgn lam * (monomProd q lam : ℤ)) ^ m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ σ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ' a (τ' a + r) j = (∑ j : Fin d, τ' j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ' a (τ' a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ' j :=
                Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ' a (τ' a + r)) (by omega)]
        _ = 0 := by simp
  exact hgen Finset.univ τ hτσ

/-- 보조: `PsiSigned` 선형결합 거듭제곱 소멸 (`(∑ (η_j - η_0) * w_j)^t`). -/
lemma psiSigned_lincomb_pow_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ) {m T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiSigned q b S_box P sgn m τ' = 0)
    (w : Fin d → ℚ) (τ : Fin d → ℕ) (t : ℕ) (hτt : (∑ j : Fin d, τ j) + t ≤ T) :
    ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
      (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * w j) ^ t *
      ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m = 0 := by
  have hpow_expand : ∀ (lam : Fin (d + 1) → ℕ),
      (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * w j) ^ t =
      ∑ f : Fin t → Fin d,
        (∏ r : Fin t, w (f r)) *
        (∏ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) ^
          ((Finset.univ.filter (fun r : Fin t => f r = j)).card)) := by
    intro lam
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin t)))
      (t := (Finset.univ : Finset (Fin d))) (g := f)
      (f := fun r => ((etaCoord b lam (f r) - etaCoord b lam0 (f r) : ℤ) : ℚ))
      (fun r _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconst : ∏ r ∈ Finset.univ.filter (fun r : Fin t => f r = j),
        ((etaCoord b lam (f r) - etaCoord b lam0 (f r) : ℤ) : ℚ) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin t => f r = j),
          ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) :=
      Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const]
  simp_rw [hpow_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  let σ : Fin d → ℕ := fun j => (Finset.univ.filter (fun r : Fin t => f r = j)).card
  have hσ_sum : ∑ j : Fin d, σ j = t := by
    dsimp only [σ]
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t)))
      (t := (Finset.univ : Finset (Fin d))) (f := f) (fun r _ => Finset.mem_univ _)
    simpa using hcard.symm
  have hterm_eq : ∑ lam ∈ S_box,
      (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        ((∏ r : Fin t, w (f r)) * ∏ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) ^ σ j) *
        ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m =
      (∏ r : Fin t, w (f r)) *
        ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
          (∏ j : Fin d, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
          (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : ℚ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hterm_eq, psiSigned_shift_zero lam0 hzero τ σ (by omega), Int.cast_zero, mul_zero]

/-- **정리 32B1.3 (`signed_truncExpPoly_aux_eval_valGe`, `p ≥ 5` 선형 코셋 Hermite 외삽 평가)**:
$p \ge 5$, $4 \le h$, $1 \le \Delta$, $S = h \Delta$, $S + 2 r_{bd} + 4 \le V$이고,
`a_step * m + b_shift` ($m < h$, $|\tau'| \le |\tau| + \Delta - 1$)에서 `PsiSigned = 0`이면,
임의의 정수 `x : ℤ`에 대해 `truncExpPoly` 합이 `ValGe p (h * Δ / 4)`를 만족한다! -/
theorem signed_truncExpPoly_aux_eval_valGe {p d h Δ V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (a_step b_shift : ℕ) (τ : Fin d → ℕ)
    (hzero : ∀ (m : Fin h) (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ (∑ j : Fin d, τ j) + (Δ - 1) →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn (a_step * m.val + b_shift) τ' = 0) :
    let S := h * Δ
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
    ∀ x : ℤ,
      ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * alphaP5 p S_log q b lam lam0)) := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ]
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hcongr : ∀ lam ∈ S_box, ValGe p 1 (β lam) ∧ ValGe p 1 (α lam) ∧
      ValGe p ((S - S / 4 : ℕ) : ℤ) (β lam - α lam) := fun lam hlam =>
    coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
  let Q_poly : ℚ[X] := ∑ lam ∈ S_box,
    C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
      truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)
  have hdeg : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
    intro k hk
    dsimp only [Q_poly]
    rw [show (∑ lam ∈ S_box, C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
        truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).coeff k =
        ∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).coeff k by
      simpa using map_sum (Polynomial.lcoeff ℚ k) _ S_box]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [coeff_C_mul, truncExpPoly_coeff_eq_zero S _ _ hk, mul_zero]
  have htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p ((S - S / 4 : ℕ) : ℤ) ((Q_poly.comp (X + C (i.val : ℚ))).coeff t) := by
    intro i t ht
    have hcoeff_eq : (Q_poly.comp (X + C (i.val : ℚ))).coeff t =
        ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
          ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * truncExp (S - t) (((a_step * i.val + b_shift : ℕ) : ℚ) * α lam) := by
      dsimp only [Q_poly]
      rw [Polynomial.sum_comp, show (∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).comp (X + C (i.val : ℚ))).coeff t =
          ∑ lam ∈ S_box, ((C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
            truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).comp (X + C (i.val : ℚ))).coeff t by
        simpa using map_sum (Polynomial.lcoeff ℚ t) _ S_box]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comp, C_comp, coeff_C_mul, truncExpPoly_comp_shift_coeff S _ _ (i.val : ℚ) (by dsimp only [S]; nlinarith)]
      have harg : (a_step : ℚ) * α lam * (i.val : ℚ) + (b_shift : ℚ) * α lam =
          ((a_step * i.val + b_shift : ℕ) : ℚ) * α lam := by push_cast; ring
      rw [harg, mul_pow]; ring
    rw [hcoeff_eq]
    set m : ℕ := a_step * i.val + b_shift
    -- α^t / t! * (truncExp (S - t) (m * α) - (s_lam R_lam / s_0 R_0)^m) 의 평가 ≥ S - S / 4!
    have hzero_m : ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m = 0 := by
      have hrew : ∀ lam : Fin (d + 1) → ℕ,
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          ((1 / (b (Fin.last d) : ℚ)) ^ t / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) *
            ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
              (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc) ^ t *
              ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m) := fun lam => by
        dsimp only [α, alphaP5]; rw [mul_pow, div_pow]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [psiSigned_lincomb_pow_zero lam0 (hzero i) (fun j => LtildeP5 p S_log q j.castSucc) τ t (by omega), mul_zero]
    have hsub_eq : ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          (α lam) ^ t * truncExp (S - t) ((m : ℚ) * α lam) =
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) * (a_step : ℚ) ^ t *
          ((α lam) ^ t / (t.factorial : ℚ)) *
          (truncExp (S - t) ((m : ℚ) * α lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have h0 : ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
          ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m = 0 := by rw [hzero_m, mul_zero]
      rw [← sub_zero (((a_step : ℚ) ^ t / (t.factorial : ℚ)) * _), ← h0, ← mul_sub,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => by ring
    rw [hsub_eq]
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨hβ1, hα1, hβα⟩ := hcongr lam hlam
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) * (a_step : ℚ) ^ t) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      have h3 : ValGe p 0 ((a_step : ℚ) ^ t) := by simpa using valGe_pow (valGe_nat_zero (p := p) a_step) t
      simpa using valGe_mul (valGe_mul h1 h2) h3
    have hαt : ValGe p ((t - t / 4 : ℕ) : ℤ) ((α lam) ^ t / (t.factorial : ℚ)) :=
      valGe1_pow_div_factorial hp5 hα1 t
    have hSt_ge1 : 1 ≤ S - t := by
      have ht1 : t + 1 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ, ht]
      omega
    have hSt_le : S - t ≤ S_log := by dsimp only [S_log]; omega
    have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
        ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
      valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
    have hdiff_St : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
        (truncExp (S - t) ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have hmα : ValGe p 1 ((m : ℚ) * α lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hα1
      have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
      have h1 : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
          (truncExp (S - t) ((m : ℚ) * α lam) - truncExp (S - t) ((m : ℚ) * β lam)) := by
        refine valGe1_truncExp_sub hp5 (S - t) hmα hmβ ?_
        have hsub : (m : ℚ) * α lam - (m : ℚ) * β lam = -(m : ℚ) * (β lam - α lam) := by ring
        rw [hsub]
        have := valGe_mul (valGe_neg (valGe_nat_zero (p := p) m)) hβα
        refine valGe_mono ?_ this; omega
      have h2 := valGe_neg (valGe1_truncExp_pow hp5 (S - t) hβ1 m)
      have h3 : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
          ((truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
        have hinv : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
            (truncExp (S - t) (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
          have h := valGe1_truncExp_truncLog_le hp5 hSt_ge1 hSt_le hγ_lam
          have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
              ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
          rw [h1γ] at h; exact h
        have ha0 : ValGe p 0 (truncExp (S - t) (β lam)) := valGe1_truncExp hp5 hβ1 (S - t)
        have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
          have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
              1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
          rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
        have hfact : (truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
            (truncExp (S - t) (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
            ∑ j ∈ Finset.range m, (truncExp (S - t) (β lam)) ^ j *
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
          cases hm : m with
          | zero => simp
          | succ k =>
            have := geom_sum₂_mul (truncExp (S - t) (β lam))
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
            rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp (S - t) (β lam)) ^ j *
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
        simpa using valGe_mul hinv hg0
      have hrew : truncExp (S - t) ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          (truncExp (S - t) ((m : ℚ) * α lam) - truncExp (S - t) ((m : ℚ) * β lam)) +
          (-((truncExp (S - t) (β lam)) ^ m - truncExp (S - t) ((m : ℚ) * β lam))) +
          ((truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
      rw [hrew]; exact valGe_add (valGe_add h1 h2) h3
    have hmul := valGe_mul (valGe_mul hP0 hαt) hdiff_St
    refine valGe_mono ?_ hmul
    have htS : t ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ, ht]
    omega
  dsimp only
  intro x
  have hQ_eval : Q_poly.eval (x : ℚ) =
      ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * α lam) := by
    dsimp only [Q_poly]
    rw [show (∑ lam ∈ S_box, C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
        truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).eval (x : ℚ) =
        ∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).eval (x : ℚ) by
      exact map_sum (Polynomial.evalRingHom (x : ℚ)) _ S_box]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [eval_mul, eval_C, truncExpPoly_eval]
    congr 2; ring
  change ValGe p ((h * Δ / 4 : ℕ) : ℤ)
    (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
      truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * α lam))
  rw [← hQ_eval]
  exact valGe_mono (quarter_h_delta_le_p5 hp5 hh)
    (padic_hermite_poly_valGe_p5 hp5 (by omega) hΔ hdeg htaylor x)

/-- 보조: `truncExp S (m * α)` 프록시에서 `PsiSigned`의 `p^M` 가분성 추출 (`p ≥ 5`). -/
private lemma dvd_psiSigned_of_truncExp_proxy {p d S V M : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hS2 : 2 ≤ S) (hM : M ≤ S - S / 4)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : S + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (m : ℕ) (τ : Fin d → ℕ)
    (hproxy :
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
      ValGe p (M : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m : ℚ) * alphaP5 p S_log q b lam lam0))) :
    ((p : ℤ) ^ M) ∣ PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ := by
  have hp : p.Prime := Fact.out
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hdiff : ValGe p (M : ℤ)
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        (truncExp S ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) := by
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨hβ1, hα1, hβα⟩ := coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      simpa using valGe_mul h1 h2
    have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
        ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
      valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
    have hmα : ValGe p 1 ((m : ℚ) * α lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hα1
    have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
    have h1 : ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) := by
      refine valGe1_truncExp_sub hp5 S hmα hmβ ?_
      have hsub : (m : ℚ) * α lam - (m : ℚ) * β lam = -(m : ℚ) * (β lam - α lam) := by ring
      rw [hsub]; simpa using valGe_mul (valGe_neg (valGe_nat_zero (p := p) m)) hβα
    have h2 := valGe_neg (valGe1_truncExp_pow hp5 S hβ1 m)
    have h3 : ValGe p ((S - S / 4 : ℕ) : ℤ)
        ((truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
        have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
        have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
        rw [h1γ] at h; exact h
      have ha0 : ValGe p 0 (truncExp S (β lam)) := valGe1_truncExp hp5 hβ1 S
      have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
        have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
            1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
        rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
      have hfact : (truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
          ∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
        cases hm : m with
        | zero => simp
        | succ k =>
          have := geom_sum₂_mul (truncExp S (β lam))
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
          rw [mul_comm] at this; exact this.symm
      rw [hfact]
      have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
        valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
      simpa using valGe_mul hinv hg0
    have hrew : truncExp S ((m : ℚ) * α lam) -
        (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
        (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) +
        (-((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam))) +
        ((truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
    rw [hrew]
    have hsum3 : ValGe p ((S - S / 4 : ℕ) : ℤ)
        ((truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) +
          (-((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam))) +
          ((truncExp S (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) :=
      valGe_add (valGe_add h1 h2) h3
    simpa only [zero_add] using valGe_mul hP0 (valGe_mono (by exact_mod_cast hM) hsum3)
  have hval_div : ValGe p (M : ℤ)
      ((PsiSigned q b S_box P sgn m τ : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
    have hrew : (PsiSigned q b S_box P sgn m τ : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m =
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m : ℚ) * α lam)) -
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          (truncExp S ((m : ℚ) * α lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) := by
      dsimp only [PsiSigned]; push_cast
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => by rw [div_pow]; ring
    rw [hrew]; exact valGe_sub hproxy hdiff
  have hval_psi : ValGe p (M : ℤ) (PsiSigned q b S_box P sgn m τ : ℚ) := by
    have hm0 : ValGe p 0 (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ))) m
    have hmul := valGe_mul hval_div hm0
    have hne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m ≠ 0 := pow_ne_zero m hs0_ne
    rw [div_mul_cancel₀ _ hne, add_zero] at hmul
    exact hmul
  exact dvd_int_of_valGe hval_psi

/-! ## 3. Phase 1 (`h → 2h` 배가), Phase 3 (`2m + 1 → m` 리셋), Phase 2 (`ℓ = 2` 부호 분할) -/

/-- **정리 32B1.4 (`signed_phase1_double_step`, `p ≥ 5` 선형 코셋 Phase 1 배가 정리)**:
$p \ge 5$, $4 \le h$, $1 \le \Delta \le T$, $h \Delta + 2 r_{bd} + 4 \le V$일 때,
$m < h, |\tau'| \le T$에서 `PsiSigned = 0`이고 $m < 2h, |\tau| \le T - \Delta$에서
$|PsiSigned| < p^{h \Delta / 4}$이면 $m < 2h, |\tau| \le T - \Delta$에서 `PsiSigned = 0`! -/
theorem signed_phase1_double_step {p d h Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ' = 0)
    (harch : ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| : ℝ) < (p : ℝ) ^ (h * Δ / 4)) :
    ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ = 0 := by
  intro m hm τ hτ
  have hS2 : 2 ≤ h * Δ := by nlinarith only [hh, hΔ]
  have heval := signed_truncExpPoly_aux_eval_valGe hp5 hh hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
    1 0 τ (fun m' τ' hτ' => by
      have : 1 * m'.val + 0 = m'.val := by omega
      rw [this]; exact hzero m'.val m'.isLt τ' (by omega)) (m : ℤ)
  have hproxy :
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log := h * Δ + 2 * padicValInt p (b (Fin.last d)) + 4
      ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp (h * Δ) ((m : ℚ) * alphaP5 p S_log q b lam lam0)) := by
    simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Int.cast_natCast] using heval
  have hdiv := dvd_psiSigned_of_truncExp_proxy hp5 hS2 (by omega : h * Δ / 4 ≤ h * Δ - (h * Δ) / 4)
    hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset m τ hproxy
  by_contra hne
  have hle_z : (p : ℤ) ^ (h * Δ / 4) ≤ |PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| :=
    sqp_int_le_abs_of_dvd hne hdiv
  have hle_r : (p : ℝ) ^ (h * Δ / 4) ≤ (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| : ℝ) := by
    exact_mod_cast hle_z
  linarith only [hle_r, harch m hm τ hτ]

/-- **정리 32B1.5 (`signed_phase3_reset_step`, `p ≥ 5` 선형 코셋 Phase 3 리셋 정리 `2m + 1 → m`)**:
$p \ge 5$, $4 \le h$, $1 \le \Delta \le T$, $h \Delta + 2 r_{bd} + 4 \le V$일 때,
$m < h, |\tau'| \le T$에서 `PsiSigned (2 * m + 1) τ' = 0`이고 $m' < h, |\tau| \le T - \Delta$에서
$|PsiSigned m' τ| < p^{h \Delta / 4}$이면 $m' < h, |\tau| \le T - \Delta$에서 `PsiSigned m' τ = 0`! -/
theorem signed_phase3_reset_step {p d h Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn (2 * m + 1) τ' = 0)
    (harch : ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m' τ| : ℝ) < (p : ℝ) ^ (h * Δ / 4)) :
    ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m' τ = 0 := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ]
  have h2_ndvd : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
  have hcop : Nat.Coprime 2 (p ^ S) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd).pow_right S
  have hbez := Nat.gcd_eq_gcd_ab 2 (p ^ S)
  rw [hcop.gcd_eq_one] at hbez
  set d2 : ℤ := Nat.gcdA 2 (p ^ S)
  have hd2 : ((p : ℤ) ^ S) ∣ (2 * d2 - 1) :=
    ⟨-Nat.gcdB 2 (p ^ S), by
      have h1 : (1 : ℤ) = 2 * d2 + (p : ℤ) ^ S * Nat.gcdB 2 (p ^ S) := by exact_mod_cast hbez
      linarith only [h1]⟩
  intro m' hm' τ hτ
  set w0 : ℤ := d2 * ((m' : ℤ) - 1)
  have hw0_congr : ((p : ℤ) ^ S) ∣ (2 * w0 + 1 - (m' : ℤ)) := by
    have hrew : 2 * w0 + 1 - (m' : ℤ) = (2 * d2 - 1) * ((m' : ℤ) - 1) := by dsimp only [w0]; ring
    rw [hrew]; exact dvd_mul_of_dvd_left hd2 _
  have heval := signed_truncExpPoly_aux_eval_valGe hp5 hh hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
    2 1 τ (fun m τ' hτ' => hzero m.val m.isLt τ' (by omega)) w0
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hdiff_sum : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
      ((∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam)) -
       (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m' : ℚ) * α lam))) := by
    rw [← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨_, hα1, _⟩ := coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      simpa using valGe_mul h1 h2
    have harg1 : ValGe p 1 (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam) := by
      have : ((2 : ℚ) * (w0 : ℚ) + 1) = ((2 * w0 + 1 : ℤ) : ℚ) := by push_cast; ring
      rw [this]; simpa using valGe_mul (valGe_int_zero (p := p) (2 * w0 + 1)) hα1
    have harg2 : ValGe p 1 ((m' : ℚ) * α lam) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m') hα1
    have harg_diff : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (((2 : ℚ) * (w0 : ℚ) + 1) * α lam - (m' : ℚ) * α lam) := by
      have hrew : ((2 : ℚ) * (w0 : ℚ) + 1) * α lam - (m' : ℚ) * α lam =
          ((2 * w0 + 1 - (m' : ℤ) : ℤ) : ℚ) * α lam := by push_cast; ring
      rw [hrew]
      have h1 := valGe_int_of_dvd (p := p) hw0_congr
      exact valGe_mono (by dsimp only [S]; omega) (valGe_mul h1 hα1)
    have hsub := valGe1_truncExp_sub hp5 S harg1 harg2 harg_diff
    rw [← mul_sub]; simpa using valGe_mul hP0 hsub
  have hproxy : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        truncExp S ((m' : ℚ) * α lam)) := by
    have heval' : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam)) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using heval
    have hrew := valGe_sub heval' hdiff_sum
    simpa only [sub_sub_cancel] using hrew
  have hdiv := dvd_psiSigned_of_truncExp_proxy hp5 hS2 (by dsimp only [S]; omega)
    hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset m' τ hproxy
  by_contra hne
  have hle_z : (p : ℤ) ^ (h * Δ / 4) ≤ |PsiSigned q b S_box P sgn m' τ| :=
    sqp_int_le_abs_of_dvd hne hdiv
  have hle_r : (p : ℝ) ^ (h * Δ / 4) ≤ (|PsiSigned q b S_box P sgn m' τ| : ℝ) := by exact_mod_cast hle_z
  linarith only [hle_r, harch m' hm' τ hτ]

/-- 보조: `signedRadEigenval` 의 복소 절댓값은 원래 상자 `S_box`의 실수 가중합 이하이다! -/
private lemma signedRadEigenval_le_sum_box {d : ℕ}
    {q : Fin (d + 1) → ℕ} (hq_pos : ∀ i, 0 < q i)
    (b : Fin (d + 1) → ℤ) (S_box : Finset (Fin (d + 1) → ℕ))
    (P : (Fin (d + 1) → ℕ) → ℤ) (sgn : (Fin (d + 1) → ℕ) → ℤ)
    (sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ)
    (hsgn_slice : ∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1)
    (m : ℕ) (τ : Fin d → ℕ) (s : SignedIdx (d + 1)) :
    let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
      (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
        ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
    let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
      P (fun i => 2 * μ i + (α.2 i).val)
    let c : SignedIdx (d + 1) → ℤ := fun α =>
      (∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) *
      ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m
    ‖signedRadEigenval q c s‖ ≤
      ∑ lam ∈ S_box, (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
  classical
  intro S_slice P_slice c
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : Fin (d + 1) → Fin 2),
      monomProd q (fun i => 2 * μ i + (ε i).val) =
        monomProd q μ ^ 2 * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm 2 (μ i), pow_mul]
  dsimp only [signedRadEigenval]
  calc ‖∑ α : SignedIdx (d + 1), (c α : ℂ) *
          ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ i : Fin (d + 1), (((-1 : ℂ) ^ (s.2 i).val * (Real.sqrt (q i : ℝ) : ℂ)) ^ (α.2 i).val))‖
      ≤ ∑ α : SignedIdx (d + 1), ‖(c α : ℂ) *
          ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ i : Fin (d + 1), (((-1 : ℂ) ^ (s.2 i).val * (Real.sqrt (q i : ℝ) : ℂ)) ^ (α.2 i).val))‖ :=
        norm_sum_le _ _
    _ = ∑ α : SignedIdx (d + 1), (|c α| : ℝ) *
          (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul, Complex.norm_I, one_pow, one_mul, norm_prod, Complex.norm_intCast,
            ← Int.cast_abs]
        congr 1
        dsimp only [monomProd]; push_cast
        have hpr : ∀ t : Finset (Fin (d + 1)),
            (∏ i ∈ t, ((q i : ℝ) ^ (α.2 i).val) ^ ((1 : ℝ) / 2)) =
              (∏ i ∈ t, (q i : ℝ) ^ (α.2 i).val) ^ ((1 : ℝ) / 2) := fun t => by
          induction t using Finset.induction_on with
          | empty => simp
          | insert x t hxt ih =>
            rw [Finset.prod_insert hxt, Finset.prod_insert hxt, ih,
                Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                  (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)]
        rw [← hpr Finset.univ]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast ((q i : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast (q i : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
        exact congrArg ((q i : ℝ) ^ ·) (by ring)
    _ ≤ ∑ α : SignedIdx (d + 1), ∑ μ ∈ S_slice α,
          (|P_slice α μ| : ℝ) *
            (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
            (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hc_abs : (|c α| : ℝ) ≤
            (∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
              (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
              (monomProd q μ : ℝ) ^ (2 * m + 1)) *
            (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m := by
          dsimp only [c]
          rw [Int.cast_mul, abs_mul]
          have hfactor_abs : |((((if α.1.val = 1 then (-1 : ℤ) else 1) *
              (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m : ℤ) : ℝ)| =
              (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m := by
            have h1 : |((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ)| = 1 := by
              split_ifs <;> norm_num
            rw [Int.cast_pow, Int.cast_mul, Int.cast_natCast, abs_pow, abs_mul, h1, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
          rw [hfactor_abs]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) m)
          push_cast
          calc |∑ μ ∈ S_slice α, (P_slice α μ : ℝ) *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j : ℝ) ^ (τ j)) *
                  ((sgn_slice α μ : ℝ) * (monomProd q μ : ℝ)) ^ (2 * m + 1)|
              ≤ ∑ μ ∈ S_slice α, |(P_slice α μ : ℝ) *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j : ℝ) ^ (τ j)) *
                  ((sgn_slice α μ : ℝ) * (monomProd q μ : ℝ)) ^ (2 * m + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (2 * m + 1) := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                have hs1 : |(sgn_slice α μ : ℝ)| = 1 := by
                  rcases hsgn_slice α μ with h | h <;> rw [h] <;> norm_num
                have hmn : |(monomProd q μ : ℝ)| = (monomProd q μ : ℝ) :=
                  abs_of_nonneg (Nat.cast_nonneg _)
                rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, abs_mul, hs1, one_mul, hmn,
                    ← Int.cast_abs]
                congr 2
                refine Finset.prod_congr rfl fun j _ => by rw [abs_pow, ← Int.cast_abs]
        calc (|c α| : ℝ) * (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2)
            ≤ ((∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (2 * m + 1)) *
                (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m) *
                (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hc_abs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
              rw [mul_assoc, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [mul_assoc]; congr 1
              have hRμ_pos : (0 : ℝ) < (monomProd q μ : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              have hRε_pos : (0 : ℝ) < (monomProd q (fun i => (α.2 i).val) : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              rw [hmonom_split μ α.2]; push_cast
              rw [Real.mul_rpow (pow_nonneg hRμ_pos.le _) hRε_pos.le,
                  ← Real.rpow_natCast (monomProd q μ : ℝ) 2,
                  ← Real.rpow_mul hRμ_pos.le,
                  Real.rpow_add hRε_pos, Real.rpow_natCast]
              have hexp : ((2 : ℕ) : ℝ) * ((m : ℝ) + (1 : ℝ) / 2) = ((2 * m + 1 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hexp, Real.rpow_natCast]
    _ = ∑ lam ∈ S_box, (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
        symm
        let g_idx : (Fin (d + 1) → ℕ) → SignedIdx (d + 1) := fun lam =>
          (⟨if sgn lam = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
           fun i => ⟨lam i % 2, Nat.mod_lt _ (by norm_num)⟩)
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_box)
          (t := (Finset.univ : Finset (SignedIdx (d + 1)))) (g := g_idx)
          (f := fun lam => (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
            (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2))
          (fun _ _ => Finset.mem_univ _)).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hfilt_eq : S_box.filter (fun lam => g_idx lam = α) =
            S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
              ∀ i, lam i % 2 = (α.2 i).val) := by
          ext lam
          simp only [g_idx, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, funext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (f := fun μ => (|P_slice α μ| : ℝ) *
          (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
          (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2))
          (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / 2) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2.2
          have hm2 := (Finset.mem_filter.mp h2).2.2
          funext i
          have hdiv : lam₁ i / 2 = lam₂ i / 2 := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) 2
          have h2' := Nat.div_add_mod (lam₂ i) 2
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          have hmod := (Finset.mem_filter.mp hlam).2.2
          have hrec : (fun i => 2 * (lam i / 2) + (α.2 i).val) = lam := by
            funext i; rw [← hmod i]; exact Nat.div_add_mod (lam i) 2
          dsimp only [P_slice]; rw [hrec]

-- Combines Zsqrtd g quadratic root lifting, signedRadMat determinant, and binomial eta shift
set_option maxHeartbeats 800000 in
/-- **정리 32B1.6 (`signed_phase2_halving_step`, `p ≥ 5` 고정 `ℓ = 2` 부호 이차 분할 정리)**:
소수 $p \ge 5$, $4 \le h_R$, $1 \le \Delta \le T$, $h_R \Delta + 2 r_{bd} + 4 \le V$,
모든 $m < h_R, |\tau'| \le T$에서 `PsiSigned = 0`이고,
모든 $m < h_0, |\tau| \le T - \Delta$에서
$$\left(\sum_{\lambda \in S_{\text{box}}} |P(\lambda)| \left(\prod |\eta_j(\lambda)|^{\tau_j}\right)
  R_\lambda^{m + 1/2}\right)^{2^{d+2}} < p^{h_R \Delta / 4}$$
이면, 각 부호-나머지 슬라이스 $\alpha = (\delta, \varepsilon) \in \text{SignedIdx}(d + 1)$에 대해
새로운 부호 함수 `sgn_slice α : (Fin (d + 1) → ℕ) → ℤ`가 존재하여:
1. **부호 유효성**: $\forall \mu \in S_{\text{slice}}\,\alpha,\ \mathrm{sgn\_slice}\,\alpha\,\mu \in \{+1, -1\}$,
2. **선형 $\bmod p$ 코셋 불변량 자동 보존**: $\forall \mu_1, \mu_2 \in S_{\text{slice}}\,\alpha,\
   p \mid (\mathrm{sgn\_slice}\,\alpha\,\mu_1 \cdot R_{\mu_1} - \mathrm{sgn\_slice}\,\alpha\,\mu_2 \cdot R_{\mu_2})$,
3. **홀수 노드 영점 보존**: $\forall m < h_0, \forall |\tau| \le T - \Delta,\
   \Psi_{\text{signed}}(S_{\text{slice}}\,\alpha, P_{\text{slice}}\,\alpha, \mathrm{sgn\_slice}\,\alpha, 2m + 1, \tau) = 0$! -/
theorem signed_phase2_halving_step {p d h_R h0 Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hhR : 4 ≤ h_R) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h_R * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h_R → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ' = 0)
    (harch : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2)) ^ (2 ^ (d + 2)) <
        (p : ℝ) ^ (h_R * Δ / 4)) :
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
      (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
        ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
    let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
      P (fun i => 2 * μ i + (α.2 i).val)
    ∃ sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ,
      (∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1) ∧
      (∀ (α : SignedIdx (d + 1)) (μ₁ μ₂ : Fin (d + 1) → ℕ),
        μ₁ ∈ S_slice α → μ₂ ∈ S_slice α →
        (p : ℤ) ∣ (sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ))) ∧
      (∀ (α : SignedIdx (d + 1)) (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
        PsiSigned q b (S_slice α) (P_slice α) (sgn_slice α) (2 * m + 1) τ = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  set S : ℕ := h_R * Δ
  set M : ℕ := S / 4
  have hS4 : 4 ≤ S := by dsimp only [S]; nlinarith only [hhR, hΔ]
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α_fun : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
    (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
      ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
  let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
    P (fun i => 2 * μ i + (α.2 i).val)
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : Fin (d + 1) → Fin 2),
      monomProd q (fun i => 2 * μ i + (ε i).val) =
        monomProd q μ ^ 2 * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm 2 (μ i), pow_mul]
  -- 1) 이차 비잉여 g 와 Zsqrtd g 위 제곱근 r_neg, r_i, r0 선택 (mod p^M)!
  obtain ⟨g, hg_ndvd, hg_nsq⟩ := exists_quad_nonresidue_nat hp hp2
  have hneg1_ndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun hd =>
    (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one (dvd_neg.mp hd))
  obtain ⟨r_neg, hr_neg_ndvd, hr_neg_sq⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hneg1_ndvd
  have hex_r : ∀ i : Fin (d + 1), ∃ r : Zsqrtd (g : ℤ),
      ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r ∧
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r ^ 2 - (q i : Zsqrtd (g : ℤ))) := fun i => by
    have hqi : ¬ (p : ℤ) ∣ (q i : ℤ) := fun h => hq i (Int.natCast_dvd_natCast.mp h)
    obtain ⟨r, h1, h2⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hqi
    exact ⟨r, h1, by simpa only [Int.cast_natCast] using h2⟩
  choose r hr_ndvd hr_sq using hex_r
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  obtain ⟨r0, hr0_ndvd, hr0_sq⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hs0_ndvd
  let r_base : SignedIdx (d + 1) → Zsqrtd (g : ℤ) := fun α =>
    r_neg ^ α.1.val * ∏ i : Fin (d + 1), r i ^ (α.2 i).val
  -- r_base α ^ 2 ≡ (-1)^{α.1} * monomProd q α.2 (mod p^M)
  have hr_base_sq : ∀ α : SignedIdx (d + 1),
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((r_base α) ^ 2 -
          (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
    intro α
    set Pz : Zsqrtd (g : ℤ) := (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ))
    have h1 : Pz ∣ ((r_neg ^ α.1.val) ^ 2 - ((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) := by
      have hcases : α.1.val = 0 ∨ α.1.val = 1 := by omega
      rcases hcases with h | h
      · simp [h]
      · simp only [h, pow_one, ↓reduceIte, Int.cast_neg, Int.cast_one]; exact hr_neg_sq
    have h2 : Pz ∣ ((∏ i : Fin (d + 1), r i ^ (α.2 i).val) ^ 2 -
        ((monomProd q (fun i => (α.2 i).val) : ℤ) : Zsqrtd (g : ℤ))) := by
      rw [← Finset.prod_pow]; dsimp only [monomProd]; push_cast
      have hprod_dvd : ∀ s : Finset (Fin (d + 1)),
          Pz ∣ ((∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) - ∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih =>
          rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
          have hx : Pz ∣ ((r x ^ (α.2 x).val) ^ 2 - (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val) := by
            have hc : (α.2 x).val = 0 ∨ (α.2 x).val = 1 := by omega
            rcases hc with h | h <;> simp [h, hr_sq x]
          have hrew : (r x ^ (α.2 x).val) ^ 2 * (∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) -
              (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val * (∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) =
              ((r x ^ (α.2 x).val) ^ 2 - (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val) *
                (∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) +
              (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val *
                ((∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) - ∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) := by ring
          rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right ih _)
      exact hprod_dvd Finset.univ
    dsimp only [r_base]
    rw [mul_pow, Int.cast_mul]
    set A1 := (r_neg ^ α.1.val) ^ 2
    set B1 := ((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
    set A2 := (∏ i : Fin (d + 1), r i ^ (α.2 i).val) ^ 2
    set B2 := ((monomProd q (fun i => (α.2 i).val) : ℤ) : Zsqrtd (g : ℤ))
    have hrew : A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 A2) (dvd_mul_of_dvd_right h2 B1)
  have hr_base_ndvd : ∀ α : SignedIdx (d + 1), ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r_base α := by
    intro α hd
    have hsq : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_base α) ^ 2 := dvd_pow hd (by norm_num)
    have h1 := hr_base_sq α
    have hp_dvd_pM : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) := by
      have : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self _ (by omega)
      rcases this with ⟨k, hk⟩
      exact ⟨(k : Zsqrtd (g : ℤ)), by rw [hk, Int.cast_mul]⟩
    have hsub := dvd_sub hsq (dvd_trans hp_dvd_pM h1)
    rw [sub_sub_cancel] at hsub
    rw [zsqrtd_int_dvd_iff] at hsub
    have hre : (p : ℤ) ∣ ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) := by
      have := hsub.1
      rwa [Zsqrtd.re_intCast] at this
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hre with hsign | hmon
    · split_ifs at hsign
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp hsign))
      · exact hp_int.not_unit (isUnit_of_dvd_one hsign)
    · exact hmonom_ndvd _ (Int.natCast_dvd_natCast.mp hmon)
  -- 2) 새 부호 함수 sgn_slice 정의: p ∣ (R_μ * r_base α - r0) 이면 +1, 아니면 -1!
  let sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
    if ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0) then 1 else -1
  have hsgn_slice_valid : ∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1 := fun α μ => by
    dsimp only [sgn_slice]; split_ifs <;> simp
  -- 핵심: μ ∈ S_slice α 이면 p ∣ (sgn_slice α μ * R_μ * r_base α - r0)!
  have hsgn_slice_mod_p : ∀ (α : SignedIdx (d + 1)) (μ : Fin (d + 1) → ℕ),
      μ ∈ S_slice α →
      ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0) := by
    intro α μ hμ
    obtain ⟨lam, hlam_f, hlam_eq⟩ := Finset.mem_image.mp hμ
    obtain ⟨hlam_box, hlam_δ, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
    have hrec : lam = fun i => 2 * μ i + (α.2 i).val := by
      funext i; rw [← hlam_eq, ← hlam_mod i]; exact (Nat.div_add_mod (lam i) 2).symm
    have hsgn_lam_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
      rcases hsgn lam hlam_box with h1 | h1 <;> simp [h1] at hlam_δ ⊢ <;> omega
    -- (R_μ * r_base α)^2 ≡ sgn lam * R_lam ≡ sgn lam0 * R_lam0 ≡ r0^2 (mod p)!
    have hsq_p : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 - r0 ^ 2) := by
      have hp_dvd_pM : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) := by
        rcases dvd_pow_self (p : ℤ) (by omega : M ≠ 0) with ⟨k, hk⟩
        exact ⟨(k : Zsqrtd (g : ℤ)), by rw [hk, Int.cast_mul]⟩
      have hA : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 -
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [hsgn_lam_eq, hrec, hmonom_split μ α.2, mul_pow]
        have h1 := dvd_trans hp_dvd_pM (hr_base_sq α)
        have hrew : (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 * (r_base α) ^ 2 -
            (((if α.1.val = 1 then (-1 : ℤ) else 1) * ((monomProd q μ ^ 2 * monomProd q (fun i => (α.2 i).val) : ℕ) : ℤ) : ℤ) : Zsqrtd (g : ℤ)) =
            (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 *
              ((r_base α) ^ 2 - (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right h1 _
      have hB : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [← Int.cast_sub, zsqrtd_int_dvd_iff]
        exact ⟨by simpa [Zsqrtd.re_intCast] using hcoset lam hlam_box, by simp [Zsqrtd.im_intCast]⟩
      have hC : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ)) - r0 ^ 2) :=
        dvd_neg.mp (by simpa only [neg_sub] using dvd_trans hp_dvd_pM hr0_sq)
      have hrew : ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 - r0 ^ 2 =
          (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 -
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ)) - r0 ^ 2) := by ring
      rw [hrew]; exact dvd_add (dvd_add hA hB) hC
    rcases zsqrtd_sq_eq_mod_prime_cases hp hg_nsq hsq_p with hminus | hplus
    · dsimp only [sgn_slice]; rw [if_pos hminus]; simpa using hminus
    · dsimp only [sgn_slice]
      by_cases hm : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0)
      · rw [if_pos hm]; simpa using hm
      · rw [if_neg hm]
        have hrew : ((-1 : ℤ) : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0 =
            -((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α + r0) := by push_cast; ring
        rw [hrew]; exact dvd_neg.mpr hplus
  -- (A) 선형 mod p 코셋 불변량 자동 보존!
  have hcoset_pres : ∀ (α : SignedIdx (d + 1)) (μ₁ μ₂ : Fin (d + 1) → ℕ),
      μ₁ ∈ S_slice α → μ₂ ∈ S_slice α →
      (p : ℤ) ∣ (sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ)) := by
    intro α μ₁ μ₂ h1 h2
    have hd1 := hsgn_slice_mod_p α μ₁ h1
    have hd2 := hsgn_slice_mod_p α μ₂ h2
    have hdiff := dvd_sub hd1 hd2
    have hrew : ((sgn_slice α μ₁ : Zsqrtd (g : ℤ)) * (monomProd q μ₁ : Zsqrtd (g : ℤ)) * r_base α - r0) -
        ((sgn_slice α μ₂ : Zsqrtd (g : ℤ)) * (monomProd q μ₂ : Zsqrtd (g : ℤ)) * r_base α - r0) =
        ((sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ) : ℤ) : Zsqrtd (g : ℤ)) *
          r_base α := by push_cast; ring
    rw [hrew] at hdiff
    -- p ∣ (c * r_base α) in Zsqrtd g ∧ ¬ p ∣ r_base α ⇒ p ∣ c!
    set diff_int : ℤ := sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ)
    by_contra hndvd
    rw [zsqrtd_int_dvd_iff] at hdiff
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      zero_mul, add_zero, mul_zero] at hdiff
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hre : (p : ℤ) ∣ (r_base α).re := (hp_int.dvd_or_dvd hdiff.1).resolve_left hndvd
    have him : (p : ℤ) ∣ (r_base α).im := (hp_int.dvd_or_dvd hdiff.2).resolve_left hndvd
    exact hr_base_ndvd α (zsqrtd_int_dvd_iff.mpr ⟨hre, him⟩)
  -- (B) 홀수 노드 2*m + 1 영점 보존!
  -- 먼저 모든 m < h0, |τ| ≤ T - Δ 에 대해 η(2μ+ε) 형태의 c α = 0 증명!
  have h2_ndvd_p : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
  have hp_ndvd_2 : ¬ p ∣ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega
  have hcop_2p : Nat.Coprime 2 (p ^ S) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_p).pow_right S
  have hbez2 := Nat.gcd_eq_gcd_ab 2 (p ^ S)
  rw [hcop_2p.gcd_eq_one] at hbez2
  set d2 : ℤ := Nat.gcdA 2 (p ^ S)
  have hd2 : ((p : ℤ) ^ S) ∣ (2 * d2 - 1) :=
    ⟨-Nat.gcdB 2 (p ^ S), by
      have h1 : (1 : ℤ) = 2 * d2 + (p : ℤ) ^ S * Nat.gcdB 2 (p ^ S) := by exact_mod_cast hbez2
      linarith only [h1]⟩
  -- 각 lam ∈ S_box 에 대해 e_int lam : ℤ (truncExp S (β lam / 2) 의 mod p^M 근사정수) 선택!
  have hex_eint : ∀ lam : Fin (d + 1) → ℕ, ∃ e : ℤ,
      lam ∈ S_box →
      ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e : ℚ)) := fun lam => by
    by_cases hlam : lam ∈ S_box
    · obtain ⟨hβ1, _, _⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
        (hsgn lam hlam) hsgn0 (hcoset lam hlam)
      have hβ2 : ValGe p 1 (β lam / 2) := by
        simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
      obtain ⟨e, he⟩ := exists_int_approx_of_valGe0 (valGe1_truncExp hp5 hβ2 S) M
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hlam⟩
  choose e_int he_int using hex_eint
  -- 핵심 mod p^M Zsqrtd g 일치: lam ∈ S_box, lam = 2μ + ε, α = (δ, ε) 이면
  -- p^M ∣ (sgn_slice α μ * R_μ * r_base α - e_int lam * r0) in Zsqrtd g!
  have heint_zsqrtd : ∀ (α : SignedIdx (d + 1)) (μ : Fin (d + 1) → ℕ) (hμ : μ ∈ S_slice α),
      let lam : Fin (d + 1) → ℕ := fun i => 2 * μ i + (α.2 i).val
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α -
          (e_int lam : Zsqrtd (g : ℤ)) * r0) := by
    intro α μ hμ lam
    obtain ⟨lam', hlam'_f, hlam'_eq⟩ := Finset.mem_image.mp hμ
    obtain ⟨hlam'_box, hlam'_δ, hlam'_mod⟩ := Finset.mem_filter.mp hlam'_f
    have hlam_eq : lam = lam' := by
      funext i; dsimp only [lam]; rw [← hlam'_eq, ← hlam'_mod i]; exact Nat.div_add_mod (lam' i) 2
    have hlam_box : lam ∈ S_box := hlam_eq ▸ hlam'_box
    have hsgn_lam_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
      rw [hlam_eq]
      rcases hsgn lam' hlam'_box with h1 | h1 <;> simp [h1] at hlam'_δ ⊢ <;> omega
    obtain ⟨hβ1, _, _⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
      (hsgn lam hlam_box) hsgn0 (hcoset lam hlam_box)
    have hβ2 : ValGe p 1 (β lam / 2) := by
      simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
    have he_approx : ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e_int lam : ℚ)) := he_int lam hlam_box
    -- (1) e_int lam ≡ 1 (mod p)
    have he_mod_p : (p : ℤ) ∣ (e_int lam - 1) := by
      have h1 := valGe1_truncExp_sub_one hp5 (by omega : 1 ≤ S) hβ2
      have h2 := valGe_mono (by omega : (1 : ℤ) ≤ (M : ℤ)) he_approx
      have hsub : ((e_int lam - 1 : ℤ) : ℚ) = (truncExp S (β lam / 2) - 1) - (truncExp S (β lam / 2) - (e_int lam : ℚ)) := by
        push_cast; ring
      have hv : ValGe p 1 ((e_int lam - 1 : ℤ) : ℚ) := by rw [hsub]; exact valGe_sub h1 h2
      simpa using dvd_int_of_valGe hv
    -- (2) p^M ∣ (e_int lam ^ 2 * (sgn lam0 * R_lam0) - sgn lam * R_lam) in ℤ
    have he_sq_int : ((p : ℤ) ^ M) ∣
        (e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) - sgn lam * (monomProd q lam : ℤ)) := by
      have hpow2 := valGe1_truncExp_pow hp5 S hβ2 2
      have h2mul : ((2 : ℕ) : ℚ) * (β lam / 2) = β lam := by push_cast; ring
      rw [h2mul] at hpow2
      have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
        have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
        have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
          have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
          exact_mod_cast this
        exact_mod_cast mul_ne_zero h1 h2
      have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
        valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam_box)
      have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
        have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
        have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
        rw [h1γ] at h; exact h
      have he_sq_diff : ValGe p (M : ℤ) ((e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2) := by
        have hrew : (e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2 =
            -(truncExp S (β lam / 2) - (e_int lam : ℚ)) * ((e_int lam : ℚ) + truncExp S (β lam / 2)) := by ring
        rw [hrew]
        have hsum0 : ValGe p 0 ((e_int lam : ℚ) + truncExp S (β lam / 2)) :=
          valGe_add (valGe_int_zero _) (valGe1_truncExp hp5 hβ2 S)
        simpa using valGe_mul (valGe_neg he_approx) hsum0
      have hdiv_val : ValGe p (M : ℤ)
          ((e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
        have hrew : (e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
            ((e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2) +
            ((truncExp S (β lam / 2)) ^ 2 - truncExp S (β lam)) +
            (truncExp S (β lam) - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by ring
        rw [hrew]
        exact valGe_add (valGe_add he_sq_diff (valGe_mono (by dsimp only [M]; omega) hpow2))
          (valGe_mono (by dsimp only [M]; omega) hinv)
      have hmul := valGe_mul hdiv_val (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ)))
      have hrew : ((e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) *
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
          ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) - sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) := by
        rw [sub_mul, div_mul_cancel₀ _ hs0_ne]; push_cast; ring
      rw [hrew, add_zero] at hmul
      exact dvd_int_of_valGe hmul
    -- (3) Zsqrtd g 에서 제곱 합동 + 합 비가분성 ⇒ zsqrtd_sq_sub_dvd_pow!
    set U_z : Zsqrtd (g : ℤ) := (sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α
    set V_z : Zsqrtd (g : ℤ) := (e_int lam : Zsqrtd (g : ℤ)) * r0
    have hUV_sq : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z ^ 2 - V_z ^ 2) := by
      have hsgn_sq : ((sgn_slice α μ : Zsqrtd (g : ℤ)) ^ 2) = 1 := by
        rcases hsgn_slice_valid α μ with h | h <;> rw [h] <;> norm_num
      have hA : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (U_z ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        dsimp only [U_z]
        rw [mul_pow, mul_pow, hsgn_sq, one_mul, hsgn_lam_eq,
            show lam = fun i => 2 * μ i + (α.2 i).val from rfl, hmonom_split μ α.2]
        have hrew : (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 * (r_base α) ^ 2 -
            (((if α.1.val = 1 then (-1 : ℤ) else 1) * ((monomProd q μ ^ 2 * monomProd q (fun i => (α.2 i).val) : ℕ) : ℤ) : ℤ) : Zsqrtd (g : ℤ)) =
            (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 *
              ((r_base α) ^ 2 - (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right (hr_base_sq α) _
      have hB : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [← Int.cast_sub, zsqrtd_int_dvd_iff]
        refine ⟨?_, by rw [Zsqrtd.im_intCast]; exact dvd_zero _⟩
        rw [Zsqrtd.re_intCast]
        have hneg := dvd_neg.mpr he_sq_int
        simpa only [neg_sub] using hneg
      have hC : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) - V_z ^ 2) := by
        dsimp only [V_z]; rw [mul_pow]
        have hrew : ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) -
            (e_int lam : Zsqrtd (g : ℤ)) ^ 2 * r0 ^ 2 =
            -(e_int lam : Zsqrtd (g : ℤ)) ^ 2 * (r0 ^ 2 - ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right hr0_sq _
      have hrew : U_z ^ 2 - V_z ^ 2 =
          (U_z ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ))) +
          (((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) - V_z ^ 2) := by ring
      rw [hrew]; exact dvd_add (dvd_add hA hB) hC
    have hUV_not_plus : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z + V_z) := by
      intro hd_plus
      have hd1 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z - r0) := hsgn_slice_mod_p α μ hμ
      have hd2 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (V_z - r0) := by
        dsimp only [V_z]
        have hrew : (e_int lam : Zsqrtd (g : ℤ)) * r0 - r0 = ((e_int lam - 1 : ℤ) : Zsqrtd (g : ℤ)) * r0 := by
          push_cast; ring
        rw [hrew]
        have h1 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((e_int lam - 1 : ℤ) : Zsqrtd (g : ℤ)) :=
          zsqrtd_int_dvd_iff.mpr ⟨by simpa [Zsqrtd.re_intCast] using he_mod_p, by simp [Zsqrtd.im_intCast]⟩
        exact dvd_mul_of_dvd_left h1 r0
      have h2r0 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((2 : ℤ) * r0) := by
        have hrew : (2 : ℤ) * r0 = (U_z + V_z) - (U_z - r0) - (V_z - r0) := by push_cast; ring
        rw [hrew]; exact dvd_sub (dvd_sub hd_plus hd1) hd2
      rw [zsqrtd_int_dvd_iff] at h2r0
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h => hp_ndvd_2 (Int.ofNat_dvd.mp h)
      have hre : (p : ℤ) ∣ r0.re := by
        have : (p : ℤ) ∣ (2 * r0.re) := by simpa [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using h2r0.1
        exact (hp_int.dvd_or_dvd this).resolve_left h2_ndvd
      have him : (p : ℤ) ∣ r0.im := by
        have : (p : ℤ) ∣ (2 * r0.im) := by simpa [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using h2r0.2
        exact (hp_int.dvd_or_dvd this).resolve_left h2_ndvd
      exact hr0_ndvd (zsqrtd_int_dvd_iff.mpr ⟨hre, him⟩)
    exact zsqrtd_sq_sub_dvd_pow hp hg_nsq hUV_sq hUV_not_plus
  -- 3) 이제 모든 m < h0, |τ| ≤ T - Δ 에서 η(2μ+ε) 슬라이스 합 = 0!
  have hslice_eta_zero : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      ∀ (α : SignedIdx (d + 1)),
        ∑ μ ∈ S_slice α, P_slice α μ *
          (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
          (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) = 0 := by
    intro m hm τ hτ
    -- x0 = m + d2 에서 Hermite 평가!
    set x0 : ℤ := (m : ℤ) + d2
    have heval := signed_truncExpPoly_aux_eval_valGe hp5 hhR hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
      1 0 τ (fun m' τ' hτ' => by
        have : 1 * m'.val + 0 = m'.val := by omega
        rw [this]; exact hzero m'.val m'.isLt τ' (by omega)) x0
    -- ∑ P(lam) * η(lam)^τ * (s_lam R_lam)^m * e_int(lam) 가 p^M 의 배수 (in ℤ)!
    have hsum_int_dvd : ((p : ℤ) ^ M) ∣
        ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
          (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam := by
      have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
        have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
        have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
          have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
          exact_mod_cast this
        exact_mod_cast mul_ne_zero h1 h2
      have hterm_diff : ∀ lam ∈ S_box,
          ValGe p (M : ℤ)
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ)) := by
        intro lam hlam
        obtain ⟨hβ1, hα1, hβα⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
          (hsgn lam hlam) hsgn0 (hcoset lam hlam)
        have hβ2 : ValGe p 1 (β lam / 2) := by
          simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
        have hx0_congr : ValGe p (M : ℤ) ((x0 : ℚ) * α_fun lam - ((m : ℚ) * β lam + β lam / 2)) := by
          have h1 : ValGe p (M : ℤ) ((x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam) := by
            have hrew : (x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam = -(x0 : ℚ) * (β lam - α_fun lam) := by ring
            rw [hrew]; exact valGe_mono (by dsimp only [M]; omega)
              (valGe_mul (valGe_neg (valGe_int_zero (p := p) x0)) hβα)
          have h2 : ValGe p (M : ℤ) ((x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2)) := by
            have hrew : (x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2) =
                ((2 * d2 - 1 : ℤ) : ℚ) * (β lam / 2) := by dsimp only [x0]; push_cast; ring
            rw [hrew]; exact valGe_mono (by dsimp only [M]; omega) (valGe_mul (valGe_int_of_dvd hd2) hβ2)
          have hrew : (x0 : ℚ) * α_fun lam - ((m : ℚ) * β lam + β lam / 2) =
              ((x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam) +
              ((x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2)) := by ring
          rw [hrew]; exact valGe_add h1 h2
        have harg1 : ValGe p 1 ((x0 : ℚ) * α_fun lam) := by
          simpa using valGe_mul (valGe_int_zero (p := p) x0) hα1
        have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by
          simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
        have hstep1 := valGe1_truncExp_sub hp5 S harg1 (valGe_add hmβ hβ2) hx0_congr
        have hstep2 : ValGe p (M : ℤ) (-(truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / 2) -
            truncExp S ((m : ℚ) * β lam + β lam / 2))) :=
          valGe_mono (by dsimp only [M]; omega) (valGe_neg (valGe1_truncExp_add hp5 S hmβ hβ2))
        have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
          valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
        have hstep3 : ValGe p (M : ℤ)
            (truncExp S ((m : ℚ) * β lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
          have hp_pow := valGe_neg (valGe1_truncExp_pow hp5 S hβ1 m)
          have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
              (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
            have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
            have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
                ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
            rw [h1γ] at h; exact h
          have ha0 := valGe1_truncExp hp5 hβ1 S
          have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
            have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
                1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
            rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
          have hpow_d : ValGe p ((S - S / 4 : ℕ) : ℤ)
              ((truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
            have hfact : (truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
                (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
                ∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
                  (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                    ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
              cases hm' : m with
              | zero => simp
              | succ k =>
                have := geom_sum₂_mul (truncExp S (β lam))
                  (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                    ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
                rw [mul_comm] at this; exact this.symm
            rw [hfact]
            have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
                (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
              valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
            simpa using valGe_mul hinv hg0
          have hrew : truncExp S ((m : ℚ) * β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
              -((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam)) +
              ((truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
          rw [hrew]; exact valGe_mono (by dsimp only [M]; omega) (valGe_add hp_pow hpow_d)
        have hstep4 : ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e_int lam : ℚ)) := he_int lam hlam
        have hratio0 : ValGe p 0 ((((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
          have h1 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
            have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
                1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
            rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
          simpa using valGe_pow h1 m
        have hrew : truncExp S ((x0 : ℚ) * α_fun lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ) =
            (truncExp S ((x0 : ℚ) * α_fun lam) - truncExp S ((m : ℚ) * β lam + β lam / 2)) +
            (-(truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / 2) -
              truncExp S ((m : ℚ) * β lam + β lam / 2))) +
            (truncExp S ((m : ℚ) * β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) * truncExp S (β lam / 2) +
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m *
              (truncExp S (β lam / 2) - (e_int lam : ℚ)) := by ring
        rw [hrew]
        refine valGe_add (valGe_add (valGe_add hstep1 hstep2) ?_) ?_
        · simpa using valGe_mul hstep3 (valGe1_truncExp hp5 hβ2 S)
        · simpa using valGe_mul hratio0 hstep4
      have hdiff_all : ValGe p (M : ℤ)
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ))) := by
        refine valGe_sum fun lam hlam => ?_
        have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
          have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
          have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
            simpa using valGe_prod (p := p) (s := Finset.univ)
              (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
              (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
          simpa using valGe_mul h1 h2
        simpa using valGe_mul hP0 (hterm_diff lam hlam)
      have heval' : ValGe p (M : ℤ)
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            truncExp S ((x0 : ℚ) * α_fun lam)) := by
        simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] using heval
      have hsub := valGe_sub heval' hdiff_all
      have hrew : (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            truncExp S ((x0 : ℚ) * α_fun lam)) -
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ))) =
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m := by
        push_cast; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun lam _ => by rw [div_pow]; ring
      rw [hrew] at hsub
      have hpow0 : ValGe p 0 (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
        have h1 := valGe_pow (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ))) m
        rwa [mul_zero] at h1
      have hmul := valGe_mul hsub hpow0
      have hne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m ≠ 0 := pow_ne_zero m hs0_ne
      have hcancel : ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m *
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m =
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) := div_mul_cancel₀ _ hne
      rw [hcancel, add_zero] at hmul
      exact dvd_int_of_valGe hmul
    -- 이제 Zsqrtd g 에서 r0 를 곱하고, e_int(lam) * r0 ≡ sgn_slice α μ * R_μ * r_base α (mod p^M) 치환!
    let c : SignedIdx (d + 1) → ℤ := fun α =>
      (∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) *
      ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m
    have hrad_sum_dvd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ∑ α : SignedIdx (d + 1), (c α : Zsqrtd (g : ℤ)) * r_base α := by
      -- fiberwise 분해: ∑_{lam ∈ S_box} ... * (e_int lam * r0) ≡ ∑_α c α * r_base α (mod p^M)!
      have h1 : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
            ((e_int lam : Zsqrtd (g : ℤ)) * r0) := by
        have hpull : ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int lam : Zsqrtd (g : ℤ)) * r0) =
            ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : Zsqrtd (g : ℤ)) * r0 := by
          push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hpull]
        have hd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
            ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : Zsqrtd (g : ℤ)) :=
          zsqrtd_int_dvd_iff.mpr ⟨by rw [Zsqrtd.re_intCast]; exact hsum_int_dvd, by rw [Zsqrtd.im_intCast]; exact dvd_zero _⟩
        exact dvd_mul_of_dvd_left hd r0
      -- S_box 를 SignedIdx (d + 1) 로 fiberwise 분해
      let g_idx : (Fin (d + 1) → ℕ) → SignedIdx (d + 1) := fun lam =>
        (⟨if sgn lam = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
         fun i => ⟨lam i % 2, Nat.mod_lt _ (by norm_num)⟩)
      have hfib : ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
            ((e_int lam : Zsqrtd (g : ℤ)) * r0) =
          ∑ α : SignedIdx (d + 1), ∑ μ ∈ S_slice α,
            ((P_slice α μ * (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
              ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              ((sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m)) : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int (fun i => 2 * μ i + (α.2 i).val) : Zsqrtd (g : ℤ)) * r0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_box)
          (t := (Finset.univ : Finset (SignedIdx (d + 1)))) (g := g_idx) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hfilt_eq : S_box.filter (fun lam => g_idx lam = α) =
            S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
              ∀ i, lam i % 2 = (α.2 i).val) := by
          ext lam; simp only [g_idx, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, funext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / 2) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2.2; have hm2 := (Finset.mem_filter.mp h2).2.2
          funext i; have hdiv : lam₁ i / 2 = lam₂ i / 2 := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) 2; have h2' := Nat.div_add_mod (lam₂ i) 2
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          obtain ⟨hlam_box, hlam_δ, hlam_mod⟩ := Finset.mem_filter.mp hlam
          have hrec : (fun i => 2 * (lam i / 2) + (α.2 i).val) = lam := by
            funext i; rw [← hlam_mod i]; exact Nat.div_add_mod (lam i) 2
          have hsgn_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
            rcases hsgn lam hlam_box with h1 | h1 <;> simp [h1] at hlam_δ ⊢ <;> omega
          have hsgn_sq : (sgn_slice α (fun i => lam i / 2)) ^ 2 = 1 := by
            rcases hsgn_slice_valid α (fun i => lam i / 2) with h | h <;> rw [h] <;> norm_num
          have hpow_eq : ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
              (sgn lam * (monomProd q lam : ℤ)) ^ m := by
            have hm_eq : monomProd q lam = monomProd q (fun i => lam i / 2) ^ 2 * monomProd q (fun i => (α.2 i).val) := by
              conv_lhs => rw [← hrec]
              exact hmonom_split _ _
            have h2m : (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
                ((monomProd q (fun i => lam i / 2) : ℤ) ^ 2) ^ m := by
              rw [pow_mul, mul_pow, hsgn_sq, one_mul]
            rw [hm_eq, hsgn_eq, h2m, ← mul_pow]
            push_cast; congr 1; ring
          dsimp only [P_slice]; rw [hrec]
          congr 1; exact_mod_cast (by rw [← hpow_eq]; ring :
            P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
            P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) * (sgn lam * (monomProd q lam : ℤ)) ^ m)
      have hdiff_rad : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          ((∑ α : SignedIdx (d + 1), (c α : Zsqrtd (g : ℤ)) * r_base α) -
            (∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int lam : Zsqrtd (g : ℤ)) * r0))) := by
        rw [hfib, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun α _ => ?_
        have hc_expand : (c α : Zsqrtd (g : ℤ)) * r_base α =
            ∑ μ ∈ S_slice α,
              ((P_slice α μ * (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
                ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
                ((sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m)) : ℤ) : Zsqrtd (g : ℤ)) *
              ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) := by
          dsimp only [c]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [pow_succ]; ring
        rw [hc_expand, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun μ hμ => ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (heint_zsqrtd α μ hμ) _
      have hadd := dvd_add hdiff_rad h1
      simpa only [sub_add_cancel] using hadd
    -- signedRadMat_padic_dvd ⇒ p^M ∣ det(signedRadMat q c), 그런데 |det| < p^M ⇒ c = 0!
    have hdet_dvd : ((p : ℤ) ^ M) ∣ (signedRadMat q c).det :=
      signedRadMat_padic_dvd hr_neg_sq hr_sq hrad_sum_dvd
    have hc_all_zero : ∀ α : SignedIdx (d + 1), c α = 0 := by
      by_contra hne; push Not at hne
      have hdet_ne : (signedRadMat q c).det ≠ 0 := signedRadMat_det_ne_zero hq_inj hq_prime hne
      have hpM_le : (p : ℝ) ^ M ≤ ‖((signedRadMat q c).det : ℂ)‖ := by
        have hle_z : (p : ℤ) ^ M ≤ |(signedRadMat q c).det| :=
          sqp_int_le_abs_of_dvd hdet_ne hdet_dvd
        have hle_r : (p : ℝ) ^ M ≤ (|(signedRadMat q c).det| : ℝ) := by exact_mod_cast hle_z
        simpa [Complex.norm_intCast] using hle_r
      rw [signedRadMat_det_eq_prod_complex (fun i => (hq_prime i).pos) c, norm_prod] at hpM_le
      set U_arch : ℝ := ∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2)
      have hprod_le : ∏ s : SignedIdx (d + 1), ‖signedRadEigenval q c s‖ ≤ U_arch ^ (2 ^ (d + 2)) := by
        have hcard : Fintype.card (SignedIdx (d + 1)) = 2 ^ (d + 2) := by
          simp only [SignedIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
          simp [pow_succ, mul_comm]
        calc ∏ s : SignedIdx (d + 1), ‖signedRadEigenval q c s‖
            ≤ ∏ _s : SignedIdx (d + 1), U_arch :=
              Finset.prod_le_prod (fun s _ => norm_nonneg (signedRadEigenval q c s))
                (fun s _ => signedRadEigenval_le_sum_box (fun i => (hq_prime i).pos) b S_box P sgn
                  sgn_slice hsgn_slice_valid m τ s)
          _ = U_arch ^ (2 ^ (d + 2)) := by rw [Finset.prod_const, Finset.card_univ, hcard]
      linarith only [hpM_le, hprod_le, harch m hm τ hτ]
    intro α
    have hc0 := hc_all_zero α
    dsimp only [c] at hc0
    have hfac_ne : ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m ≠ 0 := by
      refine pow_ne_zero m (mul_ne_zero ?_ ?_)
      · split_ifs <;> norm_num
      · exact_mod_cast (Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos _).ne'
    exact (mul_eq_zero.mp hc0).resolve_right hfac_ne
  -- 4) 이항 전개로 η(2μ+ε) → 2*η(μ) → PsiSigned(S_slice, P_slice, sgn_slice, 2m+1, τ) = 0!
  refine ⟨sgn_slice, hsgn_slice_valid, hcoset_pres, ?_⟩
  intro α m hm τ hτ
  have hgen : ∀ (s : Finset (Fin d)) (τ₁ τ₂ : Fin d → ℕ),
      (∑ j : Fin d, τ₁ j) + (∑ j ∈ s, τ₂ j) ≤ T - Δ →
      ∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
        (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro τ₁ τ₂ hsum
      simp only [Finset.sum_empty, add_zero] at hsum
      simp only [Finset.prod_empty, mul_one]
      exact hslice_eta_zero m hm τ₁ hsum α
    | insert a s has ih =>
      intro τ₁ τ₂ hsum
      rw [Finset.sum_insert has] at hsum
      have hlin : ∀ μ : Fin (d + 1) → ℕ,
          (2 : ℤ) * etaCoord b μ a =
            etaCoord b (fun i => 2 * μ i + (α.2 i).val) a - etaCoord b (fun i => (α.2 i).val) a := fun μ => by
        dsimp only [etaCoord]; push_cast; ring
      have hexp : ∀ μ : Fin (d + 1) → ℕ,
          P_slice α μ *
            (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
            (∏ j ∈ insert a s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
            (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) =
          ∑ r ∈ Finset.range (τ₂ a + 1),
            ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
              (P_slice α μ *
                (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                  (Function.update τ₁ a (τ₁ a + r) j)) *
                (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) := fun μ => by
        rw [Finset.prod_insert has, hlin μ, sub_eq_add_neg, add_pow]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
              (Function.update τ₁ a (τ₁ a + r) j) =
            (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
              (etaCoord b (fun i => 2 * μ i + (α.2 i).val) a) ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (Function.update τ₁ a (τ₁ a + r) j) =
              ∏ j ∈ Finset.univ.erase a, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j) :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ μ ∈ S_slice α, _
          = ∑ μ ∈ S_slice α, ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
                (P_slice α μ *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) :=
            Finset.sum_congr rfl fun μ _ => hexp μ
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
                ∑ μ ∈ S_slice α, P_slice α μ *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ τ₂ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ₁ a (τ₁ a + r) j =
                (∑ j : Fin d, τ₁ j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ₁ a (τ₁ a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ₁ j :=
                Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ₁ a (τ₁ a + r)) τ₂ (by omega)]
        _ = 0 := by simp
  have h0 := hgen Finset.univ 0 τ (by simpa using hτ)
  have hmul_eq : (2 : ℤ) ^ (∑ j : Fin d, τ j) *
      PsiSigned q b (S_slice α) (P_slice α) (sgn_slice α) (2 * m + 1) τ = 0 := by
    rw [← h0]; dsimp only [PsiSigned]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    have hprod_2 : ∏ j : Fin d, ((2 : ℤ) * etaCoord b μ j) ^ (τ j) =
        (2 : ℤ) ^ (∑ j : Fin d, τ j) * ∏ j : Fin d, (etaCoord b μ j) ^ (τ j) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => mul_pow _ _ _
    rw [hprod_2]; ring
  exact (mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero _ (by norm_num))

end AbcResearch
