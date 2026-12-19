/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Core.BesicovitchAndHermite

/-!
# 모듈 26: 순수 유리다항식 배가 외삽 임의 차원 $p$-진 Baker 정리 (`PadicNLogBaker`)

## 독창적 수학 아키텍처 (Zero `Padic`, Zero Kummer, Zero Wüstholz!)
임의의 $n \ge 2$개의 서로 다른 소수 $q_0, \dots, q_{n-1}$, 이들을 나누지 않는 임의의 소수 $p \ge 2$,
임의의 지수 벡터 $u, v : \mathrm{Fin}\, n \to \mathbb{N}$ ($\max u_i, v_i \le B$,
$\prod q_i^{u_i} \neq \prod q_i^{v_i}$)에 대해:
$$v_p\!\left(\left|\prod_{i=0}^{n-1} q_i^{u_i} - \prod_{i=0}^{n-1} q_i^{v_i}\right|\right)$$
의 명시적 상계(소수 $p$에 대해 다항, $\Omega = \prod \log q_i$에 대해 다항,
높이 $B$에 대해 순수 다중로그 $(\log B)^{O(n^2)}$!)를 **완전히 초등적인 유리다항식 대수만으로** 증명한다!

핵심 아이디어 4단계:
1. **균일 $p^3$-합동화**: $e_p := p^2(p-1)$ ($p \ge 3$), $e_2 := 4$로 두면 모든 소수 $p \ge 2$에 대해
   균일하게 $Q_i := q_i^{e_p} \equiv 1 \pmod{p^3}$! ($p = 2$와 $p \ge 3$의 분기가 엔진 내부에서 완전히 소멸!)
2. **유리수 절단 지수·로그 (`truncExp`, `truncLog`)**:
   $\mathbb{Q}_p$ 완비화나 수렴 해석학 없이, $\mathbb{Q}$ 위의 유한합
   $E_S(a) = \sum_{k < S} a^k / k!$, $L_S(\gamma) = \sum_{1 \le k < S} (-1)^{k-1} \gamma^k / k$가
   $v_p(a), v_p(\gamma) \ge 3$ 하에서 법 $p^{2S}$로 완벽한 지수·로그 법칙을 만족함을 대수적으로 증명!
3. **순수 $\mathbb{Q}[X]$ Hermite 평가 정리 (`padic_hermite_poly_valGe`)**:
   차수 $< S = h \Delta$인 다항식 $F_S(X) \in \mathbb{Q}[X]$에 대해 Hermite 보간은 **잉여항이 항등적으로 $0$**!
   $L_i(i + y)^\Delta$의 형식 역원을 $u = y / p^{\lfloor \log_p h \rfloor}$로 치환해 $p$-진 분모 손실
   $\le \Delta h + \Delta \lfloor \log_p h \rfloor \le \frac{5}{4} S$를 20줄로 증명!
4. **$K$-단계 배가 외삽 + Vandermonde 모순**:
   각 단계 $k = 0, \dots, K-1$에서 노드 수 $h_k = 2^k h_0$를 2배씩 확장하며 $M_k = (K - k)\Delta$를
   $\Delta$씩 소모해 최종 $h_K = 2^K h_0 \ge N = |\mathrm{Box}\, L|$에 도달,
   서로 다른 소인수분해 원소 $R_\lambda = \prod Q_i^{\lambda_i}$에 `Matrix.det_vandermonde`를 적용해
   $P \equiv 0$ 모순을 도출!
-/

namespace AbcResearch

open Polynomial Matrix

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa using map_sum (Polynomial.lcoeff ℚ n) f s

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma eval_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

lemma sun_pow_padicValNat_dvd (p a : ℕ) [Fact p.Prime] :
    p ^ padicValNat p a ∣ a := (padicValNat_dvd_iff _ _).mpr (.inr le_rfl)

lemma sun_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
  map_prod (show ℤ →* ℕ from ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩) f s

private lemma mult_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (dvd_trans (sun_pow_padicValNat_dvd p a) hab)

private lemma mult_eq_zero_of_not_dvd {p a : ℕ} [Fact p.Prime] (h : ¬ p ∣ a) :
    padicValNat p a = 0 := by
  by_contra hne
  exact h (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hne))

private lemma prime_dvd_finset_prod_iff {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) :
    p ∣ (∏ i ∈ s, f i) ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-! ## 1. 순수 유리수 $p$-진 평가 술어 (`ValGe`) 및 기본 보조정리 -/

/-- `x : ℚ`의 $p$-진 평가가 `k : ℤ` 이상임을 나타내는 0-안전 술어 (`x = 0`을 별도 분기 없이 흡수!). -/
def ValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (h : k₁ ≤ k₂) (hx : ValGe p k₂ x) :
    ValGe p k₁ x := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (le_trans h hx)

lemma valGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : ValGe p k x) : ValGe p k (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  · by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right; rwa [padicValRat.neg]

lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · rw [add_zero]; exact Or.inr hx
      · right
        have hmin : min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
          padicValRat.min_le_padicValRat_add hxy
        exact le_trans (le_min hx hy) hmin

lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x - y) := by
  rw [sub_eq_add_neg]; exact valGe_add hx (valGe_neg hy)

lemma valGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {k : ℤ}
    (hf : ∀ i ∈ s, ValGe p k (f i)) : ValGe p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : ValGe p k₁ x) (hy : ValGe p k₂ y) : ValGe p (k₁ + k₂) (x * y) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  by_cases h1 : y = 0
  · subst h1; simp [valGe_zero]
  rcases hx with rfl | hx
  · exact absurd rfl h0
  rcases hy with rfl | hy
  · exact absurd rfl h1
  right
  rw [padicValRat.mul h0 h1]
  omega

lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} (hx : ValGe p k x) :
    ∀ m : ℕ, ValGe p ((m : ℤ) * k) (x ^ m)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    right; simp [padicValRat.one]
  | m + 1 => by
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k by push_cast; ring]
    exact valGe_mul (valGe_pow hx m) hx

lemma valGe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, ValGe p (g i) (f i)) :
    ValGe p (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; right; simp [padicValRat.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact valGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_int_zero {p : ℕ} [Fact p.Prime] (a : ℤ) : ValGe p 0 (a : ℚ) := by
  by_cases h0 : a = 0
  · subst h0; simp [valGe_zero]
  · right
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _

lemma valGe_nat_zero {p : ℕ} [Fact p.Prime] (n : ℕ) : ValGe p 0 (n : ℚ) := by
  simpa using valGe_int_zero (p := p) (n : ℤ)

lemma valGe_int_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ} (h : (p : ℤ) ^ k ∣ a) :
    ValGe p (k : ℤ) (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  push_cast
  have hp : ValGe p 1 (p : ℚ) := by
    right; rw [padicValRat.self (Fact.out : p.Prime).one_lt]
  have hpk := valGe_pow hp k
  simp only [mul_one] at hpk
  have hc := valGe_int_zero (p := p) c
  simpa using valGe_mul hpk hc

lemma dvd_int_of_valGe {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ}
    (h : ValGe p (k : ℤ) (a : ℚ)) : (p : ℤ) ^ k ∣ a := by
  by_cases ha : a = 0
  · subst ha; exact dvd_zero _
  · rcases h with h0 | hle
    · exact absurd (Int.cast_eq_zero.mp h0) ha
    · rw [padicValRat.of_int] at hle
      have hnat : k ≤ padicValInt p a := by exact_mod_cast hle
      exact (padicValInt_dvd_iff k a).mpr (Or.inr hnat)

lemma valGe_div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℕ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (padicValNat p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_nat]
      omega

lemma valGe_div_int {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℤ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (padicValInt p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_int]
      omega

lemma valGe_inv_of_not_dvd_int {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) : ValGe p 0 ((m : ℚ)⁻¹) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hv0 : padicValInt p m = 0 := by
    rw [padicValInt]
    apply mult_eq_zero_of_not_dvd
    intro hd
    exact hm (Int.dvd_natAbs.mp (by exact_mod_cast hd))
  have h1 := valGe_div_int (p := p) hm0 (valGe_nat_zero (p := p) 1)
  simp only [hv0, Nat.cast_zero, sub_zero, Nat.cast_one, one_div] at h1
  exact h1

/-- 모든 소수 $p \ge 2$와 모든 $k \ge 1$에 대해 `padicValNat p k ≤ k - 1`. -/
lemma multiplicity_le_pred {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    padicValNat p k ≤ k - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow_le : p ^ padicValNat p k ≤ k :=
    Nat.le_of_dvd hk (sun_pow_padicValNat_dvd p k)
  have h2pow : 2 ^ padicValNat p k ≤ p ^ padicValNat p k :=
    Nat.pow_le_pow_left hp2 _
  have hlt : padicValNat p k < 2 ^ padicValNat p k := Nat.lt_two_pow_self
  omega

/-- 모든 소수 $p \ge 2$와 모든 $n \in \mathbb{N}$에 대해 `padicValNat p n! ≤ n`
(귀납법: `padicValNat p n! = ∑_{i=1}^{b-1} n / p^i` 보다 훨씬 간단한 5줄 귀납 증명!). -/
lemma padicVal_factorial_le {p : ℕ} [Fact p.Prime] (n : ℕ) :
    padicValNat p n.factorial ≤ n :=
  _root_.padicValNat_factorial_le p n

/-- `h ≥ 16`과 모든 소수 `p ≥ 2`에 대해 `4 * Nat.log p h ≤ h`. -/
lemma four_mul_log_le {p h : ℕ} (hp : 2 ≤ p) (hh : 16 ≤ h) :
    4 * Nat.log p h ≤ h := by
  set k := Nat.log p h
  by_cases hk : k ≤ 3
  · omega
  · have hk4 : 4 ≤ k := by omega
    have hpow : p ^ k ≤ h := Nat.pow_log_le_self p (by omega)
    have h2pow : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
    have h4k : ∀ m : ℕ, 4 ≤ m → 4 * m ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h4 : m = 3
        · subst h4; norm_num
        · have hm4 : 4 ≤ m := by omega
          have := ih hm4
          rw [pow_succ]; omega
    exact le_trans (h4k k hk4) (le_trans h2pow hpow)

/-- 균일 지수 `padicExp p`: 모든 소수 `p ≥ 2`와 `p ∤ q`에 대해 `p^3 ∣ q^(padicExp p) - 1`! -/
def padicExp (p : ℕ) : ℕ :=
  if p = 2 then 4 else p * p * (p - 1)

lemma padicExp_pos {p : ℕ} (hp : p.Prime) : 1 ≤ padicExp p := by
  unfold padicExp
  split_ifs with h2
  · omega
  · have := hp.two_le
    have h1 : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
    have h2' : 1 ≤ p - 1 := by omega
    exact Nat.mul_pos h1 h2'

lemma padicExp_le_cube {p : ℕ} (hp : p.Prime) : padicExp p ≤ p ^ 3 := by
  unfold padicExp
  split_ifs with h2
  · subst h2; norm_num
  · have := hp.two_le
    calc p * p * (p - 1) ≤ p * p * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p ^ 3 := by ring

/-- 핵심 합동식: 임의의 소수 `p ≥ 2`와 `¬ p ∣ q`에 대해 `(p : ℤ) ^ 3 ∣ (q : ℤ) ^ (padicExp p) - 1`! -/
lemma pow_padicExp_sub_one_dvd {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) :
    ((p : ℤ) ^ 3) ∣ ((q : ℤ) ^ (padicExp p) - 1) := by
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hq).symm
  unfold padicExp
  split_ifs with h2
  · subst h2
    -- q 는 홀수 ⇒ q = 2k + 1 ⇒ q^4 - 1 = (q-1)(q+1)(q^2+1) 은 16의 배수 (8의 배수)!
    have hodd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) hq
      · exact h1
    have hq_eq : (q : ℤ) = 2 * ((q / 2 : ℕ) : ℤ) + 1 := by
      have := Nat.div_add_mod q 2; omega
    set k : ℤ := ((q / 2 : ℕ) : ℤ)
    have hfact : (q : ℤ) ^ 4 - 1 = 8 * (k * (k + 1) * (2 * k ^ 2 + 2 * k + 1)) := by
      rw [hq_eq]; ring
    rw [hfact]
    exact ⟨k * (k + 1) * (2 * k ^ 2 + 2 * k + 1), by ring⟩
  · -- p ≥ 3: 오일러 정리 q^(φ(p^3)) ≡ 1 (mod p^3), φ(p^3) = p^2 * (p - 1)!
    have hphi : Nat.totient (p ^ 3) = p * p * (p - 1) := by
      rw [Nat.totient_prime_pow hp (by norm_num : 0 < 3)]; ring
    have hcop3 : Nat.Coprime q (p ^ 3) := hcop.pow_right 3
    have heuler := Nat.ModEq.pow_totient hcop3
    rw [hphi] at heuler
    -- heuler : q ^ (p * p * (p - 1)) ≡ 1 [MOD p ^ 3]
    have hle : 1 ≤ q ^ (p * p * (p - 1)) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact hq (dvd_zero p))
    have hdvd_nat : p ^ 3 ∣ q ^ (p * p * (p - 1)) - 1 :=
      (Nat.modEq_iff_dvd' hle).mp heuler.symm
    have hdvd_int : ((p ^ 3 : ℕ) : ℤ) ∣ ((q ^ (p * p * (p - 1)) - 1 : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr hdvd_nat
    rw [Nat.cast_sub hle] at hdvd_int
    push_cast at hdvd_int
    exact hdvd_int

/-! ## 2. 순수 $\mathbb{Q}$ 절단 지수·로그 (`truncExp`, `truncLog`) 및 법 $p^{2S}$ 항등식 -/

/-- 절단 지수: `truncExp S a = ∑_{k=0}^{S-1} a^k / k!`. -/
def truncExp (S : ℕ) (a : ℚ) : ℚ :=
  ∑ k ∈ Finset.range S, a ^ k / (k.factorial : ℚ)

/-- 절단 로그: `truncLog S γ = ∑_{k=1}^{S-1} (-1)^(k-1) * γ^k / k`. -/
def truncLog (S : ℕ) (γ : ℚ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 S, ((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)

/-- `ValGe p 3 a`이면 각 항 `a^k / k!`는 `ValGe p (2 * k)`를 만족한다! -/
lemma valGe_pow_div_factorial {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : ValGe p 3 a) (k : ℕ) :
    ValGe p (2 * (k : ℤ)) (a ^ k / (k.factorial : ℚ)) := by
  have h1 := valGe_pow ha k
  have h2 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) h1
  have hfac := padicVal_factorial_le (p := p) k
  refine valGe_mono ?_ h2
  omega

/-- `ValGe p 3 γ`이면 각 로그 항 `(-1)^(k-1) * γ^k / k` ($k \ge 1$)는 `ValGe p (2 * k + 1)`를 만족한다! -/
lemma valGe_log_term {p : ℕ} [Fact p.Prime] {γ : ℚ} (hγ : ValGe p 3 γ) {k : ℕ} (hk : 1 ≤ k) :
    ValGe p (2 * (k : ℤ) + 1) (((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)) := by
  have hpow := valGe_pow hγ k
  have hsign : ValGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
    have : ((-1 : ℚ) ^ (k - 1)) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
    rw [this]; exact valGe_int_zero _
  have hmul := valGe_mul hsign hpow
  simp only [zero_add] at hmul
  have hdiv := valGe_div_nat (p := p) (by omega : k ≠ 0) hmul
  have hvk := multiplicity_le_pred (p := p) hk
  refine valGe_mono ?_ hdiv
  omega

/-- `ValGe p 3 γ`이면 `ValGe p 3 (truncLog S γ)`! -/
lemma valGe_truncLog {p : ℕ} [Fact p.Prime] {γ : ℚ} (hγ : ValGe p 3 γ) (S : ℕ) :
    ValGe p 3 (truncLog S γ) := by
  unfold truncLog
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  refine valGe_mono ?_ (valGe_log_term hγ hk1)
  omega

/-- `ValGe p 3 a`이면 `ValGe p 0 (truncExp S a)`! -/
lemma valGe_truncExp {p : ℕ} [Fact p.Prime] {a : ℚ} (ha : ValGe p 3 a) (S : ℕ) :
    ValGe p 0 (truncExp S a) := by
  unfold truncExp
  refine valGe_sum fun k _ => valGe_mono (by omega) (valGe_pow_div_factorial ha k)

/-- **정리 26.1 (절단 지수 덧셈 법칙)**:
`ValGe p 3 a`, `ValGe p 3 b`이면
`ValGe p (2 * S) (truncExp S a * truncExp S b - truncExp S (a + b))`! -/
lemma truncExp_add_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b) :
    ValGe p (2 * (S : ℤ)) (truncExp S a * truncExp S b - truncExp S (a + b)) := by
  unfold truncExp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  -- (a + b)^k / k! = ∑_{i+j=k} (a^i / i!) * (b^j / j!)
  have hbinom : ∀ k : ℕ, (a + b) ^ k / (k.factorial : ℚ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) := by
    intro k
    rw [add_pow, Finset.sum_div]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (a ^ i / (i.factorial : ℚ)) * (b ^ j / (j.factorial : ℚ))) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hki_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hsub_ne : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [hki_ne, hi_ne, hsub_ne]
    rw [← hch]; ring
  -- S 영역을 i + j < S 와 i + j ≥ S 로 분할!
  let low : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ij.1 + ij.2 < S)
  let high : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ¬ (ij.1 + ij.2 < S))
  have hsplit : ∑ ij ∈ Finset.range S ×ˢ Finset.range S,
      (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      (∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) +
      (∑ ij ∈ high, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow_eq : ∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      ∑ k ∈ Finset.range S, (a + b) ^ k / (k.factorial : ℚ) := by
    simp_rw [hbinom]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [low, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, hlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, hk⟩
    · intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsplit, hlow_eq, add_sub_cancel_left]
  refine valGe_sum fun ij hij => ?_
  have hge : S ≤ ij.1 + ij.2 := by
    have := (Finset.mem_filter.mp hij).2; omega
  have h1 := valGe_pow_div_factorial ha ij.1
  have h2 := valGe_pow_div_factorial hb ij.2
  refine valGe_mono ?_ (valGe_mul h1 h2)
  omega

/-- 절단 지수 거듭제곱 법칙: `ValGe p (2 * S) ((truncExp S a)^m - truncExp S (m * a))`. -/
lemma truncExp_pow_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {a : ℚ}
    (ha : ValGe p 3 a) : ∀ m : ℕ,
    ValGe p (2 * (S : ℤ)) ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a))
  | 0 => by
    by_cases hS : S = 0
    · subst hS; simp only [Nat.cast_zero, mul_zero, pow_zero, truncExp, Finset.range_zero, Finset.sum_empty, sub_zero]; exact valGe_nat_zero 1
    · have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
      simp [h0, valGe_zero]
  | m + 1 => by
    have ih := truncExp_pow_valGe S ha m
    have hma : ValGe p 3 ((m : ℚ) * a) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m) ha
    have hadd := truncExp_add_valGe S hma ha
    have hrew : (truncExp S a) ^ (m + 1) - truncExp S (((m + 1 : ℕ) : ℚ) * a) =
        ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a)) * truncExp S a +
        (truncExp S ((m : ℚ) * a) * truncExp S a - truncExp S ((m : ℚ) * a + a)) := by
      push_cast; rw [pow_succ]; ring
    rw [hrew]
    refine valGe_add ?_ hadd
    simpa using valGe_mul ih (valGe_truncExp ha S)

/-- **정리 26.2 (절단 지수·로그 역함수 법칙)**:
`ValGe p 3 γ`이면 `ValGe p (2 * S) (truncExp S (truncLog S γ) - (1 + γ))`!
순수 형식 다항식 미분방정식 `(1 + X) * P'(X) ≡ P(X) (mod X^(S-1))`에 의한 완전 대수적 증명! -/
lemma truncExp_truncLog_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {γ : ℚ}
    (hγ : ValGe p 3 γ) :
    ValGe p (2 * (S : ℤ)) (truncExp S (truncLog S γ) - (1 + γ)) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Nat.cast_zero, mul_zero, truncExp, Finset.range_zero, Finset.sum_empty, zero_sub]
    exact valGe_neg (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ))
  by_cases hS1 : S = 1
  · subst hS1
    simp only [Nat.cast_one, mul_one, truncExp, truncLog, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : (1 : ℚ) - (1 + γ) = -γ := by ring
    rw [this]
    exact valGe_neg (valGe_mono (by omega) hγ)
  have hS2 : 2 ≤ S := by omega
  -- 1) 다항식 E_poly(X) = ∑_{m < S} X^m / m!, L_poly(X) = ∑_{1 ≤ k < S} (-1)^(k-1) X^k / k,
  --    P(X) = E_poly(L_poly(X)) ∈ ℚ[X] 를 정의하고, 차수 < S 의 계수가 정확히 1 + X 임을 증명!
  let E_poly : ℚ[X] := ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * X ^ m
  let L_poly : ℚ[X] := ∑ k ∈ Finset.Ico 1 S, C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k
  let P_poly : ℚ[X] := E_poly.comp L_poly
  have hL_coeff0 : L_poly.coeff 0 = 0 := by
    simp only [L_poly, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hne : (0 : ℕ) ≠ k := by omega
    simp [hne]
  have hL_eval0 : L_poly.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hL_coeff0]
  have hE_deriv : Polynomial.derivative E_poly =
      ∑ m ∈ Finset.range (S - 1), C ((m.factorial : ℚ)⁻¹) * X ^ m := by
    dsimp only [E_poly]
    rw [map_sum]
    have hsplit : Finset.range S = insert 0 ((Finset.range (S - 1)).image (· + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk; cases k with | zero => left; rfl | succ k => right; exact ⟨k, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    simp only [pow_zero, mul_one, derivative_C, zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.factorial_succ]; push_cast
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  have hL_deriv : Polynomial.derivative L_poly =
      ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k := by
    dsimp only [L_poly]
    rw [map_sum]
    have himg : Finset.Ico 1 S = (Finset.range (S - 1)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [himg, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  -- (1 + X) * L_poly' = 1 - (-X)^(S-1)
  have h1X_L' : (1 + X) * Polynomial.derivative L_poly = 1 - (-X) ^ (S - 1) := by
    rw [hL_deriv]
    have hrew : ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k =
        ∑ k ∈ Finset.range (S - 1), (-X) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow (C : ℚ →+* ℚ[X]) (-1 : ℚ) k]
    rw [hrew]
    have hgeom := geom_sum_mul (-X : ℚ[X]) (S - 1)
    -- (∑ (-X)^k) * (-X - 1) = (-X)^(S-1) - 1 ⇒ (1 + X) * (∑ (-X)^k) = 1 - (-X)^(S-1)!
    have hneg : (1 + X) * ∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k =
        -((∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k) * ((-X : ℚ[X]) - 1)) := by ring
    rw [hneg, hgeom]; ring
  -- X^(S-1) ∣ L_poly^(S-1) 이므로 coeff k (L_poly^(S-1)) = 0 for k < S - 1!
  have hL_pow_coeff : ∀ (m k : ℕ), k < m → (L_poly ^ m).coeff k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hL_coeff0, mul_zero]
      · have ha_lt : ab.1 < m := by omega
        rw [ih ab.1 ha_lt, zero_mul]
  -- (1 + X) * P_poly' - P_poly 의 k < S - 1 계수가 모두 0!
  have hode_coeff : ∀ k < S - 1, ((1 + X) * Polynomial.derivative P_poly - P_poly).coeff k = 0 := by
    intro k hk
    have hP_deriv : Polynomial.derivative P_poly =
        (Polynomial.derivative E_poly).comp L_poly * Polynomial.derivative L_poly := by
      rw [derivative_comp, mul_comm]
    have hE_split : E_poly = Polynomial.derivative E_poly +
        C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1) := by
      dsimp only [E_poly]
      rw [hE_deriv]
      have hlast : Finset.range S = insert (S - 1) (Finset.range (S - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hlast, Finset.sum_insert (by simp)]; ring
    have hP_sub : (Polynomial.derivative E_poly).comp L_poly =
        P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) := by
      have h1 : P_poly = (Polynomial.derivative E_poly).comp L_poly +
          (C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1)).comp L_poly := by
        dsimp only [P_poly]; nth_rw 1 [hE_split]; rw [add_comp]
      rw [mul_comp, C_comp, pow_comp, X_comp] at h1
      linear_combination -h1
    have hident : (1 + X) * Polynomial.derivative P_poly - P_poly =
        -(P_poly * (-X) ^ (S - 1)) -
        C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1)) := by
      rw [hP_deriv, hP_sub]
      calc (1 + X) * ((P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * Polynomial.derivative L_poly) - P_poly
          = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) *
              ((1 + X) * Polynomial.derivative L_poly) - P_poly := by ring
        _ = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * (1 - (-X) ^ (S - 1)) - P_poly := by
              rw [h1X_L']
        _ = _ := by ring
    rw [hident, coeff_sub, coeff_neg]
    have ht1 : (P_poly * (-X) ^ (S - 1)).coeff k = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, coeff_mul_X_pow']
      simp [show ¬ (S - 1 ≤ k) by omega]
    have ht2 : (C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1))).coeff k = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ab hab => ?_)
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hL_pow_coeff (S - 1) ab.1 (by omega), zero_mul]
    rw [ht1, ht2]; ring
  -- 귀납법: P_poly.coeff 0 = 1, P_poly.coeff 1 = 1, 그리고 2 ≤ k < S 에 대해 P_poly.coeff k = 0!
  have hP0 : P_poly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [P_poly, E_poly]
    rw [eval_comp, hL_eval0, eval_finset_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [zero_pow hm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hrec : ∀ k, 1 ≤ k → k < S →
      (k : ℚ) * P_poly.coeff k = (2 - (k : ℚ)) * P_poly.coeff (k - 1) := by
    intro k hk1 hkS
    have h0 := hode_coeff (k - 1) (by omega)
    rw [coeff_sub, add_mul, one_mul, coeff_add] at h0
    have hdp1 : (Polynomial.derivative P_poly).coeff (k - 1) = (k : ℚ) * P_poly.coeff k := by
      rw [coeff_derivative, show k - 1 + 1 = k by omega]
      have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hcast]; ring
    have hdp2 : (X * Polynomial.derivative P_poly).coeff (k - 1) =
        ((k - 1 : ℕ) : ℚ) * P_poly.coeff (k - 1) := by
      by_cases h1 : k - 1 = 0
      · rw [h1, coeff_X_mul_zero]; simp
      · have hsucc : k - 1 = (k - 2) + 1 := by omega
        nth_rw 1 [hsucc]
        rw [coeff_X_mul, coeff_derivative, show k - 2 + 1 = k - 1 by omega]
        have hcast2 : ((k - 2 : ℕ) : ℚ) + 1 = ((k - 1 : ℕ) : ℚ) := by
          have : k - 2 + 1 = k - 1 := by omega
          exact_mod_cast this
        rw [hcast2]; ring
    rw [hdp1, hdp2] at h0
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk1]; simp
    rw [hcast] at h0
    linarith only [h0]
  have hP1 : P_poly.coeff 1 = 1 := by
    have h := hrec 1 (by omega) hS2
    simp only [Nat.cast_one, one_mul, Nat.sub_self, hP0] at h
    linarith only [h]
  have hP_zero : ∀ k, 2 ≤ k → k < S → P_poly.coeff k = 0 := by
    intro k hk2 hkS
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1
        have h := hrec 2 (by omega) hkS
        norm_num at h
        exact h
      · have h := hrec (k + 1) (by omega) hkS
        rw [Nat.add_sub_cancel, ih (by omega) (by omega), mul_zero] at h
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact (mul_eq_zero.mp h).resolve_left hne
  -- 이제 P_poly - (1 + X) 는 오직 차수 ≥ S 항만 가지므로,
  -- P_poly.eval γ - (1 + γ) = ∑_{k ≥ S} (P_poly.coeff k) * γ^k!
  -- 각 k ≥ S 에 대해, P_poly = ∑_{m < S} (1/m!) * L_poly^m 에서
  -- [X^k] (L_poly^m) 는 ∑_{j_1 + ... + j_m = k, 1 ≤ j_r < S} ∏ (-1)^(j_r-1)/j_r 이므로
  -- ((1/m!) * [X^k](L_poly^m)) * γ^k 는 ValGe p (2*k) ≥ ValGe p (2*S) 를 만족!
  have hP_eval : P_poly.eval γ = truncExp S (truncLog S γ) := by
    dsimp only [P_poly, E_poly, L_poly, truncExp, truncLog]
    rw [eval_comp, eval_finset_sum, eval_finset_sum]
    have hL_ev : ∑ k ∈ Finset.Ico 1 S, (C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k).eval γ =
        ∑ k ∈ Finset.Ico 1 S, (-1 : ℚ) ^ (k - 1) * γ ^ k / (k : ℚ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hL_ev]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [eval_mul, eval_C, eval_pow, eval_X, div_eq_inv_mul]
  rw [← hP_eval]
  -- P_poly - (1 + X) 를 항별로 전개: (P_poly - (1 + X)).eval γ = ∑_{k ∈ range (P_poly.natDegree + 1), k ≥ S} P_poly.coeff k * γ^k
  have heval_diff : P_poly.eval γ - (1 + γ) =
      ∑ k ∈ (Finset.range (P_poly.natDegree + 1)).filter (S ≤ ·), P_poly.coeff k * γ ^ k := by
    rw [eval_eq_sum_range]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (P_poly.natDegree + 1)) (S ≤ ·)
      (fun k => P_poly.coeff k * γ ^ k)).symm
    rw [hsplit]
    have hlt_sum : ∑ k ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k),
        P_poly.coeff k * γ ^ k = 1 + γ := by
      have h0_mem : 0 ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) := by
        simp [Finset.mem_filter, Finset.mem_range]; omega
      have h1_mem : 1 ∈ (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) := by
        have hdeg : 1 ≤ P_poly.natDegree := by
          by_contra hlt
          have hd0 : P_poly.natDegree = 0 := by omega
          have h1z : P_poly.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          linarith only [hP1, h1z]
        simp [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_subset (show ({0, 1} : Finset ℕ) ⊆
          (Finset.range (P_poly.natDegree + 1)).filter (fun k => ¬ S ≤ k) by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)]
      · rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), hP0, hP1]; ring
      · intro k hk hnot
        have hklt : k < S := by have := (Finset.mem_filter.mp hk).2; omega
        have hk2 : 2 ≤ k := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; omega
        rw [hP_zero k hk2 hklt, zero_mul]
    rw [hlt_sum]; ring
  rw [heval_diff]
  -- 핵심: 모든 m, k 에 대해 ValGe p (2 * k + m) ((L_poly ^ m).coeff k * γ ^ k)!
  have hLpow_val : ∀ (m k : ℕ), ValGe p (2 * (k : ℤ) + (m : ℤ)) ((L_poly ^ m).coeff k * γ ^ k) := by
    intro m
    induction m with
    | zero =>
      intro k
      by_cases hk : k = 0
      · subst hk; simp; right; simp [padicValRat.one]
      · simp [coeff_one, hk, valGe_zero]
    | succ m ih =>
      intro k
      rw [pow_succ, coeff_mul, Finset.sum_mul]
      refine valGe_sum fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [show γ ^ k = γ ^ ab.1 * γ ^ ab.2 by rw [← pow_add, hsum]]
      rw [show (L_poly ^ m).coeff ab.1 * L_poly.coeff ab.2 * (γ ^ ab.1 * γ ^ ab.2) =
          ((L_poly ^ m).coeff ab.1 * γ ^ ab.1) * (L_poly.coeff ab.2 * γ ^ ab.2) by ring]
      have h1 := ih ab.1
      have h2 : ValGe p (2 * (ab.2 : ℤ) + 1) (L_poly.coeff ab.2 * γ ^ ab.2) := by
        dsimp only [L_poly]
        rw [finset_sum_coeff]
        by_cases hmem : ab.2 ∈ Finset.Ico 1 S
        · rw [Finset.sum_eq_single ab.2]
          · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
            have hk1 : 1 ≤ ab.2 := (Finset.mem_Ico.mp hmem).1
            have hlt := valGe_log_term hγ hk1
            rwa [show ((-1 : ℚ) ^ (ab.2 - 1) / (ab.2 : ℚ)) * γ ^ ab.2 =
                (-1 : ℚ) ^ (ab.2 - 1) * γ ^ ab.2 / (ab.2 : ℚ) by ring]
          · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
          · intro h; exact absurd hmem h
        · have h0 : ∑ j ∈ Finset.Ico 1 S, (C ((-1 : ℚ) ^ (j - 1) / (j : ℚ)) * X ^ j).coeff ab.2 = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hne : ab.2 ≠ j := fun h => hmem (h ▸ hj)
            simp [coeff_C_mul, coeff_X_pow, hne]
          rw [h0, zero_mul]; exact valGe_zero _ _
      refine valGe_mono ?_ (valGe_mul h1 h2)
      omega
  refine valGe_sum fun k hk => ?_
  have hkS : S ≤ k := (Finset.mem_filter.mp hk).2
  -- P_poly.coeff k * γ^k = ∑_{m < S} ((L_poly^m).coeff k * γ^k) / m!
  have hPcoeff : P_poly.coeff k * γ ^ k =
      ∑ m ∈ Finset.range S, ((L_poly ^ m).coeff k * γ ^ k) / (m.factorial : ℚ) := by
    have hP_sum : P_poly = ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * L_poly ^ m := by
      dsimp only [P_poly, E_poly]
      rw [sum_comp]
      refine Finset.sum_congr rfl fun m _ => by rw [mul_comp, C_comp, pow_comp, X_comp]
    rw [hP_sum, finset_sum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_C_mul]; ring
  rw [hPcoeff]
  refine valGe_sum fun m _ => ?_
  have h1 := valGe_div_nat (p := p) (Nat.factorial_ne_zero m) (hLpow_val m k)
  have hfac := padicVal_factorial_le (p := p) m
  refine valGe_mono ?_ h1
  omega

/-- **정리 26.3 (지수 선형 결합에서 절단 로그 선형 형식 평가로)**:
`p^V ∣ ∏ Q_i^{u_i} - ∏ Q_i^{v_i}`이고 `∀ i, ValGe p 3 (Q_i - 1)`이면
`ValGe p (min V (2 * S)) (∑ i, (u_i - v_i) * truncLog S (Q_i - 1))`! -/
lemma linear_form_truncLog_valGe {p n : ℕ} [Fact p.Prime] (S V : ℕ)
    {Q : Fin n → ℕ} (hQ : ∀ i, ValGe p 3 ((Q i : ℚ) - 1))
    {u v : Fin n → ℕ}
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin n, (Q i : ℤ) ^ (u i) - ∏ i : Fin n, (Q i : ℤ) ^ (v i))) :
    ValGe p (min (V : ℤ) (2 * (S : ℤ)))
      (∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * truncLog S ((Q i : ℚ) - 1)) := by
  let L : Fin n → ℚ := fun i => truncLog S ((Q i : ℚ) - 1)
  have hL3 : ∀ i, ValGe p 3 (L i) := fun i => valGe_truncLog (hQ i) S
  -- 보조: 임의의 지수 벡터 w 에 대해 truncExp S (∑ w_i * L_i) ≡ ∏ Q_i^{w_i} (mod p^{2S})!
  have hexp_prod : ∀ w : Fin n → ℕ,
      ValGe p (2 * (S : ℤ))
        (truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by
    intro w
    -- 단계 1: truncExp S (∑ w_i L_i) ≡ ∏ truncExp S (w_i L_i) (mod p^{2S})
    have hstep1 : ∀ s : Finset (Fin n),
        ValGe p (2 * (S : ℤ))
          (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty]
        by_cases hS : S = 0
        · subst hS; simp only [Nat.cast_zero, mul_zero, truncExp, Finset.range_zero, Finset.sum_empty, zero_sub]; exact valGe_neg (valGe_nat_zero 1)
        · have h0 : truncExp S 0 = 1 := by
            unfold truncExp
            rw [Finset.sum_eq_single 0]
            · simp
            · intro k _ hk; simp [zero_pow hk]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
          simp [h0, valGe_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha3 : ValGe p 3 ((w a : ℚ) * L a) := by
          simpa using valGe_mul (valGe_nat_zero (p := p) (w a)) (hL3 a)
        have hs3 : ValGe p 3 (∑ i ∈ s, (w i : ℚ) * L i) :=
          valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)
        have hadd := valGe_neg (truncExp_add_valGe S ha3 hs3)
        have hrew : truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i) -
            truncExp S ((w a : ℚ) * L a) * ∏ i ∈ s, truncExp S ((w i : ℚ) * L i) =
            -(truncExp S ((w a : ℚ) * L a) * truncExp S (∑ i ∈ s, (w i : ℚ) * L i) -
              truncExp S ((w a : ℚ) * L a + ∑ i ∈ s, (w i : ℚ) * L i)) +
            truncExp S ((w a : ℚ) * L a) *
              (truncExp S (∑ i ∈ s, (w i : ℚ) * L i) - ∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by ring
        rw [hrew]
        refine valGe_add hadd ?_
        simpa using valGe_mul (valGe_truncExp ha3 S) ih
    -- 단계 2: 각 i 에 대해 truncExp S (w_i L_i) ≡ (truncExp S (L_i))^{w_i} ≡ Q_i^{w_i} (mod p^{2S})!
    have hstep2 : ∀ i : Fin n,
        ValGe p (2 * (S : ℤ)) (truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i)) := by
      intro i
      have hp1 := valGe_neg (truncExp_pow_valGe S (hL3 i) (w i))
      have hbase := truncExp_truncLog_valGe S (hQ i)
      have hbase' : ValGe p (2 * (S : ℤ)) (truncExp S (L i) - (Q i : ℚ)) := by
        simpa [L] using hbase
      -- x^m - y^m = (x - y) * ∑_{r < m} x^r * y^{m-1-r}
      have hpow_diff : ValGe p (2 * (S : ℤ)) ((truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i)) := by
        rw [sub_eq_add_neg]
        have hgeom : (truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i) =
            (truncExp S (L i) - (Q i : ℚ)) *
              ∑ r ∈ Finset.range (w i), (truncExp S (L i)) ^ r * (Q i : ℚ) ^ (w i - 1 - r) := by
          have := geom_sum₂_mul (truncExp S (L i)) (Q i : ℚ) (w i)
          linarith only [this]
        rw [← sub_eq_add_neg, hgeom]
        have hsum0 : ValGe p 0 (∑ r ∈ Finset.range (w i), (truncExp S (L i)) ^ r * (Q i : ℚ) ^ (w i - 1 - r)) :=
          valGe_sum fun r _ => by
            have h1 := valGe_pow (valGe_truncExp (hL3 i) S) r
            have h2 := valGe_pow (valGe_nat_zero (p := p) (Q i)) (w i - 1 - r)
            simpa using valGe_mul h1 h2
        simpa using valGe_mul hbase' hsum0
      have hrew : truncExp S ((w i : ℚ) * L i) - (Q i : ℚ) ^ (w i) =
          -((truncExp S (L i)) ^ (w i) - truncExp S ((w i : ℚ) * L i)) +
          ((truncExp S (L i)) ^ (w i) - (Q i : ℚ) ^ (w i)) := by ring
      rw [hrew]; exact valGe_add hp1 hpow_diff
    -- 단계 3: ∏ A_i - ∏ B_i (각 A_i, B_i ∈ Z_(p), A_i ≡ B_i mod p^{2S}) ⇒ ValGe p (2*S)!
    have hprod_diff : ∀ s : Finset (Fin n),
        ValGe p (2 * (S : ℤ))
          (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [valGe_zero]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hrew : truncExp S ((w a : ℚ) * L a) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) -
            (Q a : ℚ) ^ (w a) * (∏ i ∈ s, (Q i : ℚ) ^ (w i)) =
            (truncExp S ((w a : ℚ) * L a) - (Q a : ℚ) ^ (w a)) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) +
            (Q a : ℚ) ^ (w a) * (∏ i ∈ s, truncExp S ((w i : ℚ) * L i) - ∏ i ∈ s, (Q i : ℚ) ^ (w i)) := by ring
        rw [hrew]
        have hA0 : ValGe p 0 (∏ i ∈ s, truncExp S ((w i : ℚ) * L i)) := by
          have := valGe_prod (s := s) (g := fun _ => 0) fun i _ =>
            valGe_truncExp (by simpa using valGe_mul (valGe_nat_zero (p := p) (w i)) (hL3 i)) S
          simpa using this
        have hQ0 : ValGe p 0 ((Q a : ℚ) ^ (w a)) := by
          simpa using valGe_pow (valGe_nat_zero (p := p) (Q a)) (w a)
        exact valGe_add (by simpa using valGe_mul (hstep2 a) hA0) (by simpa using valGe_mul hQ0 ih)
    have hcomb : truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i) =
        (truncExp S (∑ i : Fin n, (w i : ℚ) * L i) - ∏ i : Fin n, truncExp S ((w i : ℚ) * L i)) +
        (∏ i : Fin n, truncExp S ((w i : ℚ) * L i) - ∏ i : Fin n, (Q i : ℚ) ^ (w i)) := by ring
    rw [hcomb]; exact valGe_add (hstep1 Finset.univ) (hprod_diff Finset.univ)
  -- 이제 α_u = ∑ u_i L_i, α_v = ∑ v_i L_i, Λ = α_u - α_v!
  let α_u : ℚ := ∑ i : Fin n, (u i : ℚ) * L i
  let α_v : ℚ := ∑ i : Fin n, (v i : ℚ) * L i
  let Λ : ℚ := α_u - α_v
  have hΛ_eq : ∑ i : Fin n, (((u i : ℤ) - (v i : ℤ) : ℤ) : ℚ) * L i = Λ := by
    dsimp only [Λ, α_u, α_v]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [hΛ_eq]
  have hαu3 : ValGe p 3 α_u := valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (hL3 i)
  have hαv3 : ValGe p 3 α_v := valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (hL3 i)
  have hΛ3 : ValGe p 3 Λ := valGe_sub hαu3 hαv3
  set M : ℤ := min (V : ℤ) (2 * (S : ℤ))
  have hdiff_exp : ValGe p M (truncExp S α_u - truncExp S α_v) := by
    have hQdiff : ValGe p (V : ℤ) (∏ i : Fin n, (Q i : ℚ) ^ (u i) - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) := by
      have h1 := valGe_int_of_dvd (p := p) hdvd
      push_cast at h1; exact h1
    have hrew : truncExp S α_u - truncExp S α_v =
        (truncExp S α_u - ∏ i : Fin n, (Q i : ℚ) ^ (u i)) +
        (∏ i : Fin n, (Q i : ℚ) ^ (u i) - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) -
        (truncExp S α_v - ∏ i : Fin n, (Q i : ℚ) ^ (v i)) := by ring
    rw [hrew]
    exact valGe_sub
      (valGe_add (valGe_mono (min_le_right _ _) (hexp_prod u)) (valGe_mono (min_le_left _ _) hQdiff))
      (valGe_mono (min_le_right _ _) (hexp_prod v))
  -- truncExp S Λ - 1 = (truncExp S α_u - truncExp S α_v) * truncExp S (-α_v) + ... (mod p^{2S})!
  have hexp_Λ : ValGe p M (truncExp S Λ - 1) := by
    by_cases hS0 : S = 0
    · subst hS0
      have hM0 : M ≤ 0 := min_le_right _ _
      exact valGe_mono hM0 (by simp [truncExp]; exact valGe_neg (valGe_nat_zero 1))
    have h0 : truncExp S 0 = 1 := by
      unfold truncExp
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS0)) h
    have h1 := truncExp_add_valGe S hαu3 (valGe_neg hαv3)
    have h2 := truncExp_add_valGe S hαv3 (valGe_neg hαv3)
    rw [add_neg_cancel, h0] at h2
    have hrew : truncExp S Λ - 1 =
        (truncExp S α_u - truncExp S α_v) * truncExp S (-α_v) -
        (truncExp S α_u * truncExp S (-α_v) - truncExp S (α_u + -α_v)) +
        (truncExp S α_v * truncExp S (-α_v) - 1) := by dsimp [Λ]; ring
    rw [hrew]
    exact valGe_add
      (valGe_sub (by simpa using valGe_mul hdiff_exp (valGe_truncExp (valGe_neg hαv3) S))
        (valGe_mono (min_le_right _ _) h1))
      (valGe_mono (min_le_right _ _) h2)
  -- 마지막: truncExp S Λ - 1 = Λ * U_unit (여기서 v_p(U_unit) = 0!) ⇒ ValGe p M Λ!
  by_cases hS0 : S = 0
  · subst hS0; exact valGe_mono (le_trans (min_le_right _ _) (by omega)) hΛ3
  by_cases hS1 : S = 1
  · subst hS1; exact valGe_mono (le_trans (min_le_right _ _) (by omega)) hΛ3
  have hS2 : 2 ≤ S := by omega
  by_cases hΛ0 : Λ = 0
  · exact Or.inl hΛ0
  -- truncExp S Λ - 1 = Λ * (1 + ∑_{k=2}^{S-1} Λ^(k-1) / k!)
  let tail : ℚ := ∑ k ∈ Finset.Ico 2 S, Λ ^ (k - 1) / (k.factorial : ℚ)
  have hfac : truncExp S Λ - 1 = Λ * (1 + tail) := by
    unfold truncExp
    have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    dsimp only [tail]
    rw [mul_add, mul_one, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Ico 2 S, Λ ^ k / (k.factorial : ℚ) =
        ∑ k ∈ Finset.Ico 2 S, Λ * (Λ ^ (k - 1) / (k.factorial : ℚ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [← mul_div_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hsum_eq]; ring
  have htail1 : ValGe p 1 tail := by
    dsimp only [tail]
    refine valGe_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have h1 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) (valGe_pow hΛ3 (k - 1))
    have hfac_k := padicVal_factorial_le (p := p) k
    refine valGe_mono ?_ h1
    omega
  -- 1 + tail ≠ 0 이고 padicValRat p (1 + tail) = 0!
  have hunit_ne : 1 + tail ≠ 0 := by
    intro h0
    have ht_eq : tail = -1 := by linarith only [h0]
    rw [ht_eq] at htail1
    rcases htail1 with h1 | h1
    · norm_num at h1
    · rw [padicValRat.neg, padicValRat.one] at h1; omega
  have hunit_val : padicValRat p (1 + tail) = 0 := by
    by_cases ht0 : tail = 0
    · simp [ht0, padicValRat.one]
    · rcases htail1 with h0 | ht_ge1
      · exact absurd h0 ht0
      · have hne : padicValRat p (1 : ℚ) ≠ padicValRat p tail := by
          rw [padicValRat.one]; omega
        rw [padicValRat.add_eq_min hunit_ne (by norm_num) ht0 hne, padicValRat.one]
        exact min_eq_left (by omega)
  rw [hfac] at hexp_Λ
  rcases hexp_Λ with hprod0 | hle
  · exact absurd hprod0 (mul_ne_zero hΛ0 hunit_ne)
  · right
    rw [padicValRat.mul hΛ0 hunit_ne, hunit_val, add_zero] at hle
    exact hle

/-! ## 3. 순수 $\mathbb{Q}[X]$ Hermite 보간 평가 정리 (`padic_hermite_poly_valGe`) -/

/-- 다항식의 모든 계수가 `ValGe p k`를 만족한다는 술어. -/
def PolyValGe (p : ℕ) (k : ℤ) (P : ℚ[X]) : Prop :=
  ∀ n : ℕ, ValGe p k (P.coeff n)

lemma polyValGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k P) (hQ : PolyValGe p k Q) : PolyValGe p k (P + Q) := fun n => by
  rw [coeff_add]; exact valGe_add (hP n) (hQ n)

lemma polyValGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k P) (hQ : PolyValGe p k Q) : PolyValGe p k (P - Q) := fun n => by
  rw [coeff_sub]; exact valGe_sub (hP n) (hQ n)

lemma polyValGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k₁ P) (hQ : PolyValGe p k₂ Q) : PolyValGe p (k₁ + k₂) (P * Q) := fun n => by
  rw [coeff_mul]
  exact valGe_sum fun ab _ => valGe_mul (hP ab.1) (hQ ab.2)

lemma polyValGe_pow_zero {p : ℕ} [Fact p.Prime] {P : ℚ[X]} (hP : PolyValGe p 0 P) :
    ∀ m : ℕ, PolyValGe p 0 (P ^ m)
  | 0 => fun n => by
    rw [pow_zero, coeff_one]
    split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | m + 1 => by
    rw [pow_succ]
    simpa using polyValGe_mul (polyValGe_pow_zero hP m) hP

lemma polyValGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} {k : ℤ}
    (hf : ∀ i ∈ s, PolyValGe p k (f i)) : PolyValGe p k (∑ i ∈ s, f i) := fun n => by
  rw [finset_sum_coeff]; exact valGe_sum fun i hi => hf i hi n

lemma polyValGe_prod_zero {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]}
    (hf : ∀ i ∈ s, PolyValGe p 0 (f i)) : PolyValGe p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; intro n; rw [coeff_one]; split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using polyValGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **정리 26.4 (순수 유리다항식 $p$-진 Hermite 보간 평가 정리)**:
차수 `< h * Δ`인 다항식 `P : ℚ[X]`가 모든 노드 `i < h`와 모든 `t < Δ`에 대해
`(P.comp (X + C (i : ℚ))).coeff t`의 $p$-진 평가 `≥ M`을 만족하면,
임의의 정수 `x : ℤ`에 대해
`ValGe p (M - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ))`! -/
theorem padic_hermite_poly_valGe {p h Δ : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (hΔ : 1 ≤ Δ) {M : ℤ} {P : ℚ[X]}
    (hdeg : ∀ k ≥ h * Δ, P.coeff k = 0)
    (htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M ((P.comp (X + C (i.val : ℚ))).coeff t)) :
    ∀ x : ℤ, ValGe p (M - (Δ : ℤ) * (h : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ)) := by
  set e_h : ℕ := Nat.log p h
  -- 각 i : Fin h 에 대해 Lagrange 기저 다항식 L_i(X) = ∏_{j ≠ i} (X - j) / (i - j)
  let denomInt : Fin h → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, ((i.val : ℤ) - (j.val : ℤ))
  have hdenom_ne : ∀ i : Fin h, denomInt i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0; exact hne (Fin.ext (by omega))
  -- |denomInt i| = i! * (h - 1 - i)! ∣ (h - 1)! ∣ h! 이므로 v_p(denomInt i) ≤ h!
  have hdenom_val : ∀ i : Fin h, padicValInt p (denomInt i) ≤ h := by
    intro i
    have hdvd : denomInt i ∣ (h.factorial : ℤ) := by
      -- i! * (h - 1 - i)! ∣ (h - 1)! ∣ h!
      have h1 : (denomInt i).natAbs = i.val.factorial * (h - 1 - i.val).factorial := by
        dsimp only [denomInt]
        rw [sun_natAbs_prod]
        -- Finset.univ.erase i 를 j < i 와 i < j 로 분할!
        let lo : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => j.val < i.val)
        let hi : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => ¬ j.val < i.val)
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j.val < i.val)]
        congr 1
        · -- ∏_{j < i} |i - j| = i!
          have hbij : ∏ j ∈ lo, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (i.val + 1), k := by
            refine Finset.prod_nbij (fun j => i.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq
              exact Fin.ext (by omega)
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val - k, by omega⟩, ?_, by dsimp only; omega⟩
              dsimp only [lo]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
              omega
            · intro j hj
              have hlt := (Finset.mem_filter.mp hj).2
              have : ((i.val : ℤ) - (j.val : ℤ)) = ((i.val - j.val : ℕ) : ℤ) := by omega
              rw [this]; exact Int.natAbs_natCast _
          rw [hbij]
          clear hbij lo hi
          induction i.val with
          | zero => simp [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 0 + 1)]
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
        · -- ∏_{j > i} |i - j| = (h - 1 - i)!
          have hbij : ∏ j ∈ hi, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (h - 1 - i.val + 1), k := by
            refine Finset.prod_nbij (fun j => j.val - i.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h)
                omega
              have hjlt := j.isLt
              simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2
              have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq
              exact Fin.ext (by omega)
            · intro k hk
              simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp only; omega⟩
              dsimp only [hi]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
              omega
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h)
                omega
              have : ((i.val : ℤ) - (j.val : ℤ)) = -(((j.val - i.val : ℕ) : ℤ)) := by omega
              rw [this, Int.natAbs_neg]; exact Int.natAbs_natCast _
          rw [hbij]
          clear hbij lo hi
          generalize h - 1 - i.val = m
          induction m with
          | zero => simp [Finset.Ico_eq_empty_of_le (by omega : 1 ≤ 0 + 1)]
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
      have h2 : i.val.factorial * (h - 1 - i.val).factorial ∣ (h - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ h - 1 by have := i.isLt; omega)
        exact ⟨(h - 1).choose i.val, by linarith only [this]⟩
      have h3 : (h - 1).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (Nat.sub_le h 1)
      have hnat : (denomInt i).natAbs ∣ h.factorial := by rw [h1]; exact dvd_trans h2 h3
      exact Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hnat)
    have hnat_dvd : (denomInt i).natAbs ∣ h.factorial := by
      exact Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hdvd)
    rw [padicValInt]
    exact le_trans (mult_le_of_dvd (Nat.factorial_ne_zero h) hnat_dvd)
      (padicVal_factorial_le (p := p) h)
  -- 각 i 에 대해 L_i(X) 와 A_i(y) = L_i(i + y)^Δ 정의!
  let L_poly : Fin h → ℚ[X] := fun i =>
    ∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
  -- L_i(i + y) = ∏_{j ≠ i} (1 + y / (i - j))!
  -- 스케일 변수 u = y / p^{e_h} 로 치환한 다항식 A_scaled(u) = ∏_{j ≠ i} (1 + (p^{e_h} / (i - j)) * u)^Δ!
  let A_scaled : Fin h → ℚ[X] := fun i =>
    (∏ j ∈ Finset.univ.erase i,
      (1 + C (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X)) ^ Δ
  have hA_val0 : ∀ i : Fin h, PolyValGe p 0 (A_scaled i) := by
    intro i
    refine polyValGe_pow_zero (polyValGe_prod_zero fun j hj => ?_) Δ
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hd_ne : ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := fun h0 => hne (Fin.ext (by omega))
    have hd_lt : ((i.val : ℤ) - (j.val : ℤ)).natAbs < h := by
      have hi := i.isLt; have hj' := j.isLt; omega
    have hvd_le : padicValInt p ((i.val : ℤ) - (j.val : ℤ)) ≤ e_h := by
      rw [padicValInt]
      have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := Int.natAbs_pos.mpr hd_ne
      have hpow_le : p ^ padicValNat p ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ h :=
        le_trans (Nat.le_of_dvd hpos (sun_pow_padicValNat_dvd _ _)) hd_lt.le
      exact Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt hpow_le
    have hcoeff0 : ValGe p 0 (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) := by
      have hp_val : ValGe p (e_h : ℤ) ((p : ℚ) ^ e_h) := by
        have hp1 : ValGe p 1 (p : ℚ) := by
          right; rw [padicValRat.self (Fact.out : p.Prime).one_lt]
        simpa using valGe_pow hp1 e_h
      refine valGe_mono ?_ (valGe_div_int (p := p) hd_ne hp_val)
      omega
    intro n
    rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    refine valGe_add ?_ ?_
    · split_ifs
      · exact valGe_nat_zero 1
      · exact valGe_zero _ _
    · split_ifs
      · simpa using hcoeff0
      · simp [valGe_zero]
  have hA_coeff0 : ∀ i : Fin h, (A_scaled i).coeff 0 = 1 := by
    intro i
    rw [coeff_zero_eq_eval_zero]
    dsimp only [A_scaled]
    rw [eval_pow, eval_finset_prod]
    have : ∏ j ∈ Finset.univ.erase i,
        (1 + C ((p : ℚ) ^ e_h / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X).eval 0 = 1 := by
      refine Finset.prod_eq_one fun j _ => by simp
    rw [this, one_pow]
  -- R_i(u) := 1 - A_scaled i (상수항 0, 계수 모두 ValGe p 0), B_scaled i := ∑_{k < Δ} R_i(u)^k!
  let R_scaled : Fin h → ℚ[X] := fun i => 1 - A_scaled i
  let B_scaled : Fin h → ℚ[X] := fun i => ∑ k ∈ Finset.range Δ, (R_scaled i) ^ k
  have hR_coeff0 : ∀ i : Fin h, (R_scaled i).coeff 0 = 0 := fun i => by
    dsimp only [R_scaled]; simp [coeff_sub, coeff_one, hA_coeff0 i]
  have hR_val0 : ∀ i : Fin h, PolyValGe p 0 (R_scaled i) := fun i =>
    polyValGe_sub (fun n => by rw [coeff_one]; split_ifs <;> [exact valGe_nat_zero 1; exact valGe_zero _ _])
      (hA_val0 i)
  have hB_val0 : ∀ i : Fin h, PolyValGe p 0 (B_scaled i) := fun i =>
    polyValGe_sum fun k _ => polyValGe_pow_zero (hR_val0 i) k
  -- X^Δ ∣ A_scaled i * B_scaled i - 1!
  have hAB_mod : ∀ (i : Fin h) (k : ℕ), k < Δ → (A_scaled i * B_scaled i - 1).coeff k = 0 := by
    intro i k hk
    have hgeom : A_scaled i * B_scaled i - 1 = -(R_scaled i) ^ Δ := by
      have h1 : A_scaled i = 1 - R_scaled i := by dsimp [R_scaled]; ring
      rw [h1]
      dsimp only [B_scaled]
      have hg := geom_sum_mul (R_scaled i) Δ
      -- (∑ R^k) * (R - 1) = R^Δ - 1 ⇒ (1 - R) * (∑ R^k) - 1 = -R^Δ!
      have h2 : (1 - R_scaled i) * ∑ j ∈ Finset.range Δ, (R_scaled i) ^ j =
          -((∑ j ∈ Finset.range Δ, (R_scaled i) ^ j) * (R_scaled i - 1)) := by ring
      rw [h2, hg]; ring
    rw [hgeom, coeff_neg]
    suffices hpow0 : ∀ (m r : ℕ), r < m → ((R_scaled i) ^ m).coeff r = 0 by
      rw [hpow0 Δ k hk, neg_zero]
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hR_coeff0 i, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  -- 이제 스케일 복원: B_i(y) = (B_scaled i).comp (C ((p^e_h)⁻¹) * X),
  -- T_i_shift(y) = trunc_Δ ((P.comp (X + C i)) * B_i(y)), T_i(X) = T_i_shift(X - C i)!
  let sInv : ℚ := ((p : ℚ) ^ e_h)⁻¹
  have hsInv_ne : (p : ℚ) ^ e_h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let B_poly : Fin h → ℚ[X] := fun i => (B_scaled i).comp (C sInv * X)
  let T_shift : Fin h → ℚ[X] := fun i =>
    ∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r
  let T_poly : Fin h → ℚ[X] := fun i => (T_shift i).comp (X - C (i.val : ℚ))
  let Q_poly : ℚ[X] := ∑ i : Fin h, (L_poly i) ^ Δ * T_poly i
  -- (A) 항등식: Q_poly = P!
  have hQ_eq_P : Q_poly = P := by
    -- 1) deg(Q_poly - P) < h * Δ (계수 k ≥ h * Δ 가 0)
    have hdeg_Q : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
      intro k hk
      dsimp only [Q_poly]
      rw [finset_sum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg_L : (L_poly i).natDegree ≤ h - 1 := by
        dsimp only [L_poly]
        have hsum_le : ∑ j ∈ Finset.univ.erase i,
            ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree ≤
            ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
          have h1 := natDegree_mul_le (p := X - C (j.val : ℚ))
            (q := C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹))
          rw [natDegree_C, add_zero] at h1
          exact le_trans h1 (natDegree_X_sub_C_le _)
        calc (∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree
            ≤ ∑ j ∈ Finset.univ.erase i, ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree :=
              natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := hsum_le
          _ = h - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hdeg_T : (T_poly i).natDegree ≤ Δ - 1 := by
        dsimp only [T_poly, T_shift]
        calc ((∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).comp
                (X - C (i.val : ℚ))).natDegree
            ≤ (∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).natDegree *
              (X - C (i.val : ℚ)).natDegree := natDegree_comp_le
          _ ≤ (Δ - 1) * 1 := by
              apply Nat.mul_le_mul _ (natDegree_X_sub_C_le _)
              refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
              have hrΔ : r < Δ := Finset.mem_range.mp hr
              exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
          _ = Δ - 1 := mul_one _
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : ((L_poly i) ^ Δ * T_poly i).natDegree ≤ ((L_poly i) ^ Δ).natDegree + (T_poly i).natDegree :=
        natDegree_mul_le
      have h2 : ((L_poly i) ^ Δ).natDegree ≤ Δ * (L_poly i).natDegree := natDegree_pow_le
      have h3 : Δ * (L_poly i).natDegree ≤ Δ * (h - 1) := Nat.mul_le_mul_left Δ hdeg_L
      have h4 : Δ * (h - 1) + (Δ - 1) = h * Δ - 1 := by
        cases h with
        | zero => omega
        | succ h' =>
          cases Δ with
          | zero => omega
          | succ Δ' =>
            have hmul : (Δ' + 1) * h' + (Δ' + 1) = (h' + 1) * (Δ' + 1) := by ring
            simp only [Nat.add_sub_cancel]; omega
      have h1pos : 1 ≤ h * Δ := Nat.mul_pos hh hΔ
      omega
    -- 2) 각 i : Fin h 에 대해 (X - C i)^Δ ∣ (Q_poly - P)!
    have hdvd_i : ∀ i : Fin h, (X - C (i.val : ℚ)) ^ Δ ∣ (Q_poly - P) := by
      intro i
      -- X^Δ ∣ ((Q_poly - P).comp (X + C i)) 를 보이면 comp (X - C i) 로 즉시 끝!
      suffices hshift : X ^ Δ ∣ (Q_poly - P).comp (X + C (i.val : ℚ)) by
        rcases hshift with ⟨R, hR⟩
        refine ⟨R.comp (X - C (i.val : ℚ)), ?_⟩
        have hcomp := congrArg (fun f => f.comp (X - C (i.val : ℚ))) hR
        simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp] at hcomp
        exact hcomp
      rw [X_pow_dvd_iff]
      intro r hr
      rw [sub_comp, coeff_sub]
      dsimp only [Q_poly]
      rw [sum_comp, finset_sum_coeff]
      -- j ≠ i 항은 (X + C i - C j)^Δ 가 아니라 (X + C i - C i)^Δ = X^Δ 가 factor 로 들어 있어 r < Δ 계수 0!
      have hother : ∀ j ∈ Finset.univ, j ≠ i →
          (((L_poly j) ^ Δ * T_poly j).comp (X + C (i.val : ℚ))).coeff r = 0 := by
        intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        have hL_dvd : (X - C (i.val : ℚ)) ∣ L_poly j := by
          dsimp only [L_poly]
          rw [← Finset.mul_prod_erase _ _ hi_mem]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hpow_dvd : (X - C (i.val : ℚ)) ^ Δ ∣ (L_poly j) ^ Δ * T_poly j :=
          dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hL_dvd Δ) _
        rcases hpow_dvd with ⟨R, hR⟩
        rw [hR, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
        exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ Δ) _)) r hr
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h)]
      -- 이제 i 항: ((L_poly i)^Δ).comp(X + C i) = (A_scaled i).comp (C sInv * X) 이고,
      -- (T_poly i).comp(X + C i) = T_shift i!
      have hLA : ((L_poly i) ^ Δ).comp (X + C (i.val : ℚ)) = (A_scaled i).comp (C sInv * X) := by
        dsimp only [L_poly, A_scaled]
        rw [pow_comp, pow_comp, prod_comp, prod_comp]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hd_ne : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr fun h0 => hne (Fin.ext (by omega))
        simp only [mul_comp, sub_comp, add_comp, X_comp, C_comp, one_comp]
        have h1 : (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) =
            1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by
          have hc : (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
            rw [← map_sub, ← map_mul]
            have hinv : ((i.val : ℚ) - (j.val : ℚ)) * (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
              push_cast; exact mul_inv_cancel₀ (by push_cast at hd_ne; exact hd_ne)
            rw [hinv, map_one]
          calc (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
              = (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) +
                C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) * X := by ring
            _ = 1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by rw [hc]; push_cast; rfl
        rw [h1]
        congr 1
        rw [← mul_assoc, ← map_mul]
        congr 2
        dsimp only [sInv]
        field_simp [hsInv_ne, hd_ne]
      have hT_comp : (T_poly i).comp (X + C (i.val : ℚ)) = T_shift i := by
        dsimp only [T_poly]
        rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
      rw [mul_comp, hLA, hT_comp]
      -- A_i(y) * T_shift(y) ≡ A_i(y) * (P(i+y) * B_i(y)) = P(i+y) * (A_i(y) * B_i(y)) ≡ P(i+y) (mod y^Δ)!
      have hAB_y : ∀ k < Δ, (((A_scaled i).comp (C sInv * X)) * B_poly i - 1).coeff k = 0 := by
        intro k hk
        dsimp only [B_poly]
        rw [← mul_comp, ← one_comp (p := C sInv * X), ← sub_comp]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale, hAB_mod i k hk, zero_mul]
      have hT_eq : ∀ k < Δ, (T_shift i).coeff k = ((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff k := by
        intro k hk
        dsimp only [T_shift]
        rw [finset_sum_coeff]
        rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      have hstep1 : (((A_scaled i).comp (C sInv * X)) * T_shift i).coeff r =
          (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i)).coeff r := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hT_eq ab.2 (by omega)]
      rw [hstep1]
      have hstep2 : (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
          P.comp (X + C (i.val : ℚ))).coeff r = 0 := by
        have hrew : ((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
            P.comp (X + C (i.val : ℚ)) =
            (P.comp (X + C (i.val : ℚ))) * (((A_scaled i).comp (C sInv * X)) * B_poly i - 1) := by ring
        rw [hrew, coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hAB_y ab.2 (by omega), mul_zero]
      rw [coeff_sub] at hstep2
      exact hstep2
    -- 3) 서로소인 (X - C i)^Δ 들의 곱이 Q_poly - P 를 나누므로 Q_poly - P = 0!
    have hprod_dvd : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ) ∣ (Q_poly - P) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => hdvd_i i
      intro i _ j _ hij
      have hcop1 : IsCoprime (X - C (i.val : ℚ)) (X - C (j.val : ℚ)) := by
        have hdiff : ((j.val : ℚ) - (i.val : ℚ)) ≠ 0 := by
          intro h0; exact hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
        refine ⟨C (((j.val : ℚ) - (i.val : ℚ))⁻¹), -C (((j.val : ℚ) - (i.val : ℚ))⁻¹), ?_⟩
        calc C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (i.val : ℚ)) +
              -C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (j.val : ℚ))
            = C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * C ((j.val : ℚ) - (i.val : ℚ)) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
      exact hcop1.pow_left.pow_right
    by_contra hne
    have hsub_ne : Q_poly - P ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_prod : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ).natDegree = h * Δ := by
      rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow Δ]
      have : ∀ i : Fin h, ((X - C (i.val : ℚ)) ^ Δ).natDegree = Δ := fun i => by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdeg_le : h * Δ ≤ (Q_poly - P).natDegree := by
      rw [← hdeg_prod]; exact natDegree_le_of_dvd hprod_dvd hsub_ne
    have hlead_zero : (Q_poly - P).coeff (Q_poly - P).natDegree = 0 := by
      rw [coeff_sub, hdeg_Q _ hdeg_le, hdeg _ hdeg_le, sub_self]
    exact leadingCoeff_ne_zero.mpr hsub_ne hlead_zero
  -- (B) 이제 임의의 x : ℤ 에 대해 P.eval x = Q_poly.eval x 의 p-진 평가 하계 계산!
  intro x
  rw [← hQ_eq_P]
  dsimp only [Q_poly]
  rw [eval_finset_sum]
  refine valGe_sum fun i _ => ?_
  rw [eval_mul, eval_pow]
  -- 1) L_poly i .eval x ^ Δ : 분자는 정수, 분모는 denomInt i ⇒ ValGe p (-(Δ * h))!
  have hL_val : ValGe p (-((Δ : ℤ) * (h : ℤ))) (((L_poly i).eval (x : ℚ)) ^ Δ) := by
    have hL_ev : (L_poly i).eval (x : ℚ) =
        ((∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ)) : ℤ) : ℚ) / ((denomInt i : ℤ) : ℚ) := by
      dsimp only [L_poly, denomInt]
      rw [eval_finset_prod, Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv]
    have h1 := valGe_div_int (p := p) (hdenom_ne i)
      (valGe_int_zero (p := p) (∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ))))
    have h2 : ValGe p (-(h : ℤ)) ((L_poly i).eval (x : ℚ)) := by
      rw [hL_ev]
      have hv := hdenom_val i
      refine valGe_mono ?_ h1
      omega
    have h3 := valGe_pow h2 Δ
    exact valGe_mono (show -((Δ : ℤ) * (h : ℤ)) ≤ (Δ : ℤ) * (-(h : ℤ)) by rw [mul_neg]) h3
  -- 2) T_poly i .eval x = T_shift i .eval (x - i) : 각 계수 r < Δ 가 ValGe p (M - Δ * e_h)!
  have hT_val : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) ((T_poly i).eval (x : ℚ)) := by
    dsimp only [T_poly, T_shift]
    rw [eval_comp, eval_finset_sum]
    refine valGe_sum fun r hr => ?_
    have hrΔ : r < Δ := Finset.mem_range.mp hr
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have hx_int : ValGe p 0 ((((x - (i.val : ℤ) : ℤ) : ℚ)) ^ r) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (x - (i.val : ℤ))) r
    have hev_x : (X - C (i.val : ℚ)).eval (x : ℚ) = ((x - (i.val : ℤ) : ℤ) : ℚ) := by
      simp [eval_sub, eval_X, eval_C]
    rw [hev_x]
    -- coeff r of (P(i+y) * B_poly i) = ∑_{t + u = r} (P(i+y).coeff t) * (B_scaled i .coeff u) * sInv^u!
    have hcoeff_r : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) := by
      rw [coeff_mul]
      refine valGe_sum fun tu htu => ?_
      have hsum : tu.1 + tu.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp htu
      have ht_val := htaylor i tu.1 (by omega)
      have hB_tu : ValGe p (-((tu.2 : ℤ) * (e_h : ℤ))) ((B_poly i).coeff tu.2) := by
        dsimp only [B_poly]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale]
        have hBs0 := hB_val0 i tu.2
        dsimp only [sInv]
        rw [inv_pow, ← div_eq_mul_inv, ← pow_mul]
        have hdiv := valGe_div_nat (p := p) (m := p ^ (e_h * tu.2))
          (pow_ne_zero (e_h * tu.2) (Fact.out : p.Prime).ne_zero) hBs0
        have hvp_pow : padicValNat p (p ^ (e_h * tu.2)) = e_h * tu.2 :=
          by rw [padicValNat.prime_pow]
        rw [hvp_pow] at hdiv
        push_cast at hdiv
        refine valGe_mono ?_ hdiv
        push_cast; nlinarith
      refine valGe_mono ?_ (valGe_mul ht_val hB_tu)
      have hle : (tu.2 : ℤ) ≤ (Δ : ℤ) := by omega
      have he0 : (0 : ℤ) ≤ (e_h : ℤ) := Nat.cast_nonneg _
      nlinarith only [hle, he0]
    simpa using valGe_mul hcoeff_r hx_int
  refine valGe_mono ?_ (valGe_mul hL_val hT_val)
  omega

/-! ## 4. $K$-단계 배가 외삽 엔진 (`PadicBakerNLogParams` & `padic_baker_n_log_of_params`) -/

private abbrev PBox {n : ℕ} (L : Fin n → ℕ) := ∀ i : Fin n, Fin (L i + 1)

private abbrev PMultiIdx (d M : ℕ) :=
  { m : Fin d → Fin (M + 1) // (∑ j : Fin d, (m j).val) ≤ M }

private lemma card_pMultiIdx_le (d M : ℕ) : Fintype.card (PMultiIdx d M) ≤ (M + 1) ^ d := by
  have h1 : Fintype.card (PMultiIdx d M) ≤ Fintype.card (Fin d → Fin (M + 1)) :=
    Fintype.card_subtype_le _
  simpa [Fintype.card_fun, Fintype.card_fin] using h1

/-- 정수 값 함수 `PPsiInt Q b P l m`. -/
private def PPsiInt {d : ℕ} (Q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    {L : Fin (d + 1) → ℕ} (P : PBox L → ℤ) (l : ℕ) (m : Fin d → ℕ) : ℤ :=
  ∑ lam : PBox L,
    P lam *
      (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
        b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (m j)) *
      (∏ i : Fin (d + 1), (Q i : ℤ) ^ (lam i).val) ^ l

/-- 유리수 버전 `sum_pow_vanish`: 모든 `|r| ≤ M`에 대해 `∑ w_lam * ∏ v_lam^{r_j} = 0`이면
`s + |m| ≤ M`일 때 `∑ w_lam * (∏ v_lam^{m_j}) * (∑ v_lam)^s = 0`! -/
private lemma sum_pow_vanish_rat {ι : Type*} {d : ℕ} (S : Finset ι)
    (w : ι → ℚ) (v : ι → Fin d → ℚ) (M : ℕ)
    (hvan : ∀ r : Fin d → ℕ, (∑ j : Fin d, r j) ≤ M →
      ∑ x ∈ S, w x * ∏ j : Fin d, (v x j) ^ (r j) = 0) :
    ∀ (s : ℕ) (m : Fin d → ℕ), s + (∑ j : Fin d, m j) ≤ M →
      ∑ x ∈ S, w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ s = 0 := by
  intro s
  induction s with
  | zero =>
    intro m hm
    simpa using hvan m (by omega)
  | succ s ih =>
    intro m hm
    have hsplit : ∑ x ∈ S, w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ (s + 1) =
        ∑ k : Fin d, ∑ x ∈ S,
          w x * (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) *
            (∑ j : Fin d, v x j) ^ s := by
      have hterm : ∀ x ∈ S,
          w x * (∏ j : Fin d, (v x j) ^ (m j)) * (∑ j : Fin d, v x j) ^ (s + 1) =
          ∑ k : Fin d,
            w x * (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) *
              (∑ j : Fin d, v x j) ^ s := by
        intro x _
        rw [pow_succ, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hprod : (∏ j : Fin d, (v x j) ^ (Function.update m k (m k + 1) j)) =
            (∏ j : Fin d, (v x j) ^ (m j)) * v x k := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
          simp only [Function.update_self, pow_succ]
          have hrest : ∏ j ∈ Finset.univ.erase k, (v x j) ^ (Function.update m k (m k + 1) j) =
              ∏ j ∈ Finset.univ.erase k, (v x j) ^ (m j) :=
            Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        rw [hprod]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hsplit]
    refine Finset.sum_eq_zero fun k _ => ih (Function.update m k (m k + 1)) ?_
    have hsum_upd : ∑ j : Fin d, Function.update m k (m k + 1) j = (∑ j : Fin d, m j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase k, Function.update m k (m k + 1) j =
          ∑ j ∈ Finset.univ.erase k, m j :=
        Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest]; omega
    omega

/-- 절단 지수 근사 보조정리: `ValGe p 3 a`, `ValGe p 3 b`, `ValGe p M (a - b)`이면
`ValGe p M (truncExp S a - truncExp S b)`! -/
private lemma truncExp_sub_valGe {p : ℕ} [Fact p.Prime] (S : ℕ) {M : ℤ} {a b : ℚ}
    (ha : ValGe p 3 a) (hb : ValGe p 3 b) (hab : ValGe p M (a - b)) :
    ValGe p M (truncExp S a - truncExp S b) := by
  unfold truncExp
  rw [← Finset.sum_sub_distrib]
  refine valGe_sum fun k _ => ?_
  rw [← sub_div]
  by_cases hk : k = 0
  · subst hk; simp [valGe_zero]
  · have hgeom : a ^ k - b ^ k = (a - b) * ∑ r ∈ Finset.range k, a ^ r * b ^ (k - 1 - r) := by
      have := geom_sum₂_mul a b k
      linarith only [this]
    rw [hgeom]
    have hsum_val : ValGe p (3 * ((k - 1 : ℕ) : ℤ)) (∑ r ∈ Finset.range k, a ^ r * b ^ (k - 1 - r)) := by
      refine valGe_sum fun r hr => ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have h1 := valGe_pow ha r
      have h2 := valGe_pow hb (k - 1 - r)
      refine valGe_mono ?_ (valGe_mul h1 h2)
      omega
    have hnum := valGe_mul hab hsum_val
    have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) hnum
    have hfac := padicVal_factorial_le (p := p) k
    refine valGe_mono ?_ hdiv
    -- M + 3*(k - 1) - v_p(k!) ≥ M since k ≥ 1 ⇒ 3*(k - 1) ≥ k - 1; wait: for k = 1, 3*0 - v_p(1!) = 0!
    -- For k ≥ 2, 3*(k - 1) - k = 2k - 3 ≥ 1 ≥ 0!
    by_cases hk1 : k = 1
    · subst hk1; rw [Nat.factorial_one, mult_eq_zero_of_not_dvd (Fact.out : p.Prime).not_dvd_one]; omega
    · omega

/-- 불투명 파라미터 번들: `PadicBakerNLogParams p Q B`. -/
private structure PadicBakerNLogParams {d : ℕ} (p : ℕ) (Q : Fin (d + 1) → ℕ) (B : ℕ) where
  L₀ : ℝ
  L_vec : Fin (d + 1) → ℕ
  K : ℕ
  Δ : ℕ
  h₀ : ℕ
  M₀ : ℕ
  V : ℕ
  hL₀_ge1 : 1 ≤ L₀
  hK_pos : 1 ≤ K
  hΔ_pos : 1 ≤ Δ
  hh₀_ge16 : 16 ≤ h₀
  hM₀_eq : M₀ = K * Δ
  hL_sum_le : ∀ i : Fin (d + 1), (L_vec i : ℝ) * Real.log (Q i : ℝ) ≤ L₀
  hL_le_2L₀ : ∀ i : Fin (d + 1), (L_vec i : ℝ) ≤ 2 * L₀
  h2K_ge_N : (∏ i : Fin (d + 1), (L_vec i + 1)) ≤ 2 ^ K * h₀
  hsiegel : 2 * (h₀ * (M₀ + 1) ^ d) ≤ ∏ i : Fin (d + 1), (L_vec i + 1)
  hV_ge : 2 * (2 ^ K * h₀ * Δ) ≤ V
  harch_lt :
    let N_r : ℝ := ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ)
    let A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp ((h₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀)
    let H₀_r : ℝ := 4 * N_r * A_r
    ∀ k < K,
      N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
        Real.exp ((2 * (2 ^ k * h₀ : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * L₀) <
      (p : ℝ) ^ ((2 ^ k * h₀ * Δ) / 2)

/-- **정리 26.5 (파라미터 기반 임의 차원 $p$-진 Baker 코어 모순)**:
유효한 `PadicBakerNLogParams p Q B`와 `¬ (p : ℤ) ∣ b (Fin.last d)`, `Q i = q i ^ (padicExp p)` 하에서
`((p : ℤ) ^ P.V)`는 `∏ Q_i^{u_i} - ∏ Q_i^{v_i}`를 나눌 수 없다! -/
private lemma padic_baker_n_log_of_params {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ} [Fact p.Prime]
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hu_le : ∀ i, u i ≤ B) (hv_le : ∀ i, v i ≤ B)
    (hblast_ndvd : ¬ (p : ℤ) ∣ ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)))
    (P : PadicBakerNLogParams p (fun i => q i ^ padicExp p) B) :
    ¬ (((p : ℤ) ^ P.V) ∣
      (∏ i : Fin (d + 1), ((q i ^ padicExp p : ℕ) : ℤ) ^ (u i) -
       ∏ i : Fin (d + 1), ((q i ^ padicExp p : ℕ) : ℤ) ^ (v i))) := by
  intro hdvd
  let Q : Fin (d + 1) → ℕ := fun i => q i ^ padicExp p
  let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hQ_pos : ∀ i, 0 < Q i := fun i => pow_pos (hprime i).pos _
  have hQ_ge2 : ∀ i, 2 ≤ Q i := fun i =>
    le_trans (hprime i).two_le (Nat.le_self_pow (Nat.ne_of_gt (padicExp_pos Fact.out)) (q i))
  have hlogQ_pos : ∀ i, 0 < Real.log (Q i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) (hQ_ge2 i))
  have hQ_val3 : ∀ i, ValGe p 3 ((Q i : ℚ) - 1) := fun i => by
    have hdvd3 := pow_padicExp_sub_one_dvd (Fact.out : p.Prime) (hndvd i)
    have h1 := valGe_int_of_dvd (p := p) hdvd3
    push_cast at h1; simpa [Q] using h1
  have hb_le : ∀ i, |b i| ≤ (B : ℤ) := fun i => by
    dsimp only [b]
    have hu := hu_le i; have hv := hv_le i
    rw [abs_le]; constructor <;> omega
  have hblast_ne : (b (Fin.last d) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr fun h0 => by dsimp only [b] at h0; rw [h0] at hblast_ndvd; exact hblast_ndvd (dvd_zero _)
  have hblast_inv0 : ValGe p 0 ((b (Fin.last d) : ℚ)⁻¹) :=
    valGe_inv_of_not_dvd_int hblast_ndvd
  -- 공용 상수들
  set N_nat : ℕ := ∏ i : Fin (d + 1), (P.L_vec i + 1)
  set N_r : ℝ := (N_nat : ℝ)
  set A_r : ℝ := (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ * Real.exp ((P.h₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)
  set H₀_r : ℝ := 4 * N_r * A_r
  have hL₀_pos : 0 < P.L₀ := by linarith only [P.hL₀_ge1]
  have h4BL_ge1 : (1 : ℝ) ≤ 4 * (B : ℝ) * P.L₀ + 2 := by
    have : 0 ≤ (B : ℝ) * P.L₀ := by positivity
    linarith only [this]
  have hlogsum_bound : ∀ lam : PBox P.L_vec,
      0 ≤ ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ) ∧
      ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.L₀ := by
    intro lam
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hlogQ_pos i).le
    · calc ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ)
          ≤ ∑ _i : Fin (d + 1), P.L₀ := Finset.sum_le_sum fun i _ => by
            have hle : ((lam i).val : ℝ) ≤ (P.L_vec i : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (lam i).isLt
            exact le_trans (mul_le_mul_of_nonneg_right hle (hlogQ_pos i).le) (P.hL_sum_le i)
        _ = ((d + 1 : ℕ) : ℝ) * P.L₀ := by simp
  have hlin_bound : ∀ (lam : PBox P.L_vec) (j : Fin d),
      |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
        (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)| ≤ 4 * (B : ℝ) * P.L₀ + 2 := by
    intro lam j
    have hb1 : |(b (Fin.last d) : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_le (Fin.last d)
    have hb2 : |(b j.castSucc : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hb_le j.castSucc
    have hl1 : ((lam j.castSucc).val : ℝ) ≤ 2 * P.L₀ :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (lam j.castSucc).isLt) (P.hL_le_2L₀ j.castSucc)
    have hl2 : ((lam (Fin.last d)).val : ℝ) ≤ 2 * P.L₀ :=
      le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (lam (Fin.last d)).isLt) (P.hL_le_2L₀ (Fin.last d))
    calc |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
            (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)|
        ≤ |(b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ)| +
          |(b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)| := abs_sub _ _
      _ = |(b (Fin.last d) : ℝ)| * ((lam j.castSucc).val : ℝ) +
          |(b j.castSucc : ℝ)| * ((lam (Fin.last d)).val : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (lam j.castSucc).val), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (lam (Fin.last d)).val)]
      _ ≤ (B : ℝ) * (2 * P.L₀) + (B : ℝ) * (2 * P.L₀) :=
            add_le_add (mul_le_mul hb1 hl1 (Nat.cast_nonneg (α := ℝ) (lam j.castSucc).val) (Nat.cast_nonneg (α := ℝ) B))
                       (mul_le_mul hb2 hl2 (Nat.cast_nonneg (α := ℝ) (lam (Fin.last d)).val) (Nat.cast_nonneg (α := ℝ) B))
      _ ≤ 4 * (B : ℝ) * P.L₀ + 2 := by linarith
  -- 1) Siegel's Lemma 로 비자명 P₀ : PBox P.L_vec → ℤ 구성!
  set E_nat : ℕ := Fintype.card (Fin P.h₀ × PMultiIdx d P.M₀)
  have hE_le : E_nat ≤ P.h₀ * (P.M₀ + 1) ^ d := by
    dsimp only [E_nat]
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left P.h₀ (card_pMultiIdx_le d P.M₀)
  have hE_pos : 0 < E_nat := by
    dsimp only [E_nat]; rw [Fintype.card_prod, Fintype.card_fin]
    have hm0 : Nonempty (PMultiIdx d P.M₀) := ⟨⟨fun _ => ⟨0, Nat.succ_pos _⟩, by simp⟩⟩
    exact Nat.mul_pos (by have := P.hh₀_ge16; omega) Fintype.card_pos
  have hN_card : Fintype.card (PBox P.L_vec) = N_nat := by
    simp only [PBox, Fintype.card_pi, Fintype.card_fin, N_nat]
  have hEN : 2 * E_nat ≤ N_nat := le_trans (Nat.mul_le_mul_left 2 hE_le) P.hsiegel
  let eRow : Fin E_nat ≃ (Fin P.h₀ × PMultiIdx d P.M₀) := (Fintype.equivFin _).symm
  let eCol : Fin N_nat ≃ PBox P.L_vec := (Fintype.equivFinOfCardEq hN_card).symm
  let entry : (Fin P.h₀ × PMultiIdx d P.M₀) → PBox P.L_vec → ℤ := fun row lam =>
    (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
      b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (row.2.val j).val) *
    (∏ i : Fin (d + 1), (Q i : ℤ) ^ (lam i).val) ^ row.1.val
  set M_nat : ℕ := Nat.ceil A_r
  have hA_ge1 : (1 : ℝ) ≤ A_r := by
    dsimp only [A_r]
    have h1 : (1 : ℝ) ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := one_le_pow₀ h4BL_ge1
    have h2 : (1 : ℝ) ≤ Real.exp ((P.h₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) :=
      Real.one_le_exp (by positivity)
    nlinarith only [h1, h2]
  have hM_nat_pos : 0 < M_nat := by
    have : (1 : ℝ) ≤ (M_nat : ℝ) := le_trans hA_ge1 (Nat.le_ceil A_r)
    exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) this
  have hM_nat_le : (M_nat : ℝ) ≤ 2 * A_r := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ A_r by linarith only [hA_ge1])
    linarith only [hlt, hA_ge1]
  have hentry_bound : ∀ row lam, |entry row lam| ≤ (M_nat : ℤ) := by
    intro row lam
    have hreal : |(entry row lam : ℝ)| ≤ A_r := by
      dsimp only [entry, A_r]
      push_cast
      rw [abs_mul, Finset.abs_prod, abs_pow, Finset.abs_prod]
      have h1 : ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
          (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (row.2.val j).val| ≤
          (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
        calc ∏ j : Fin d, _
            ≤ ∏ j : Fin d, (4 * (B : ℝ) * P.L₀ + 2) ^ (row.2.val j).val := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bound lam j) _
          _ = (4 * (B : ℝ) * P.L₀ + 2) ^ (∑ j : Fin d, (row.2.val j).val) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := pow_le_pow_right₀ h4BL_ge1 row.2.property
      have h2 : (∏ i : Fin (d + 1), |(Q i : ℝ) ^ (lam i).val|) ^ row.1.val ≤
          Real.exp ((P.h₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
        have hprod_exp : ∏ i : Fin (d + 1), |(Q i : ℝ) ^ (lam i).val| =
            Real.exp (∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ)) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [abs_of_nonneg (by positivity), Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hQ_pos i)]
        rw [hprod_exp, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hl_le : (row.1.val : ℝ) ≤ (P.h₀ : ℝ) := by exact_mod_cast row.1.isLt.le
        have hs_b := hlogsum_bound lam
        calc (row.1.val : ℝ) * ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ)
            ≤ (P.h₀ : ℝ) * (((d + 1 : ℕ) : ℝ) * P.L₀) :=
              mul_le_mul hl_le hs_b.2 hs_b.1 (by positivity)
          _ = (P.h₀ : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀ := by ring
      push_cast at h2
      exact mul_le_mul h1 h2
        (pow_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) _) (by positivity)
    have hceil : |(entry row lam : ℝ)| ≤ (M_nat : ℝ) := le_trans hreal (Nat.le_ceil A_r)
    exact_mod_cast hceil
  rcases siegel_lemma_int (fun r c => entry (eRow r) (eCol c)) hE_pos hEN hM_nat_pos
    (fun r c => hentry_bound (eRow r) (eCol c)) with ⟨p_raw, hp_ne, hp_abs, hp_zero⟩
  let P₀ : PBox P.L_vec → ℤ := fun lam => p_raw (eCol.symm lam)
  have hP₀_ne : ∃ lam : PBox P.L_vec, P₀ lam ≠ 0 := by
    rcases hp_ne with ⟨c, hc⟩
    exact ⟨eCol c, by dsimp [P₀]; simpa using hc⟩
  have hP₀_abs : ∀ lam : PBox P.L_vec, |(P₀ lam : ℝ)| ≤ H₀_r := by
    intro lam
    have h1 : |(P₀ lam : ℝ)| ≤ 2 * N_r * (M_nat : ℝ) := by
      have hz := hp_abs (eCol.symm lam)
      have hr : |(p_raw (eCol.symm lam) : ℝ)| ≤ (2 * N_nat * M_nat : ℝ) := by exact_mod_cast hz
      dsimp only [P₀, N_r]; push_cast at hr ⊢; exact hr
    calc |(P₀ lam : ℝ)| ≤ 2 * N_r * (M_nat : ℝ) := h1
      _ ≤ 2 * N_r * (2 * A_r) := mul_le_mul_of_nonneg_left hM_nat_le (by positivity)
      _ = H₀_r := by dsimp [H₀_r]; ring
  have hP₀_vanish : ∀ (x : ℕ), x < P.h₀ → ∀ m : Fin d → ℕ, (∑ j : Fin d, m j) ≤ P.M₀ →
      PPsiInt Q b P₀ x m = 0 := by
    intro x hx m hm
    let mIdx : PMultiIdx d P.M₀ := ⟨fun j => ⟨m j, by
      have hle : m j ≤ ∑ r : Fin d, m r :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩, hm⟩
    have h0 := hp_zero (eRow.symm (⟨x, hx⟩, mIdx))
    simp only [Equiv.apply_symm_apply] at h0
    unfold PPsiInt
    rw [← Equiv.sum_comp eCol, ← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [P₀, entry, mIdx]
    rw [Equiv.symm_apply_apply]; ring
  -- 2) K-단계 배가 외삽 귀납법!
  have hind : ∀ k ≤ P.K,
      ∀ x < 2 ^ k * P.h₀, ∀ m : Fin d → ℕ, (∑ j : Fin d, m j) ≤ P.M₀ - k * P.Δ →
        PPsiInt Q b P₀ x m = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ x hx m hm
      simp only [pow_zero, one_mul, zero_mul, Nat.sub_zero] at hx hm
      exact hP₀_vanish x hx m hm
    | succ k ih =>
      intro hk x hx m hm
      have hklt : k < P.K := by omega
      have hvan_k := ih (by omega)
      set h_k : ℕ := 2 ^ k * P.h₀
      set S_k : ℕ := h_k * P.Δ
      have hh_k_ge16 : 16 ≤ h_k :=
        le_trans P.hh₀_ge16 (Nat.le_mul_of_pos_left P.h₀ (pow_pos (by norm_num) k))
      have hh_k_pos : 1 ≤ h_k := by omega
      have h2Sk_le_V : 2 * S_k ≤ P.V := by
        have hpow : 2 ^ k ≤ 2 ^ P.K := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h1 : h_k ≤ 2 ^ P.K * P.h₀ := Nat.mul_le_mul_right P.h₀ hpow
        have h2 : S_k ≤ 2 ^ P.K * P.h₀ * P.Δ := Nat.mul_le_mul_right P.Δ h1
        exact le_trans (Nat.mul_le_mul_left 2 h2) P.hV_ge
      have hmin_eq : min (P.V : ℤ) (2 * (S_k : ℤ)) = 2 * (S_k : ℤ) :=
        min_eq_right (by exact_mod_cast h2Sk_le_V)
      -- 절단 로그와 선형 형식 Λ
      let L_log : Fin (d + 1) → ℚ := fun i => truncLog S_k ((Q i : ℚ) - 1)
      have hL3 : ∀ i, ValGe p 3 (L_log i) := fun i => valGe_truncLog (hQ_val3 i) S_k
      have hΛ_val : ValGe p (2 * (S_k : ℤ)) (∑ i : Fin (d + 1), (b i : ℚ) * L_log i) := by
        have h := linear_form_truncLog_valGe S_k P.V hQ_val3 hdvd
        rw [hmin_eq] at h
        exact h
      let c_lam : PBox P.L_vec → ℚ := fun lam =>
        (P₀ lam : ℚ) *
          ∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
            (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (m j)
      have hc_val0 : ∀ lam : PBox P.L_vec, ValGe p 0 (c_lam lam) := fun lam => by
        have hz : c_lam lam = ((P₀ lam * ∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
            b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (m j) : ℤ) : ℚ) := by
          dsimp only [c_lam]; push_cast; rfl
        rw [hz]; exact valGe_int_zero _
      let α_lam : PBox P.L_vec → ℚ := fun lam =>
        (b (Fin.last d) : ℚ)⁻¹ *
          ∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
            (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc
      let β_lam : PBox P.L_vec → ℚ := fun lam =>
        ∑ i : Fin (d + 1), ((lam i).val : ℚ) * L_log i
      have hα3 : ∀ lam, ValGe p 3 (α_lam lam) := fun lam => by
        dsimp only [α_lam]
        have hsum3 : ValGe p 3 (∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
            (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) :=
          valGe_sum fun j _ => by
            have hz : ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) =
                ((b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
                  b j.castSucc * ((lam (Fin.last d)).val : ℤ) : ℤ) : ℚ) := by push_cast; rfl
            rw [hz]; simpa using valGe_mul (valGe_int_zero (p := p) (b (Fin.last d) * ((lam j.castSucc).val : ℤ) - b j.castSucc * ((lam (Fin.last d)).val : ℤ))) (hL3 j.castSucc)
        simpa using valGe_mul hblast_inv0 hsum3
      have hβ3 : ∀ lam, ValGe p 3 (β_lam lam) := fun lam =>
        valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (lam i).val) (hL3 i)
      have hα_sub_β : ∀ lam, ValGe p (2 * (S_k : ℤ)) (α_lam lam - β_lam lam) := fun lam => by
        have hident : α_lam lam - β_lam lam =
            -((lam (Fin.last d)).val : ℚ) * (b (Fin.last d) : ℚ)⁻¹ *
              (∑ i : Fin (d + 1), (b i : ℚ) * L_log i) := by
          dsimp only [α_lam, β_lam]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have h1 : ∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
              (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc =
              (b (Fin.last d) : ℚ) * (∑ j : Fin d, ((lam j.castSucc).val : ℚ) * L_log j.castSucc) -
              ((lam (Fin.last d)).val : ℚ) * (∑ j : Fin d, (b j.castSucc : ℚ) * L_log j.castSucc) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1]
          field_simp [hblast_ne]; ring
        rw [hident]
        have hcoef0 : ValGe p 0 (-((lam (Fin.last d)).val : ℚ) * (b (Fin.last d) : ℚ)⁻¹) := by
          simpa using valGe_mul (valGe_neg (valGe_nat_zero (p := p) (lam (Fin.last d)).val)) hblast_inv0
        simpa using valGe_mul hcoef0 hΛ_val
      -- 임의의 자연수 z 에 대해 truncExp S_k (α_lam * z) ≡ ∏ Q_i^{lam_i * z} (mod p^{2 S_k})!
      have hexp_α_Q : ∀ (lam : PBox P.L_vec) (z : ℕ),
          ValGe p (2 * (S_k : ℤ))
            (truncExp S_k (α_lam lam * (z : ℚ)) - (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ z) := by
        intro lam z
        have hαz3 : ValGe p 3 (α_lam lam * (z : ℚ)) := by
          simpa using valGe_mul (hα3 lam) (valGe_nat_zero (p := p) z)
        have hβz3 : ValGe p 3 (β_lam lam * (z : ℚ)) := by
          simpa using valGe_mul (hβ3 lam) (valGe_nat_zero (p := p) z)
        have hdiff_z : ValGe p (2 * (S_k : ℤ)) (α_lam lam * (z : ℚ) - β_lam lam * (z : ℚ)) := by
          rw [← sub_mul]
          simpa using valGe_mul (hα_sub_β lam) (valGe_nat_zero (p := p) z)
        have h1 := truncExp_sub_valGe S_k hαz3 hβz3 hdiff_z
        -- β_lam * z = ∑ (lam_i * z) * L_log i ⇒ truncExp S_k (β_lam * z) ≡ ∏ Q_i^{lam_i * z} (mod p^{2 S_k})!
        have h2 : ValGe p (2 * (S_k : ℤ))
            (truncExp S_k (β_lam lam * (z : ℚ)) - (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ z) := by
          have hβ_sum : β_lam lam * (z : ℚ) =
              ∑ i : Fin (d + 1), (((lam i).val * z : ℕ) : ℚ) * L_log i := by
            dsimp only [β_lam]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by push_cast; ring
          have hQ_pow : (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ z =
              ∏ i : Fin (d + 1), (Q i : ℚ) ^ ((lam i).val * z) := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
          rw [hβ_sum, hQ_pow]
          -- 앞의 linear_form_truncLog_valGe 안의 hexp_prod 와 동일한 3단계!
          have hs1 : ∀ s : Finset (Fin (d + 1)),
              ValGe p (2 * (S_k : ℤ))
                (truncExp S_k (∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i) -
                  ∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty, Finset.prod_empty]
              have hSk_pos : 0 < S_k := Nat.mul_pos hh_k_pos P.hΔ_pos
              have h0 : truncExp S_k 0 = 1 := by
                unfold truncExp
                rw [Finset.sum_eq_single 0]
                · simp
                · intro r _ hr; simp [zero_pow hr]
                · intro h; exact absurd (Finset.mem_range.mpr hSk_pos) h
              simp [h0, valGe_zero]
            | insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finset.prod_insert ha]
              have ha3 : ValGe p 3 ((((lam a).val * z : ℕ) : ℚ) * L_log a) := by
                simpa using valGe_mul (valGe_nat_zero (p := p) ((lam a).val * z)) (hL3 a)
              have hs3 : ValGe p 3 (∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i) :=
                valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) ((lam i).val * z)) (hL3 i)
              have hrew : truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a + ∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i) -
                  truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a) * ∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) =
                  -(truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a) * truncExp S_k (∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i) -
                    truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a + ∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i)) +
                  truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a) *
                    (truncExp S_k (∑ i ∈ s, (((lam i).val * z : ℕ) : ℚ) * L_log i) -
                      ∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) := by ring
              rw [hrew]
              exact valGe_add (valGe_neg (truncExp_add_valGe S_k ha3 hs3))
                (by simpa using valGe_mul (valGe_truncExp ha3 S_k) ihs)
          have hs2 : ∀ i : Fin (d + 1),
              ValGe p (2 * (S_k : ℤ))
                (truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) - (Q i : ℚ) ^ ((lam i).val * z)) := by
            intro i
            have hp1 := valGe_neg (truncExp_pow_valGe S_k (hL3 i) ((lam i).val * z))
            have hbase : ValGe p (2 * (S_k : ℤ)) (truncExp S_k (L_log i) - (Q i : ℚ)) := by
              simpa [L_log] using truncExp_truncLog_valGe S_k (hQ_val3 i)
            have hpow_diff : ValGe p (2 * (S_k : ℤ))
                ((truncExp S_k (L_log i)) ^ ((lam i).val * z) - (Q i : ℚ) ^ ((lam i).val * z)) := by
              have hgeom : (truncExp S_k (L_log i)) ^ ((lam i).val * z) - (Q i : ℚ) ^ ((lam i).val * z) =
                  (truncExp S_k (L_log i) - (Q i : ℚ)) *
                    ∑ r ∈ Finset.range ((lam i).val * z),
                      (truncExp S_k (L_log i)) ^ r * (Q i : ℚ) ^ ((lam i).val * z - 1 - r) := by
                have := geom_sum₂_mul (truncExp S_k (L_log i)) (Q i : ℚ) ((lam i).val * z)
                linarith only [this]
              rw [hgeom]
              have hsum0 : ValGe p 0 (∑ r ∈ Finset.range ((lam i).val * z),
                  (truncExp S_k (L_log i)) ^ r * (Q i : ℚ) ^ ((lam i).val * z - 1 - r)) :=
                valGe_sum fun r _ => by
                  simpa using valGe_mul (valGe_pow (valGe_truncExp (hL3 i) S_k) r)
                    (valGe_pow (valGe_nat_zero (p := p) (Q i)) ((lam i).val * z - 1 - r))
              simpa using valGe_mul hbase hsum0
            have hrew : truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) - (Q i : ℚ) ^ ((lam i).val * z) =
                -((truncExp S_k (L_log i)) ^ ((lam i).val * z) - truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) +
                ((truncExp S_k (L_log i)) ^ ((lam i).val * z) - (Q i : ℚ) ^ ((lam i).val * z)) := by ring
            rw [hrew]; exact valGe_add hp1 hpow_diff
          have hs3 : ∀ s : Finset (Fin (d + 1)),
              ValGe p (2 * (S_k : ℤ))
                (∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) -
                  ∏ i ∈ s, (Q i : ℚ) ^ ((lam i).val * z)) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simp [valGe_zero]
            | insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have hrew : truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a) *
                    (∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) -
                  (Q a : ℚ) ^ ((lam a).val * z) * (∏ i ∈ s, (Q i : ℚ) ^ ((lam i).val * z)) =
                  (truncExp S_k ((((lam a).val * z : ℕ) : ℚ) * L_log a) - (Q a : ℚ) ^ ((lam a).val * z)) *
                    (∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) +
                  (Q a : ℚ) ^ ((lam a).val * z) *
                    (∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) -
                      ∏ i ∈ s, (Q i : ℚ) ^ ((lam i).val * z)) := by ring
              rw [hrew]
              have hA0 : ValGe p 0 (∏ i ∈ s, truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) := by
                simpa using valGe_prod (s := s) (g := fun _ => 0) fun i _ =>
                  valGe_truncExp (by simpa using valGe_mul (valGe_nat_zero (p := p) ((lam i).val * z)) (hL3 i)) S_k
              have hQ0 : ValGe p 0 ((Q a : ℚ) ^ ((lam a).val * z)) := by
                simpa using valGe_pow (valGe_nat_zero (p := p) (Q a)) ((lam a).val * z)
              exact valGe_add (by simpa using valGe_mul (hs2 a) hA0) (by simpa using valGe_mul hQ0 ihs)
          have hcomb : truncExp S_k (∑ i : Fin (d + 1), (((lam i).val * z : ℕ) : ℚ) * L_log i) -
              ∏ i : Fin (d + 1), (Q i : ℚ) ^ ((lam i).val * z) =
              (truncExp S_k (∑ i : Fin (d + 1), (((lam i).val * z : ℕ) : ℚ) * L_log i) -
                ∏ i : Fin (d + 1), truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i)) +
              (∏ i : Fin (d + 1), truncExp S_k ((((lam i).val * z : ℕ) : ℚ) * L_log i) -
                ∏ i : Fin (d + 1), (Q i : ℚ) ^ ((lam i).val * z)) := by ring
          rw [hcomb]; exact valGe_add (hs1 Finset.univ) (hs3 Finset.univ)
        have hcomb : truncExp S_k (α_lam lam * (z : ℚ)) - (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ z =
            (truncExp S_k (α_lam lam * (z : ℚ)) - truncExp S_k (β_lam lam * (z : ℚ))) +
            (truncExp S_k (β_lam lam * (z : ℚ)) - (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ z) := by ring
        rw [hcomb]; exact valGe_add h1 h2
      -- 다항식 F_poly(X) = ∑ lam, c_lam * ∑_{r < S_k} (α_lam^r / r!) * X^r ∈ ℚ[X] (차수 < S_k)!
      let F_poly : ℚ[X] :=
        ∑ lam : PBox P.L_vec, ∑ r ∈ Finset.range S_k,
          C (c_lam lam * ((α_lam lam) ^ r / (r.factorial : ℚ))) * X ^ r
      have hF_deg : ∀ r ≥ S_k, F_poly.coeff r = 0 := by
        intro r hr
        dsimp only [F_poly]
        rw [finset_sum_coeff]
        refine Finset.sum_eq_zero fun lam _ => ?_
        rw [finset_sum_coeff]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < S_k := Finset.mem_range.mp hj
        have hne : r ≠ j := by omega
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
      -- 노드 i < h_k, 차수 t < Δ 에서의 테일러 계수 평가: ValGe p (2 * S_k)!
      have hF_taylor : ∀ (i : Fin h_k) (t : ℕ), t < P.Δ →
          ValGe p (2 * (S_k : ℤ)) ((F_poly.comp (X + C (i.val : ℚ))).coeff t) := by
        intro i t ht
        -- 1) 테일러 계수 전개: (F_poly.comp (X + C i)).coeff t = ∑ lam, c_lam * (α_lam^t / t!) * truncExp (S_k - t) (α_lam * i)
        have htaylor_eq : (F_poly.comp (X + C (i.val : ℚ))).coeff t =
            ∑ lam : PBox P.L_vec,
              c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) *
                truncExp (S_k - t) (α_lam lam * (i.val : ℚ)) := by
          dsimp only [F_poly]
          rw [sum_comp, finset_sum_coeff]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [sum_comp, finset_sum_coeff]
          have hterm : ∀ r ∈ Finset.range S_k,
              ((C (c_lam lam * ((α_lam lam) ^ r / (r.factorial : ℚ))) * X ^ r).comp
                (X + C (i.val : ℚ))).coeff t =
              if t ≤ r then
                c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) *
                  ((α_lam lam * (i.val : ℚ)) ^ (r - t) / ((r - t).factorial : ℚ))
              else 0 := by
            intro r _
            rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
            -- ((X + C a)^r).coeff t = if t ≤ r then C(r, t) * a^(r - t) else 0
            have hpow_c : ((X + C (i.val : ℚ)) ^ r).coeff t =
                if t ≤ r then (r.choose t : ℚ) * (i.val : ℚ) ^ (r - t) else 0 := by
              rw [add_pow, finset_sum_coeff]
              have hterm_c : ∀ j : ℕ,
                  X ^ j * C (i.val : ℚ) ^ (r - j) * (r.choose j : ℚ[X]) =
                  C ((r.choose j : ℚ) * (i.val : ℚ) ^ (r - j)) * X ^ j := fun j => by
                have hcn : C ((r.choose j : ℕ) : ℚ) = ((r.choose j : ℕ) : ℚ[X]) :=
                  map_natCast (C : ℚ →+* ℚ[X]) (r.choose j)
                rw [Polynomial.C_mul, Polynomial.C_pow, hcn]; ring
              by_cases htr : t ≤ r
              · rw [if_pos htr, Finset.sum_eq_single t]
                · rw [hterm_c t, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
                · intro j _ hne
                  rw [hterm_c j, coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero]
                · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
              · rw [if_neg htr]
                refine Finset.sum_eq_zero fun j hj => ?_
                have hjr : j < r + 1 := Finset.mem_range.mp hj
                have hne : t ≠ j := by omega
                rw [hterm_c j, coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
            rw [hpow_c]
            split_ifs with htr
            · have hch : (r.choose t : ℚ) * (t.factorial : ℚ) * ((r - t).factorial : ℚ) = (r.factorial : ℚ) := by
                exact_mod_cast Nat.choose_mul_factorial_mul_factorial htr
              have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
              have ht_ne : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
              have hrt_ne : ((r - t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - t))
              generalize α_lam lam = A_val
              have hpow_split : A_val ^ r = A_val ^ t * A_val ^ (r - t) := by
                rw [← pow_add, Nat.add_sub_cancel' htr]
              rw [hpow_split, mul_pow]
              field_simp [hr_ne, ht_ne, hrt_ne]
              rw [← hch]; ring
            · ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
          unfold truncExp
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun r => r - t) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
            dsimp only at heq; omega
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_range] at hu
            refine ⟨u + t, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            have hle : t ≤ S_k := le_trans ht.le (Nat.le_mul_of_pos_left P.Δ hh_k_pos)
            omega
          · intro _ _; rfl
        rw [htaylor_eq]
        -- 2) 정확한 지수 합 ∑ lam, c_lam * (α_lam^t / t!) * (∏ Q_r^{lam_r})^i = 0 (sum_pow_vanish_rat!)
        have hexact_zero : ∑ lam : PBox P.L_vec,
            c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) *
              (∏ r : Fin (d + 1), (Q r : ℚ) ^ (lam r).val) ^ i.val = 0 := by
          let w : PBox P.L_vec → ℚ := fun lam =>
            (P₀ lam : ℚ) * (∏ r : Fin (d + 1), (Q r : ℚ) ^ (lam r).val) ^ i.val
          let v_vec : PBox P.L_vec → Fin d → ℚ := fun lam j =>
            ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
              (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc
          have hvan_w : ∀ r : Fin d → ℕ, (∑ j : Fin d, r j) ≤ P.M₀ - k * P.Δ →
              ∑ lam : PBox P.L_vec, w lam * ∏ j : Fin d, (v_vec lam j) ^ (r j) = 0 := by
            intro r hr
            have hfac : ∑ lam : PBox P.L_vec, w lam * ∏ j : Fin d, (v_vec lam j) ^ (r j) =
                (∏ j : Fin d, (L_log j.castSucc) ^ (r j)) * (PPsiInt Q b P₀ i.val r : ℚ) := by
              unfold PPsiInt
              rw [Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun lam _ => ?_
              dsimp only [w, v_vec]
              have hpv : ∏ j : Fin d, (((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                  (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) ^ (r j) =
                  (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j)) *
                  (∏ j : Fin d, (L_log j.castSucc) ^ (r j)) := by
                rw [← Finset.prod_mul_distrib]
                exact Finset.prod_congr rfl fun j _ => mul_pow _ _ _
              rw [hpv]; push_cast; ring
            rw [hfac, hvan_k i.val i.isLt r hr, Int.cast_zero, mul_zero]
          have hsum_m_le : t + (∑ j : Fin d, m j) ≤ P.M₀ - k * P.Δ := by
            have hkΔ : P.Δ ≤ P.M₀ - k * P.Δ := by
              rw [P.hM₀_eq]
              have h1 : (k + 1) * P.Δ ≤ P.K * P.Δ := Nat.mul_le_mul_right P.Δ hk
              have h2 : (k + 1) * P.Δ = k * P.Δ + P.Δ := by ring
              omega
            have hsub : P.M₀ - (k + 1) * P.Δ = P.M₀ - k * P.Δ - P.Δ := by
              have : (k + 1) * P.Δ = k * P.Δ + P.Δ := by ring
              omega
            omega
          -- 만약 L_log j.castSucc 중 하나가 0이면? 그 좌표는 v_vec = 0 이므로 직접 L_log 없이 바로 처리!
          -- 더 단순: w' lam := c_lam lam * (∏ Q^{lam})^i 로 두면 v_vec 없이 바로 sum_pow_vanish_rat 적용!!
          -- Wait: m 을 분리할 필요 없이 직접:
          -- (b_d)^t * t! * (목표 합) = ∑ lam, w lam * (∏ (b_d lam_j - b_j lam_d)^{m_j}) * (∑ v_vec lam j)^t!
          -- 여기에는 ∏ L_log^{m_j} 로 나누기가 필요 없다! 왜냐면 (b_d lam_j - b_j lam_d)^{m_j} 를
          -- 아예 v_vec 에 L_log 를 곱하지 말고, 각 j 에 대해 w_m := w * ∏ (lin)^{m_j} 로 묶으면 안 되고,
          -- v_lin(lam, j) := (b_d lam_j - b_j lam_d) 에 대해 `∑ w * ∏ v_lin^{r_j} = 0` 이므로
          -- `(∑ j, L_log j * v_lin lam j)^t` 전개하면 모든 항이 `∏ L_log^{s_j} * (∑ w * ∏ v_lin^{m_j + s_j})` = 0!!
          -- 오! L_log ≠ 0 가정 자체가 전혀 필요 없는 5줄 귀납 보조정리!
          have hvan_lin : ∀ r : Fin d → ℕ, (∑ j : Fin d, r j) ≤ P.M₀ - k * P.Δ →
              ∑ lam : PBox P.L_vec, w lam *
                ∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                  (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j) = 0 := by
            intro r hr
            have heq : ∑ lam : PBox P.L_vec, w lam *
                ∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                  (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j) =
                (PPsiInt Q b P₀ i.val r : ℚ) := by
              unfold PPsiInt; rw [Int.cast_sum]
              refine Finset.sum_congr rfl fun lam _ => by dsimp only [w]; push_cast; ring
            rw [heq, hvan_k i.val i.isLt r hr, Int.cast_zero]
          have hvan_weighted : ∀ (s : ℕ) (r : Fin d → ℕ), s + (∑ j : Fin d, r j) ≤ P.M₀ - k * P.Δ →
              ∑ lam : PBox P.L_vec, w lam *
                (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                  (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j)) *
                (∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                  (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) ^ s = 0 := by
            intro s
            induction s with
            | zero => intro r hr; simpa using hvan_lin r (by omega)
            | succ s ihs =>
              intro r hr
              have hsp : ∑ lam : PBox P.L_vec, w lam *
                  (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j)) *
                  (∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) ^ (s + 1) =
                  ∑ j₀ : Fin d, L_log j₀.castSucc *
                    ∑ lam : PBox P.L_vec, w lam *
                      (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                        (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (Function.update r j₀ (r j₀ + 1) j)) *
                      (∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                        (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) ^ s := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun lam _ => ?_
                rw [pow_succ, ← mul_assoc, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j₀ _ => ?_
                have hprod : (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (Function.update r j₀ (r j₀ + 1) j)) =
                    (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                      (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j)) *
                    ((b (Fin.last d) : ℚ) * ((lam j₀.castSucc).val : ℚ) -
                      (b j₀.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
                      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
                  simp only [Function.update_self, pow_succ]
                  have hrest : ∏ j ∈ Finset.univ.erase j₀,
                      ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                        (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (Function.update r j₀ (r j₀ + 1) j) =
                      ∏ j ∈ Finset.univ.erase j₀,
                        ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                          (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (r j) :=
                    Finset.prod_congr rfl fun j hj => by
                      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                  rw [hrest]; ring
                rw [hprod]; ring
              rw [hsp]
              refine Finset.sum_eq_zero fun j₀ _ => ?_
              rw [ihs (Function.update r j₀ (r j₀ + 1)), mul_zero]
              have hsum_upd : ∑ j : Fin d, Function.update r j₀ (r j₀ + 1) j = (∑ j : Fin d, r j) + 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                simp only [Function.update_self]
                have hrest : ∑ j ∈ Finset.univ.erase j₀, Function.update r j₀ (r j₀ + 1) j =
                    ∑ j ∈ Finset.univ.erase j₀, r j :=
                  Finset.sum_congr rfl fun j hj => by
                    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest]; omega
              omega
          have hrel : ∑ lam : PBox P.L_vec,
              c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) *
                (∏ r : Fin (d + 1), (Q r : ℚ) ^ (lam r).val) ^ i.val =
              (((b (Fin.last d) : ℚ)⁻¹) ^ t / (t.factorial : ℚ)) *
                ∑ lam : PBox P.L_vec, w lam *
                  (∏ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) ^ (m j)) *
                  (∑ j : Fin d, ((b (Fin.last d) : ℚ) * ((lam j.castSucc).val : ℚ) -
                    (b j.castSucc : ℚ) * ((lam (Fin.last d)).val : ℚ)) * L_log j.castSucc) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun lam _ => ?_
            dsimp only [c_lam, w, α_lam]
            rw [mul_pow]; ring
          rw [hrel, hvan_weighted t m hsum_m_le, mul_zero]
        -- 3) 차분으로 각 항이 ValGe p (2 * S_k)!
        rw [← sub_zero (∑ lam : PBox P.L_vec, _), ← hexact_zero, ← Finset.sum_sub_distrib]
        refine valGe_sum fun lam _ => ?_
        have hdiff_split :
            c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) * truncExp (S_k - t) (α_lam lam * (i.val : ℚ)) -
            c_lam lam * ((α_lam lam) ^ t / (t.factorial : ℚ)) * (∏ r : Fin (d + 1), (Q r : ℚ) ^ (lam r).val) ^ i.val =
            c_lam lam *
              (((α_lam lam) ^ t / (t.factorial : ℚ)) *
                (truncExp (S_k - t) (α_lam lam * (i.val : ℚ)) - truncExp S_k (α_lam lam * (i.val : ℚ))) +
              ((α_lam lam) ^ t / (t.factorial : ℚ)) *
                (truncExp S_k (α_lam lam * (i.val : ℚ)) - (∏ r : Fin (d + 1), (Q r : ℚ) ^ (lam r).val) ^ i.val)) := by
          ring
        rw [hdiff_split]
        have ht_val0 : ValGe p 0 ((α_lam lam) ^ t / (t.factorial : ℚ)) :=
          valGe_mono (by omega) (valGe_pow_div_factorial (hα3 lam) t)
        have htail_val : ValGe p (2 * (S_k : ℤ))
            (((α_lam lam) ^ t / (t.factorial : ℚ)) *
              (truncExp (S_k - t) (α_lam lam * (i.val : ℚ)) - truncExp S_k (α_lam lam * (i.val : ℚ)))) := by
          have hsub_sum : truncExp (S_k - t) (α_lam lam * (i.val : ℚ)) - truncExp S_k (α_lam lam * (i.val : ℚ)) =
              -∑ r ∈ Finset.Ico (S_k - t) S_k, (α_lam lam * (i.val : ℚ)) ^ r / (r.factorial : ℚ) := by
            unfold truncExp
            have hle : S_k - t ≤ S_k := Nat.sub_le S_k t
            have hsp : Finset.range S_k = Finset.range (S_k - t) ∪ Finset.Ico (S_k - t) S_k := by
              ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            rw [hsp, Finset.sum_union (by rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
            ring
          rw [hsub_sum, mul_neg, Finset.mul_sum]
          refine valGe_neg (valGe_sum fun r hr => ?_)
          have hr_ge : S_k - t ≤ r := (Finset.mem_Ico.mp hr).1
          have ht_le : t ≤ S_k := le_trans ht.le (Nat.le_mul_of_pos_left P.Δ hh_k_pos)
          have htr_ge : S_k ≤ t + r := by omega
          have hrew : ((α_lam lam) ^ t / (t.factorial : ℚ)) * ((α_lam lam * (i.val : ℚ)) ^ r / (r.factorial : ℚ)) =
              (((t + r).choose t : ℚ) * (i.val : ℚ) ^ r) * ((α_lam lam) ^ (t + r) / ((t + r).factorial : ℚ)) := by
            have hch : ((t + r).choose t : ℚ) * (t.factorial : ℚ) * (r.factorial : ℚ) = ((t + r).factorial : ℚ) := by
              have := Nat.choose_mul_factorial_mul_factorial (show t ≤ t + r by omega)
              rw [Nat.add_sub_cancel_left] at this
              exact_mod_cast this
            have ht_ne : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
            have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
            have htr_ne : ((t + r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t + r))
            rw [mul_pow, pow_add]
            field_simp [ht_ne, hr_ne, htr_ne]
            rw [← hch]; ring
          rw [hrew]
          have hcoef0 : ValGe p 0 (((t + r).choose t : ℚ) * (i.val : ℚ) ^ r) := by
            simpa using valGe_mul (valGe_nat_zero (p := p) ((t + r).choose t))
              (valGe_pow (valGe_nat_zero (p := p) i.val) r)
          refine valGe_mono ?_ (valGe_mul hcoef0 (valGe_pow_div_factorial (hα3 lam) (t + r)))
          omega
        exact by
          simpa using valGe_mul (hc_val0 lam)
            (valGe_add htail_val (by simpa using valGe_mul ht_val0 (hexp_α_Q lam i.val)))
      -- 4) 순수 유리다항식 Hermite 평가 정리 적용 at x!
      have hherm := padic_hermite_poly_valGe (p := p) hh_k_pos P.hΔ_pos hF_deg hF_taylor (x : ℤ)
      have hloss : (S_k / 2 : ℤ) ≤ 2 * (S_k : ℤ) - (P.Δ : ℤ) * (h_k : ℤ) - (P.Δ : ℤ) * (Nat.log p h_k : ℤ) := by
        have h4log := four_mul_log_le (Fact.out : p.Prime).two_le hh_k_ge16
        have hmul : 4 * (P.Δ * Nat.log p h_k) ≤ P.Δ * h_k := by
          have := Nat.mul_le_mul_left P.Δ h4log; linarith only [this]
        have hSk_eq : S_k = h_k * P.Δ := rfl
        have hcomm : P.Δ * h_k = S_k := by rw [hSk_eq, mul_comm]
        omega
      have hF_eval_val : ValGe p ((S_k / 2 : ℕ) : ℤ) (F_poly.eval (x : ℚ)) :=
        valGe_mono (by exact_mod_cast hloss) hherm
      -- F_poly.eval x = ∑ lam, c_lam * truncExp S_k (α_lam * x) ≡ PPsiInt Q b P₀ x m (mod p^{2 S_k})!
      have hF_eval_eq : F_poly.eval (x : ℚ) =
          ∑ lam : PBox P.L_vec, c_lam lam * truncExp S_k (α_lam lam * (x : ℚ)) := by
        dsimp only [F_poly, truncExp]
        rw [eval_finset_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [eval_finset_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [eval_mul, eval_C, eval_pow, eval_X]
        rw [mul_pow]; ring
      have hpsi_eq : (PPsiInt Q b P₀ x m : ℚ) =
          ∑ lam : PBox P.L_vec, c_lam lam * (∏ i : Fin (d + 1), (Q i : ℚ) ^ (lam i).val) ^ x := by
        unfold PPsiInt; rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun lam _ => by dsimp only [c_lam]; push_cast; ring
      have hdiff_x : ValGe p (2 * (S_k : ℤ)) (F_poly.eval (x : ℚ) - (PPsiInt Q b P₀ x m : ℚ)) := by
        rw [hF_eval_eq, hpsi_eq, ← Finset.sum_sub_distrib]
        refine valGe_sum fun lam _ => ?_
        rw [← mul_sub]
        simpa using valGe_mul (hc_val0 lam) (hexp_α_Q lam x)
      have hpsi_val : ValGe p ((S_k / 2 : ℕ) : ℤ) (PPsiInt Q b P₀ x m : ℚ) := by
        have hrew : (PPsiInt Q b P₀ x m : ℚ) =
            F_poly.eval (x : ℚ) - (F_poly.eval (x : ℚ) - (PPsiInt Q b P₀ x m : ℚ)) := by ring
        rw [hrew]
        exact valGe_sub hF_eval_val (valGe_mono (by omega) hdiff_x)
      have hdvd_psi : ((p : ℤ) ^ (S_k / 2)) ∣ PPsiInt Q b P₀ x m := dvd_int_of_valGe hpsi_val
      -- 5) 아르키메데스 상계: |PPsiInt Q b P₀ x m| < p^(S_k / 2) ⇒ PPsiInt Q b P₀ x m = 0!
      have habs_psi : |(PPsiInt Q b P₀ x m : ℝ)| < (p : ℝ) ^ (S_k / 2) := by
        have hbound : |(PPsiInt Q b P₀ x m : ℝ)| ≤
            N_r * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
              Real.exp ((2 * h_k : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
          unfold PPsiInt; rw [Int.cast_sum]
          calc |∑ lam : PBox P.L_vec, _|
              ≤ ∑ lam : PBox P.L_vec,
                  |((P₀ lam * (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
                      b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ (m j)) *
                    (∏ i : Fin (d + 1), (Q i : ℤ) ^ (lam i).val) ^ x : ℤ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _lam : PBox P.L_vec,
                  (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                    Real.exp ((2 * h_k : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)) := by
                refine Finset.sum_le_sum fun lam _ => ?_
                push_cast
                rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, Finset.abs_prod]
                have h1 : ∏ j : Fin d, |((b (Fin.last d) : ℝ) * ((lam j.castSucc).val : ℝ) -
                    (b j.castSucc : ℝ) * ((lam (Fin.last d)).val : ℝ)) ^ (m j)| ≤
                    (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := by
                  calc ∏ j : Fin d, _
                      ≤ ∏ j : Fin d, (4 * (B : ℝ) * P.L₀ + 2) ^ (m j) := by
                        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
                        rw [abs_pow]
                        exact pow_le_pow_left₀ (abs_nonneg _) (hlin_bound lam j) _
                    _ = (4 * (B : ℝ) * P.L₀ + 2) ^ (∑ j : Fin d, m j) := by rw [Finset.prod_pow_eq_pow_sum]
                    _ ≤ (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ := pow_le_pow_right₀ h4BL_ge1 (by omega)
                have h2 : (∏ i : Fin (d + 1), |(Q i : ℝ) ^ (lam i).val|) ^ x ≤
                    Real.exp ((2 * h_k : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
                  have hprod_exp : ∏ i : Fin (d + 1), |(Q i : ℝ) ^ (lam i).val| =
                      Real.exp (∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ)) := by
                    rw [Real.exp_sum]
                    refine Finset.prod_congr rfl fun i _ => ?_
                    rw [abs_of_nonneg (by positivity), Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hQ_pos i)]
                  rw [hprod_exp, ← Real.exp_nat_mul]
                  apply Real.exp_le_exp.mpr
                  have hx_le : (x : ℝ) ≤ 2 * (h_k : ℝ) := by
                    have hx' : x < 2 * h_k := by dsimp [h_k]; rw [pow_succ'] at hx; linarith
                    exact_mod_cast hx'.le
                  have hs_b := hlogsum_bound lam
                  calc (x : ℝ) * ∑ i : Fin (d + 1), ((lam i).val : ℝ) * Real.log (Q i : ℝ)
                      ≤ (2 * (h_k : ℝ)) * (((d + 1 : ℕ) : ℝ) * P.L₀) :=
                        mul_le_mul hx_le hs_b.2 hs_b.1 (by positivity)
                    _ = (2 * (h_k : ℝ)) * ((d + 1 : ℕ) : ℝ) * P.L₀ := by ring
                push_cast at h2
                have hm1 := mul_le_mul (hP₀_abs lam) h1 (by positivity) (by positivity)
                exact mul_le_mul hm1 h2 (by positivity) (by positivity)
            _ = (Fintype.card (PBox P.L_vec) : ℝ) * (H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  Real.exp ((2 * h_k : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀)) := by simp
            _ = N_r * H₀_r * (4 * (B : ℝ) * P.L₀ + 2) ^ P.M₀ *
                  Real.exp ((2 * h_k : ℝ) * ((d + 1 : ℕ) : ℝ) * P.L₀) := by
                rw [hN_card]; dsimp only [N_r]; ring
        have hlt := P.harch_lt k hklt
        dsimp only [N_r, H₀_r, A_r, N_nat, h_k, S_k] at hbound hlt ⊢
        push_cast at hbound hlt ⊢
        exact lt_of_le_of_lt hbound hlt
      by_contra hne0
      have hdvd_abs : ((p : ℤ) ^ (S_k / 2)) ≤ |PPsiInt Q b P₀ x m| := by
        rcases hdvd_psi with ⟨c, hc⟩
        have hc0 : c ≠ 0 := fun h0 => hne0 (by simp [hc, h0])
        have hc1 : 1 ≤ |c| := Int.one_le_abs hc0
        rw [hc, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℤ) p) (S_k / 2)]
      have hdvd_r : (p : ℝ) ^ (S_k / 2) ≤ |(PPsiInt Q b P₀ x m : ℝ)| := by exact_mod_cast hdvd_abs
      linarith only [habs_psi, hdvd_r]
  -- 3) k = K 에서 Vandermonde 행렬식으로 P₀ = 0 모순!
  have hvan_all : ∀ r : Fin N_nat, ∑ j : Fin N_nat,
      (∏ i : Fin (d + 1), (Q i : ℚ) ^ (eCol j i).val) ^ r.val * (P₀ (eCol j) : ℚ) = 0 := by
    intro r
    have hr_lt : r.val < 2 ^ P.K * P.h₀ := lt_of_lt_of_le r.isLt P.h2K_ge_N
    have h0 := hind P.K le_rfl r.val hr_lt (fun _ => 0) (by simp)
    unfold PPsiInt at h0
    have hq0 : (∑ lam : PBox P.L_vec,
        P₀ lam * (∏ j : Fin d, (b (Fin.last d) * ((lam j.castSucc).val : ℤ) -
          b j.castSucc * ((lam (Fin.last d)).val : ℤ)) ^ 0) *
        (∏ i : Fin (d + 1), (Q i : ℤ) ^ (lam i).val) ^ r.val : ℚ) = 0 := by
      exact_mod_cast h0
    rw [← Equiv.sum_comp eCol] at hq0
    rw [← hq0]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pow_zero, Finset.prod_const_one, mul_one]
    push_cast; ring
  let R : Fin N_nat → ℚ := fun j => ∏ i : Fin (d + 1), (Q i : ℚ) ^ (eCol j i).val
  have hR_inj : Function.Injective R := by
    intro j₁ j₂ heq
    have hnat_eq : (∏ i : Fin (d + 1), Q i ^ (eCol j₁ i).val) =
        ∏ i : Fin (d + 1), Q i ^ (eCol j₂ i).val := by
      have : ((∏ i : Fin (d + 1), Q i ^ (eCol j₁ i).val : ℕ) : ℚ) =
          ((∏ i : Fin (d + 1), Q i ^ (eCol j₂ i).val : ℕ) : ℚ) := by
        simpa [R] using heq
      exact_mod_cast this
    -- 소인수분해 유일성: 각 소수 q i 의 지수가 padicExp p * (eCol j i).val 로 일치!
    apply eCol.injective
    funext i
    apply Fin.ext
    have hfac := congrArg (fun m => Nat.factorization m (q i)) hnat_eq
    have hfac_eval : ∀ lam : PBox P.L_vec,
        Nat.factorization (∏ k : Fin (d + 1), Q k ^ (lam k).val) (q i) =
          padicExp p * (lam i).val := by
      intro lam
      have hne : ∀ k ∈ Finset.univ, Q k ^ (lam k).val ≠ 0 := fun k _ => (pow_pos (hQ_pos k) _).ne'
      rw [Nat.factorization_prod hne]; change (Finsupp.applyAddHom (q i)) (∑ k : Fin (d + 1), (Q k ^ (lam k).val).factorization) = _; rw [map_sum]; simp only [Finsupp.applyAddHom_apply]
      rw [Finset.sum_eq_single i]
      · dsimp only [Q]
        rw [← pow_mul, (hprime i).factorization_pow, Finsupp.single_eq_same]
      · intro k _ hki
        dsimp only [Q]
        rw [← pow_mul, (hprime k).factorization_pow, Finsupp.single_eq_of_ne (fun h => hki (hinj h.symm))]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hfac_eval (eCol j₁), hfac_eval (eCol j₂)] at hfac
    exact Nat.eq_of_mul_eq_mul_left (padicExp_pos Fact.out) hfac
  -- (Matrix.vandermonde R)ᵀ *ᵥ (fun j => (P₀ (eCol j) : ℚ)) = 0!
  let M_v : Matrix (Fin N_nat) (Fin N_nat) ℚ := (Matrix.vandermonde R)ᵀ
  let vec : Fin N_nat → ℚ := fun j => (P₀ (eCol j) : ℚ)
  have hMv_zero : M_v.mulVec vec = 0 := by
    funext r
    simp only [M_v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply, vec]
    exact hvan_all r
  have hdet_ne : M_v.det ≠ 0 := by
    dsimp only [M_v]
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hji : j ≠ i := ne_of_lt (Finset.mem_Ioi.mp hi)
    exact sub_ne_zero.mpr fun h => hji (hR_inj h.symm)
  have hvec_zero : vec = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hMv_zero
  rcases hP₀_ne with ⟨lam, hlam_ne⟩
  have h0 : vec (eCol.symm lam) = 0 := congrFun hvec_zero (eCol.symm lam)
  dsimp only [vec] at h0
  rw [Equiv.apply_symm_apply] at h0
  exact hlam_ne (Int.cast_eq_zero.mp h0)

/-! ## 5. 명시적 파라미터 구성기, 초등 LTE 환원, 및 임의 차원 $p$-진 Baker 주정리 -/

/-- 임의 차원 $n \ge 2$ $p$-진 Baker 정리의 명시적 상계 표현:
$e_p = \mathrm{padicExp}\, p \le p^3$, $\Omega_Q = e_p^n \prod \log q_i$,
$W = \log(B + 2) + \log(\Omega_Q + 2) + 4$에 대해:
$$\mathrm{padicBakerNLogExpr}\, p\, q\, B
  = 2^{22 n^2 + 80 n} \cdot n^{8 n^2 + 14 n} \cdot \Omega_Q^{2 n + 1} \cdot W^{2 n^2 + 5 n + 6}.$$
- $p$에 대해 **순수 다항** ($\le p^{3n(2n+1)}$),
- $\Omega = \prod \log q_i$에 대해 **순수 다항** ($\Omega^{2n+1}$),
- $B$에 대해 **순수 다중로그** ($(\log(B + 2))^{2n^2 + 5n + 6}$)! -/
noncomputable def padicBakerNLogExpr {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  let Ω : ℝ := ∏ i : Fin n, Real.log (q i : ℝ)
  let Ω_Q : ℝ := ((padicExp p : ℕ) : ℝ) ^ n * Ω
  let W : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Ω_Q + 2) + 4
  (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
    Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6)

private lemma padicBakerNLogExpr_nonneg {n : ℕ} {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (B : ℕ) :
    0 ≤ padicBakerNLogExpr p q B := by
  unfold padicBakerNLogExpr
  dsimp only
  have hΩ_nn : 0 ≤ ∏ i : Fin n, Real.log (q i : ℝ) :=
    Finset.prod_nonneg fun i _ => Real.log_nonneg (by exact_mod_cast (hprime i).one_le)
  have hΩQ_nn : 0 ≤ ((padicExp p : ℕ) : ℝ) ^ n * ∏ i : Fin n, Real.log (q i : ℝ) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hΩ_nn
  have hW_nn : 0 ≤ Real.log ((B : ℝ) + 2) +
      Real.log (((padicExp p : ℕ) : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) + 2) + 4 := by
    have h1 : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
    have h2 : 0 ≤ Real.log (((padicExp p : ℕ) : ℝ) ^ n * (∏ i : Fin n, Real.log (q i : ℝ)) + 2) :=
      Real.log_nonneg (by linarith only [hΩQ_nn])
    linarith only [h1, h2]
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hΩQ_nn _)) (pow_nonneg hW_nn _)

private lemma ceil_padicBakerNLogExpr_le {n p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hprime : ∀ i, (q i).Prime) (B : ℕ) :
    (Nat.ceil (padicBakerNLogExpr p q B) : ℝ) ≤ padicBakerNLogExpr p q B + 1 :=
  le_of_lt (Nat.ceil_lt_add_one (padicBakerNLogExpr_nonneg hp hprime B))

set_option maxHeartbeats 600000 in
/-- 불투명 파라미터 보조정리: `n, B, K, Δ, h₀, M₀, V, p, Ω_Q, W, L₀, N_r`를 자유 변수로 두어
`hV_ge`와 `harch_lt`를 `whnf` 전개 없이 즉시 증명한다! -/
private lemma mkPadicBakerNLogParams_ineqs
    (n B K Δ h₀ M₀ V p : ℕ) (Ω_Q W L₀ N_r : ℝ)
    (hn_ge2 : 2 ≤ n) (hB : 1 ≤ B) (hp2 : 2 ≤ p)
    (hΩ_pos : 0 < Ω_Q)
    (hW_ge4 : (4 : ℝ) ≤ W)
    (hL₀_ge1 : 1 ≤ L₀)
    (hL₀_eq : L₀ = Ω_Q * ((2 : ℝ) ^ (11 * n + 16) * (n : ℝ) ^ (4 * n + 2)) * W ^ (n + 2))
    (hK_pos : 1 ≤ K)
    (hK_ge : 2 * (n : ℝ) * Real.log (2 * L₀ + 2) ≤ (K : ℝ))
    (hK_le_exp : (K : ℝ) ≤ 2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 3)
    (hK_le : (K : ℝ) ≤ 34 * (n : ℝ) ^ 3 * W)
    (hlog4BL₀ : Real.log (4 * (B : ℝ) * L₀ + 4) ≤ 20 * (n : ℝ) ^ 2 * W)
    (hΔ_pos : 1 ≤ Δ)
    (hΔ_ge : 40 * (n : ℝ) * L₀ ≤ (Δ : ℝ))
    (hΔ_le : (Δ : ℝ) ≤ 42 * (n : ℝ) * L₀)
    (hh₀_ge16 : 16 ≤ h₀)
    (hh₀_ge : 32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) ≤ (h₀ : ℝ))
    (hh₀_le : (h₀ : ℝ) ≤ 34 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) + 17)
    (hM₀_eq : M₀ = K * Δ)
    (hN_pos : 0 < N_r)
    (hlogN_le : Real.log N_r ≤ (n : ℝ) * Real.log (2 * L₀ + 2))
    (hV_ge_expr : (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
      Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6) - 1 ≤ (V : ℝ)) :
    (2 * (2 ^ K * h₀ * Δ) ≤ V) ∧
    (let A_r : ℝ := (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp ((h₀ : ℝ) * (n : ℝ) * L₀)
     let H₀_r : ℝ := 4 * N_r * A_r
     ∀ k < K,
       N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
         Real.exp ((2 * (2 ^ k * h₀ : ℕ) : ℝ) * (n : ℝ) * L₀) <
       (p : ℝ) ^ ((2 ^ k * h₀ * Δ) / 2)) := by
  have hn_r_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
  have hL₀_pos : 0 < L₀ := by linarith only [hL₀_ge1]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  have hh₀_r16 : (16 : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hh₀_ge16
  have hK_r1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hΔ_r1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hlog4_ge1 : (1 : ℝ) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by
    have hBL_nn : (0 : ℝ) ≤ (B : ℝ) * L₀ := mul_nonneg (Nat.cast_nonneg B) hL₀_pos.le
    have hl := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 4 * (B : ℝ) * L₀ + 4 by linarith only [hBL_nn])
    have hl4 : (1 : ℝ) < Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_gt_d9]
    linarith only [hl, hl4]
  have hlog4_nn : 0 ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := by linarith only [hlog4_ge1]
  constructor
  · -- (1) 2 * (2^K * h₀ * Δ) ≤ V!
    suffices hreal : ((2 * (2 ^ K * h₀ * Δ) : ℕ) : ℝ) ≤ (V : ℝ) by exact_mod_cast hreal
    -- 2^K ≤ exp(K) ≤ exp(2*n*log(2*L₀+2) + 3) ≤ 32 * (4*L₀)^(2*n)!
    have h2K_ub : ((2 ^ K : ℕ) : ℝ) ≤ 32 * (4 * L₀) ^ (2 * n) := by
      have h1 : ((2 ^ K : ℕ) : ℝ) ≤ Real.exp (K : ℝ) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
        calc ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
          _ ≤ (Real.exp 1) ^ K := pow_le_pow_left₀ (by norm_num) h2e K
          _ = Real.exp (K : ℝ) := by rw [← Real.exp_nat_mul]; simp
      have h2 : Real.exp (K : ℝ) ≤ Real.exp (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 3) :=
        Real.exp_le_exp.mpr hK_le_exp
      have h3 : Real.exp (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 3) =
          Real.exp 3 * (2 * L₀ + 2) ^ (2 * n) := by
        rw [Real.exp_add, mul_comm, show 2 * (n : ℝ) * Real.log (2 * L₀ + 2) =
            ((2 * n : ℕ) : ℝ) * Real.log (2 * L₀ + 2) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by linarith only [hL₀_pos])]
      have he3 : Real.exp (3 : ℝ) ≤ 32 := by
        have he1 : Real.exp (1 : ℝ) ≤ 3 := by linarith only [Real.exp_one_lt_d9]
        calc Real.exp (3 : ℝ) = Real.exp ((3 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ (3 : ℕ) := Real.exp_nat_mul 1 3
          _ ≤ (3 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
          _ ≤ 32 := by norm_num
      have h4L : (2 * L₀ + 2) ^ (2 * n) ≤ (4 * L₀) ^ (2 * n) :=
        pow_le_pow_left₀ (by linarith only [hL₀_pos]) (by linarith only [hL₀_ge1]) (2 * n)
      calc ((2 ^ K : ℕ) : ℝ) ≤ Real.exp (K : ℝ) := h1
        _ ≤ Real.exp (2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 3) := h2
        _ = Real.exp 3 * (2 * L₀ + 2) ^ (2 * n) := h3
        _ ≤ 32 * (4 * L₀) ^ (2 * n) := mul_le_mul he3 h4L (by positivity) (by norm_num)
    -- h₀ ≤ 2^15 * n^5 * W^2
    have hh₀_ub : (h₀ : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 := by
      have hm := mul_le_mul hK_le hlog4BL₀ hlog4_nn (by positivity)
      have h1 : (h₀ : ℝ) ≤ 34 * ((34 * (n : ℝ) ^ 3 * W) * (20 * (n : ℝ) ^ 2 * W)) + 17 := by
        linarith only [hh₀_le, hm]
      have hbase1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 * W ^ 2 := by
        have h1' : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith only [hn_r_ge2])
        have h2' : (1 : ℝ) ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_ge4])
        nlinarith only [h1', h2']
      have heq : 34 * ((34 * (n : ℝ) ^ 3 * W) * (20 * (n : ℝ) ^ 2 * W)) =
          23120 * ((n : ℝ) ^ 5 * W ^ 2) := by ring
      have h2_15 : (23120 + 17 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
      nlinarith only [h1, heq, hbase1, h2_15]
    -- 2 * 2^K * h₀ * Δ ≤ 2^(4*n + 27) * n^6 * W^2 * L₀^(2*n + 1)
    have hprod_L0 : ((2 * (2 ^ K * h₀ * Δ) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1) := by
      push_cast
      have hm1 := mul_le_mul h2K_ub hh₀_ub (by positivity) (by positivity)
      have hm2 := mul_le_mul hm1 hΔ_le (by positivity) (by positivity)
      push_cast at hm2
      have h4pow : (4 * L₀) ^ (2 * n) = (2 : ℝ) ^ (4 * n) * L₀ ^ (2 * n) := by
        rw [mul_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
        congr 1; ring
      have heq1 : 2 * (32 * (4 * L₀) ^ (2 * n) * ((2 : ℝ) ^ (15 : ℕ) * (n : ℝ) ^ 5 * W ^ 2) * (42 * (n : ℝ) * L₀)) =
          (2 * 32 * 42 : ℝ) * (2 : ℝ) ^ (15 : ℕ) * ((2 : ℝ) ^ (4 * n) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1)) := by
        rw [h4pow, pow_succ]; ring
      have hcoeff : (2 * 32 * 42 : ℝ) * (2 : ℝ) ^ (15 : ℕ) ≤ (2 : ℝ) ^ (27 : ℕ) := by norm_num
      have heq2 : (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1) =
          (2 : ℝ) ^ (27 : ℕ) * ((2 : ℝ) ^ (4 * n) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1)) := by
        rw [pow_add]; ring
      have hpos : 0 ≤ (2 : ℝ) ^ (4 * n) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1) := by positivity
      nlinarith only [hm2, heq1, hcoeff, heq2, hpos]
    -- 이제 L₀ = Ω_Q * 2^(11n+16) * n^(4n+2) * W^(n+2) 대입하여 ≤ (V_expr) - 1 ≤ V!
    have hL0_pow : L₀ ^ (2 * n + 1) =
        (2 : ℝ) ^ ((11 * n + 16) * (2 * n + 1)) * (n : ℝ) ^ ((4 * n + 2) * (2 * n + 1)) *
        Ω_Q ^ (2 * n + 1) * W ^ ((n + 2) * (2 * n + 1)) := by
      rw [hL₀_eq, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    have hbig : (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 * W ^ 2 * L₀ ^ (2 * n + 1) + 1 ≤
        (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
          Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6) := by
      rw [hL0_pow]
      have hcomb : (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 * W ^ 2 *
          ((2 : ℝ) ^ ((11 * n + 16) * (2 * n + 1)) * (n : ℝ) ^ ((4 * n + 2) * (2 * n + 1)) *
            Ω_Q ^ (2 * n + 1) * W ^ ((n + 2) * (2 * n + 1))) =
          (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) *
          (n : ℝ) ^ (6 + (4 * n + 2) * (2 * n + 1)) *
          Ω_Q ^ (2 * n + 1) * W ^ (2 + (n + 2) * (2 * n + 1)) := by
        have h1 : (2 : ℝ) ^ (4 * n + 27) * (2 : ℝ) ^ ((11 * n + 16) * (2 * n + 1)) =
            (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) := (pow_add 2 _ _).symm
        have h2 : (n : ℝ) ^ 6 * (n : ℝ) ^ ((4 * n + 2) * (2 * n + 1)) =
            (n : ℝ) ^ (6 + (4 * n + 2) * (2 * n + 1)) := (pow_add (n : ℝ) _ _).symm
        have h3 : W ^ 2 * W ^ ((n + 2) * (2 * n + 1)) =
            W ^ (2 + (n + 2) * (2 * n + 1)) := (pow_add W _ _).symm
        calc _ = ((2 : ℝ) ^ (4 * n + 27) * (2 : ℝ) ^ ((11 * n + 16) * (2 * n + 1))) *
                 ((n : ℝ) ^ 6 * (n : ℝ) ^ ((4 * n + 2) * (2 * n + 1))) *
                 Ω_Q ^ (2 * n + 1) * (W ^ 2 * W ^ ((n + 2) * (2 * n + 1))) := by ring
          _ = _ := by rw [h1, h2, h3]
      rw [hcomb]
      have he1 : 4 * n + 27 + (11 * n + 16) * (2 * n + 1) + 1 ≤ 22 * n * n + 80 * n := by
        have : 4 * n + 27 + (11 * n + 16) * (2 * n + 1) + 1 = 22 * n * n + 47 * n + 44 := by ring
        omega
      have he2 : 6 + (4 * n + 2) * (2 * n + 1) ≤ 8 * n * n + 14 * n := by
        have : 6 + (4 * n + 2) * (2 * n + 1) = 8 * n * n + 8 * n + 8 := by ring
        omega
      have he3 : 2 + (n + 2) * (2 * n + 1) ≤ 2 * n * n + 5 * n + 6 := by
        have : 2 + (n + 2) * (2 * n + 1) = 2 * n * n + 5 * n + 4 := by ring
        omega
      have hp1 : (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) * 2 ≤
          (2 : ℝ) ^ (22 * n * n + 80 * n) := by
        calc (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) * 2
            = (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1) + 1) := (pow_succ 2 _).symm
          _ ≤ (2 : ℝ) ^ (22 * n * n + 80 * n) := pow_le_pow_right₀ (by norm_num) he1
      have hp2 : (n : ℝ) ^ (6 + (4 * n + 2) * (2 * n + 1)) ≤ (n : ℝ) ^ (8 * n * n + 14 * n) :=
        pow_le_pow_right₀ (by linarith only [hn_r_ge2]) he2
      have hp3 : W ^ (2 + (n + 2) * (2 * n + 1)) ≤ W ^ (2 * n * n + 5 * n + 6) :=
        pow_le_pow_right₀ (by linarith only [hW_ge4]) he3
      have h2X : 2 * ((2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) *
            (n : ℝ) ^ (6 + (4 * n + 2) * (2 * n + 1)) *
            Ω_Q ^ (2 * n + 1) * W ^ (2 + (n + 2) * (2 * n + 1))) ≤
          (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
            Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6) := by
        have h12 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        have h123 := mul_le_mul_of_nonneg_right h12 (pow_nonneg hΩ_pos.le (2 * n + 1))
        have h1234 := mul_le_mul h123 hp3 (by positivity) (by positivity)
        linarith only [h1234]
      -- 또한 X ≥ 1 (왜냐하면 L₀ ≥ 1 이므로 2^(4n+27) * n^6 * W^2 * L₀^(2n+1) ≥ 1)!
      have hX_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n + 27 + (11 * n + 16) * (2 * n + 1)) *
          (n : ℝ) ^ (6 + (4 * n + 2) * (2 * n + 1)) *
          Ω_Q ^ (2 * n + 1) * W ^ (2 + (n + 2) * (2 * n + 1)) := by
        rw [← hcomb, ← hL0_pow]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n + 27) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by linarith only [hn_r_ge2])
        have h3 : (1 : ℝ) ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_ge4])
        have h4 : (1 : ℝ) ≤ L₀ ^ (2 * n + 1) := one_le_pow₀ hL₀_ge1
        have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 := by nlinarith only [h1, h2]
        have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n + 27) * (n : ℝ) ^ 6 * W ^ 2 := by nlinarith only [h12, h3]
        nlinarith only [h123, h4]
      linarith only [h2X, hX_ge1]
    linarith only [hprod_L0, hbig, hV_ge_expr]
  · -- (2) 모든 k < K 에 대해 아르키메데스 상계 < p^(S_k / 2)!
    intro A_r H₀_r k hk
    set h_k : ℕ := 2 ^ k * h₀
    set S_k : ℕ := h_k * Δ
    have hh_k_ge : (h₀ : ℝ) ≤ (h_k : ℝ) := by
      dsimp only [h_k]; push_cast
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith only [h1, hh₀_r16]
    have hh_k_pos : (0 : ℝ) < (h_k : ℝ) := by linarith only [hh_k_ge, hh₀_r16]
    have h4BL2_pos : (0 : ℝ) < 4 * (B : ℝ) * L₀ + 2 := by
      have : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B; nlinarith only [this, hL₀_pos]
    have hLHS_pos : (0 : ℝ) < N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
        Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀) := by
      dsimp only [H₀_r, A_r]
      exact mul_pos (mul_pos (mul_pos hN_pos (mul_pos (mul_pos (by norm_num) hN_pos)
        (mul_pos (pow_pos h4BL2_pos M₀) (Real.exp_pos _)))) (pow_pos h4BL2_pos M₀)) (Real.exp_pos _)
    have hp_r2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp_gt : (1 / 2 : ℝ) < Real.log (p : ℝ) := by
      have := Real.log_le_log (by norm_num) hp_r2
      linarith only [this, Real.log_two_gt_d9]
    -- log(LHS) < (S_k / 2) * log p!
    suffices hlog_lt : Real.log (N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
        Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀)) <
        ((S_k / 2 : ℕ) : ℝ) * Real.log (p : ℝ) by
      have h1 := Real.exp_lt_exp.mpr hlog_lt
      rw [Real.exp_log hLHS_pos, Real.exp_nat_mul, Real.exp_log (by linarith only [hp_r2])] at h1
      exact h1
    have hLHS_eq : N_r * H₀_r * (4 * (B : ℝ) * L₀ + 2) ^ M₀ *
        Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀) =
        4 * N_r ^ 2 * (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) *
          Real.exp (((h₀ : ℝ) + 2 * (h_k : ℝ)) * (n : ℝ) * L₀) := by
      dsimp only [H₀_r, A_r]
      rw [show (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) = (4 * (B : ℝ) * L₀ + 2) ^ M₀ * (4 * (B : ℝ) * L₀ + 2) ^ M₀ by
        rw [two_mul, pow_add]]
      have hexp : Real.exp ((h₀ : ℝ) * (n : ℝ) * L₀) * Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀) =
          Real.exp (((h₀ : ℝ) + 2 * (h_k : ℝ)) * (n : ℝ) * L₀) := by
        rw [← Real.exp_add]; push_cast; congr 1; ring
      calc N_r * (4 * N_r * ((4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp ((h₀ : ℝ) * (n : ℝ) * L₀))) *
            (4 * (B : ℝ) * L₀ + 2) ^ M₀ * Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀)
          = 4 * N_r ^ 2 * ((4 * (B : ℝ) * L₀ + 2) ^ M₀ * (4 * (B : ℝ) * L₀ + 2) ^ M₀) *
            (Real.exp ((h₀ : ℝ) * (n : ℝ) * L₀) * Real.exp ((2 * (h_k : ℕ) : ℝ) * (n : ℝ) * L₀)) := by ring
        _ = _ := by rw [hexp]
    have h4N2_pos : (0 : ℝ) < 4 * N_r ^ 2 := mul_pos (by norm_num) (pow_pos hN_pos 2)
    have hpowBL_pos : (0 : ℝ) < (4 * (B : ℝ) * L₀ + 2) ^ (2 * M₀) := pow_pos h4BL2_pos (2 * M₀)
    rw [hLHS_eq, Real.log_mul (mul_pos h4N2_pos hpowBL_pos).ne' (Real.exp_pos _).ne',
        Real.log_mul h4N2_pos.ne' hpowBL_pos.ne',
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_pos hN_pos 2).ne',
        Real.log_pow, Real.log_pow, Real.log_exp]
    have hSk_eq : (S_k : ℝ) = (h_k : ℝ) * (Δ : ℝ) := by dsimp [S_k]; push_cast; ring
    -- 각 항을 S_k 의 1/16 이하로 제한:
    -- 1) log 4 + 2 * log N_r ≤ 2 + 2*n*log(2L₀+2) ≤ 2 + K ≤ (1/32) * S_k
    have ht1 : Real.log (4 : ℝ) + ((2 : ℕ) : ℝ) * Real.log N_r ≤ (1 / 32 : ℝ) * (S_k : ℝ) := by
      have hl4 : Real.log (4 : ℝ) ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
      have h2N : 2 * Real.log N_r ≤ (K : ℝ) := by linarith only [hlogN_le, hK_ge]
      have hK_le_h : 32 * (K : ℝ) ≤ (h_k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog4_ge1 (by positivity : 0 ≤ 32 * (K : ℝ))
        linarith only [hh₀_ge, this, hh_k_ge]
      have hΔ_ge80 : (80 : ℝ) ≤ (Δ : ℝ) := by
        have hnL : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
        linarith only [hΔ_ge, hnL]
      have h1 : 32 * (2 + (K : ℝ)) ≤ (h_k : ℝ) * (Δ : ℝ) := by
        have hK2 : 2 + (K : ℝ) ≤ 3 * (K : ℝ) := by linarith only [hK_r1]
        have ha : 32 * (2 + (K : ℝ)) ≤ 3 * (h_k : ℝ) := by linarith only [hK2, hK_le_h]
        have hb : 3 * (h_k : ℝ) ≤ (h_k : ℝ) * (Δ : ℝ) := by nlinarith only [hh_k_pos, hΔ_ge80]
        linarith only [ha, hb]
      push_cast; rw [hSk_eq]; linarith only [hl4, h2N, h1]
    -- 2) 2 * M₀ * log(4BL₀+2) ≤ 2 * K * Δ * log(4BL₀+4) ≤ (1/16) * h₀ * Δ ≤ (1/16) * S_k!
    have ht2 : ((2 * M₀ : ℕ) : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 2) ≤ (1 / 16 : ℝ) * (S_k : ℝ) := by
      have hlB : Real.log (4 * (B : ℝ) * L₀ + 2) ≤ Real.log (4 * (B : ℝ) * L₀ + 4) :=
        Real.log_le_log h4BL2_pos (by linarith)
      have h1 : ((2 * M₀ : ℕ) : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 2) ≤
          2 * (K : ℝ) * (Δ : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) := by
        have hM : ((2 * M₀ : ℕ) : ℝ) = 2 * (K : ℝ) * (Δ : ℝ) := by rw [hM₀_eq]; push_cast; ring
        rw [hM]
        exact mul_le_mul_of_nonneg_left hlB (by positivity)
      have h2 := mul_le_mul_of_nonneg_right hh₀_ge (by linarith only [hΔ_r1] : (0 : ℝ) ≤ (Δ : ℝ))
      have h3 : (h₀ : ℝ) * (Δ : ℝ) ≤ (h_k : ℝ) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_right hh_k_ge (by linarith only [hΔ_r1])
      rw [hSk_eq]; linarith only [h1, h2, h3]
    -- 3) (h₀ + 2*h_k) * n * L₀ ≤ 3 * h_k * n * L₀ ≤ (3 / 40) * h_k * Δ = (3 / 40) * S_k!
    have ht3 : ((h₀ : ℝ) + 2 * (h_k : ℝ)) * (n : ℝ) * L₀ ≤ (3 / 40 : ℝ) * (S_k : ℝ) := by
      have h1 : ((h₀ : ℝ) + 2 * (h_k : ℝ)) * ((n : ℝ) * L₀) ≤ (3 * (h_k : ℝ)) * ((n : ℝ) * L₀) :=
        mul_le_mul_of_nonneg_right (by linarith only [hh_k_ge]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hΔ_ge (by linarith only [hh_k_pos] : (0 : ℝ) ≤ (h_k : ℝ))
      rw [hSk_eq]; linarith only [h1, h2]
    -- 4) 우변: ((S_k / 2 : ℕ) : ℝ) * log p ≥ ((S_k - 1) / 2) * (1 / 2) ≥ (1 / 5) * S_k > (1/32 + 1/16 + 3/40) * S_k!
    have hSk_ge100 : (100 : ℝ) ≤ (S_k : ℝ) := by
      have hnL : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
      have hΔ80 : (80 : ℝ) ≤ (Δ : ℝ) := by linarith only [hΔ_ge, hnL]
      rw [hSk_eq]; nlinarith only [hh_k_ge, hh₀_r16, hΔ80]
    have hdiv2 : ((S_k : ℝ) - 1) / 2 ≤ ((S_k / 2 : ℕ) : ℝ) := by
      have hdm := Nat.div_add_mod S_k 2
      have hmod : S_k % 2 ≤ 1 := by omega
      have hr : (S_k : ℝ) = 2 * ((S_k / 2 : ℕ) : ℝ) + ((S_k % 2 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
      have hm : ((S_k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
      linarith only [hr, hm]
    have hrhs_lb : (1 / 5 : ℝ) * (S_k : ℝ) < ((S_k / 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      have hpos_div : (0 : ℝ) < ((S_k : ℝ) - 1) / 2 := by linarith only [hSk_ge100]
      have h1 : ((S_k : ℝ) - 1) / 2 * (1 / 2 : ℝ) < ((S_k / 2 : ℕ) : ℝ) * Real.log (p : ℝ) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hdiv2 hlogp_gt (by norm_num) (by linarith only [hpos_div, hdiv2])
      linarith only [h1, hSk_ge100]
    linarith only [ht1, ht2, ht3, hrhs_lb]

set_option maxHeartbeats 600000 in
/-- **보조정리 26.6 (명시적 `PadicBakerNLogParams` 생성기)**:
`P.V = Nat.ceil (padicBakerNLogExpr p q B)`를 만족하는 유효한 파라미터 번들을 구성한다! -/
private noncomputable def mkPadicBakerNLogParams {d : ℕ} (hd : 1 ≤ d)
    {p : ℕ} (hp : p.Prime) {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime)
    {B : ℕ} (hB : 1 ≤ B) :
    { P : PadicBakerNLogParams p (fun i => q i ^ padicExp p) B //
      (P.V : ℝ) ≤ padicBakerNLogExpr p q B + 1 } := by
  let n : ℕ := d + 1
  have hn_ge2 : 2 ≤ n := by dsimp [n]; omega
  have hn_r_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
  let Q : Fin (d + 1) → ℕ := fun i => q i ^ padicExp p
  have hlogq_gt : ∀ i : Fin (d + 1), (1 / 2 : ℝ) < Real.log (q i : ℝ) := fun i => by
    have h2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
    linarith only [Real.log_le_log (by norm_num) h2, Real.log_two_gt_d9]
  have hlogq_pos : ∀ i : Fin (d + 1), 0 < Real.log (q i : ℝ) := fun i => by linarith only [hlogq_gt i]
  have hlogQ_eq : ∀ i : Fin (d + 1), Real.log (Q i : ℝ) = ((padicExp p : ℕ) : ℝ) * Real.log (q i : ℝ) := fun i => by
    dsimp only [Q]; push_cast; exact Real.log_pow (q i : ℝ) (padicExp p)
  have hep_ge1 : (1 : ℝ) ≤ ((padicExp p : ℕ) : ℝ) := by exact_mod_cast padicExp_pos hp
  have hlogQ_gt : ∀ i : Fin (d + 1), (1 / 2 : ℝ) < Real.log (Q i : ℝ) := fun i => by
    rw [hlogQ_eq i]; nlinarith only [hep_ge1, hlogq_gt i]
  have hlogQ_pos : ∀ i : Fin (d + 1), 0 < Real.log (Q i : ℝ) := fun i => by linarith only [hlogQ_gt i]
  set Ω : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ)
  set Ω_Q : ℝ := ((padicExp p : ℕ) : ℝ) ^ n * Ω
  have hΩ_Q_eq : Ω_Q = ∏ i : Fin (d + 1), Real.log (Q i : ℝ) := by
    simp_rw [hlogQ_eq]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΩ_pos : 0 < Ω := Finset.prod_pos fun i _ => hlogq_pos i
  have hΩ_Q_pos : 0 < Ω_Q := by rw [hΩ_Q_eq]; exact Finset.prod_pos fun i _ => hlogQ_pos i
  have hΩ_Q_ge : ((1 / 2 : ℝ) ^ n) ≤ Ω_Q := by
    rw [hΩ_Q_eq]
    calc ((1 / 2 : ℝ) ^ n) = ∏ _i : Fin (d + 1), (1 / 2 : ℝ) := by simp [n]
      _ ≤ ∏ i : Fin (d + 1), Real.log (Q i : ℝ) :=
          Finset.prod_le_prod (fun _ _ => by norm_num) fun i _ => (hlogQ_gt i).le
  set W : ℝ := Real.log ((B : ℝ) + 2) + Real.log (Ω_Q + 2) + 4
  have hlogB_nn : 0 ≤ Real.log ((B : ℝ) + 2) := Real.log_nonneg (by
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    linarith only [hB1])
  have hlogΩ_nn : 0 ≤ Real.log (Ω_Q + 2) := Real.log_nonneg (by linarith only [hΩ_Q_pos])
  have hW_ge4 : (4 : ℝ) ≤ W := by dsimp [W]; linarith only [hlogB_nn, hlogΩ_nn]
  have hW_pos : 0 < W := by linarith only [hW_ge4]
  set C_L : ℝ := (2 : ℝ) ^ (11 * n + 16) * (n : ℝ) ^ (4 * n + 2)
  set L₀ : ℝ := Ω_Q * C_L * W ^ (n + 2)
  have hL₀_ge1 : (1 : ℝ) ≤ L₀ := by
    have h1 : (1 : ℝ) ≤ Ω_Q * (2 : ℝ) ^ n := by
      have := mul_le_mul_of_nonneg_right hΩ_Q_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [← mul_pow] at this; norm_num at this; exact this
    have hsplit : (2 : ℝ) ^ (11 * n + 16) = (2 : ℝ) ^ n * (2 : ℝ) ^ (10 * n + 16) := by
      rw [← pow_add]; congr 1; ring
    have ha : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * n + 16) := one_le_pow₀ (by norm_num)
    have hb : (1 : ℝ) ≤ (n : ℝ) ^ (4 * n + 2) := one_le_pow₀ (by linarith only [hn_r_ge2])
    have hc : (1 : ℝ) ≤ W ^ (n + 2) := one_le_pow₀ (by linarith only [hW_ge4])
    have hab : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * n + 16) * (n : ℝ) ^ (4 * n + 2) := by nlinarith only [ha, hb]
    have habc : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * n + 16) * (n : ℝ) ^ (4 * n + 2) * W ^ (n + 2) := by nlinarith only [hab, hc]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [habc] : 0 ≤ (2 : ℝ) ^ (10 * n + 16) * (n : ℝ) ^ (4 * n + 2) * W ^ (n + 2))
    dsimp only [L₀, C_L]; rw [hsplit]; linarith only [h2, habc]
  have hL₀_pos : 0 < L₀ := by linarith only [hL₀_ge1]
  let L_vec : Fin (d + 1) → ℕ := fun i => Nat.floor (L₀ / Real.log (Q i : ℝ))
  set K : ℕ := Nat.ceil (2 * (n : ℝ) * Real.log (2 * L₀ + 2)) + 2
  set Δ : ℕ := Nat.ceil (40 * (n : ℝ) * L₀) + 1
  set M₀ : ℕ := K * Δ
  set h₀ : ℕ := Nat.ceil (32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)) + 16
  set V : ℕ := Nat.ceil (padicBakerNLogExpr p q B)
  -- 기본 상계들: log(2L₀+2) ≤ 16 * n^2 * W, K ≤ 34 * n^3 * W, log(4BL₀+4) ≤ 20 * n^2 * W!
  have hlog2L₀ : Real.log (2 * L₀ + 2) ≤ 16 * (n : ℝ) ^ 2 * W := by
    have hl1 := Real.log_le_log (by linarith only [hL₀_pos]) (show 2 * L₀ + 2 ≤ 4 * L₀ by linarith only [hL₀_ge1])
    have hCL_pos : (0 : ℝ) < C_L := mul_pos (pow_pos (by norm_num) _) (pow_pos (by linarith only [hn_r_ge2]) _)
    have hWp_pos : (0 : ℝ) < W ^ (n + 2) := pow_pos hW_pos _
    have h4L₀ : Real.log (4 * L₀) = Real.log 4 + Real.log Ω_Q +
        ((11 * n + 16 : ℕ) : ℝ) * Real.log 2 + ((4 * n + 2 : ℕ) : ℝ) * Real.log (n : ℝ) +
        ((n + 2 : ℕ) : ℝ) * Real.log W := by
      dsimp only [L₀, C_L]
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos (mul_pos hΩ_Q_pos hCL_pos) hWp_pos).ne',
          Real.log_mul (mul_pos hΩ_Q_pos hCL_pos).ne' hWp_pos.ne',
          Real.log_mul hΩ_Q_pos.ne' hCL_pos.ne',
          Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' (pow_pos (by linarith only [hn_r_ge2]) _).ne',
          Real.log_pow, Real.log_pow, Real.log_pow]
      ring
    have hl4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hlΩ : Real.log Ω_Q ≤ W := by
      have := Real.log_le_log hΩ_Q_pos (by linarith : Ω_Q ≤ Ω_Q + 2)
      dsimp only [W]; linarith only [this, hlogB_nn]
    have hln : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hn_r_ge2] : (0 : ℝ) < (n : ℝ)); linarith only [this]
    have hlW : Real.log W ≤ W := by
      have := Real.log_le_sub_one_of_pos hW_pos; linarith only [this]
    have ht1 : ((11 * n + 16 : ℕ) : ℝ) * Real.log 2 ≤ 11 * (n : ℝ) + 16 := by
      have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith only [Real.log_two_lt_d9])
        (by positivity : (0 : ℝ) ≤ ((11 * n + 16 : ℕ) : ℝ))
      push_cast at this ⊢; linarith only [this]
    have ht2 : ((4 * n + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by
      push_cast; nlinarith only [hln, hn_r_ge2]
    have ht3 : ((n + 2 : ℕ) : ℝ) * Real.log W ≤ 2 * (n : ℝ) * W := by
      push_cast; nlinarith only [hlW, hn_r_ge2, hW_pos]
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
    have hn2W : (16 : ℝ) ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_ge4]
    have hn_le : (8 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 * W := by
      have h1 : (2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
      nlinarith only [h1, hW_ge4]
    have hW_le : W ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_pos]
    have hnW_le : (n : ℝ) * W ≤ (n : ℝ) ^ 2 * W := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
      exact mul_le_mul_of_nonneg_right h1 hW_pos.le
    have hn2_le : (n : ℝ) ^ 2 ≤ (1 / 4 : ℝ) * ((n : ℝ) ^ 2 * W) := by
      have := mul_le_mul_of_nonneg_left hW_ge4 (sq_nonneg (n : ℝ)); linarith only [this]
    push_cast at h4L₀ ht1 ht2 ht3
    linarith only [hl1, h4L₀, hl4, hlΩ, ht1, ht2, ht3, hn2W, hn_le, hW_le, hnW_le, hn2_le]
  have hK_ge : 2 * (n : ℝ) * Real.log (2 * L₀ + 2) ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * (n : ℝ) * Real.log (2 * L₀ + 2))
    dsimp only [K]; push_cast; linarith only [this]
  have hK_le_exp : (K : ℝ) ≤ 2 * (n : ℝ) * Real.log (2 * L₀ + 2) + 3 := by
    have hnn : 0 ≤ 2 * (n : ℝ) * Real.log (2 * L₀ + 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hL₀_ge1]))
    have := Nat.ceil_lt_add_one hnn
    dsimp only [K]; push_cast; linarith only [this]
  have hK_le : (K : ℝ) ≤ 34 * (n : ℝ) ^ 3 * W := by
    have h1 := mul_le_mul_of_nonneg_left hlog2L₀ (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hn3W : (32 : ℝ) ≤ (n : ℝ) ^ 3 * W := by
      have h2 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn_r_ge2 3
      nlinarith only [h2, hW_ge4]
    linarith only [hK_le_exp, h1, hn3W]
  have hlog4BL₀ : Real.log (4 * (B : ℝ) * L₀ + 4) ≤ 20 * (n : ℝ) ^ 2 * W := by
    have hle : 4 * (B : ℝ) * L₀ + 4 ≤ ((B : ℝ) + 2) * (2 * (2 * L₀ + 2)) := by
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith only [hB1, hL₀_ge1]
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at hl
    have hl2 : Real.log (2 : ℝ) ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have hlB : Real.log ((B : ℝ) + 2) ≤ W := by dsimp [W]; linarith only [hlogΩ_nn]
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_r_ge2]
    have hn2W : (16 : ℝ) ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_ge4]
    have hW_le : W ≤ (n : ℝ) ^ 2 * W := by nlinarith only [hn2, hW_pos]
    linarith only [hl, hl2, hlB, hlog2L₀, hn2W, hW_le]
  have hΔ_ge : 40 * (n : ℝ) * L₀ ≤ (Δ : ℝ) := by
    have := Nat.le_ceil (40 * (n : ℝ) * L₀)
    dsimp only [Δ]; push_cast; linarith only [this]
  have hΔ_le : (Δ : ℝ) ≤ 42 * (n : ℝ) * L₀ := by
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * (n : ℝ) * L₀)
    have h2 : (2 : ℝ) ≤ (n : ℝ) * L₀ := by nlinarith only [hn_r_ge2, hL₀_ge1]
    dsimp only [Δ]; push_cast; linarith only [h1, h2]
  have hh₀_ge : 32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) ≤ (h₀ : ℝ) := by
    have := Nat.le_ceil (32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))
    dsimp only [h₀]; push_cast; linarith only [this]
  have hh₀_le : (h₀ : ℝ) ≤ 34 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) + 17 := by
    have hlog4_nn : 0 ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ (B : ℝ) * L₀ := by positivity
      linarith only [this])
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4))
    have hKlog_nn : 0 ≤ (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4) := by positivity
    dsimp only [h₀]; push_cast; linarith only [h1, hKlog_nn]
  -- L_vec 성질들
  have hL_sum_le : ∀ i : Fin (d + 1), (L_vec i : ℝ) * Real.log (Q i : ℝ) ≤ L₀ := fun i =>
    (le_div_iff₀ (hlogQ_pos i)).mp (Nat.floor_le (div_nonneg hL₀_pos.le (hlogQ_pos i).le))
  have hL_le_2L₀ : ∀ i : Fin (d + 1), (L_vec i : ℝ) ≤ 2 * L₀ := fun i => by
    have h1 := hL_sum_le i
    nlinarith only [h1, hlogQ_gt i, Nat.cast_nonneg (α := ℝ) (L_vec i)]
  set N_r : ℝ := ((∏ i : Fin (d + 1), (L_vec i + 1) : ℕ) : ℝ)
  have hN_pos : 0 < N_r := by
    have : 0 < ∏ i : Fin (d + 1), (L_vec i + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
    dsimp only [N_r]; exact_mod_cast this
  have hN_le : N_r ≤ (2 * L₀ + 1) ^ n := by
    dsimp only [N_r]; push_cast
    calc ∏ i : Fin (d + 1), ((L_vec i : ℝ) + 1)
        ≤ ∏ _i : Fin (d + 1), (2 * L₀ + 1) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by linarith only [hL_le_2L₀ i]
      _ = (2 * L₀ + 1) ^ n := by simp [n]
  have hlogN_le : Real.log N_r ≤ (n : ℝ) * Real.log (2 * L₀ + 2) := by
    have hpow : (2 * L₀ + 1) ^ n ≤ (2 * L₀ + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h1 := Real.log_le_log hN_pos (le_trans hN_le hpow)
    rw [Real.log_pow] at h1; exact h1
  -- 2^K * h₀ ≥ N!
  have h2K_ge_N : (∏ i : Fin (d + 1), (L_vec i + 1)) ≤ 2 ^ K * h₀ := by
    suffices hreal : N_r ≤ ((2 ^ K * h₀ : ℕ) : ℝ) by dsimp only [N_r] at hreal; exact_mod_cast hreal
    have h2K_lb : (2 * L₀ + 2) ^ n ≤ (2 : ℝ) ^ K := by
      have h1 : (n : ℝ) * Real.log (2 * L₀ + 2) ≤ (K : ℝ) * Real.log 2 := by
        have hnn : 0 ≤ (n : ℝ) * Real.log (2 * L₀ + 2) :=
          mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hL₀_ge1]))
        have hlt2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        nlinarith only [hK_ge, hnn, hlt2]
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hL₀_pos]),
          Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
      exact h2
    have hpow : (2 * L₀ + 1) ^ n ≤ (2 * L₀ + 2) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hh₀1 : (1 : ℝ) ≤ (h₀ : ℝ) := by
      dsimp only [h₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (32 * (K : ℝ) * Real.log (4 * (B : ℝ) * L₀ + 4)))]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hh₀1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K)
    linarith only [hN_le, hpow, h2K_lb, hmul]
  -- Siegel 부등식: 2 * (h₀ * (M₀ + 1)^d) ≤ ∏ (L_vec i + 1)!
  have hsiegel : 2 * (h₀ * (M₀ + 1) ^ d) ≤ ∏ i : Fin (d + 1), (L_vec i + 1) := by
    suffices hreal : ((2 * (h₀ * (M₀ + 1) ^ d) : ℕ) : ℝ) ≤ N_r by dsimp only [N_r] at hreal; exact_mod_cast hreal
    have hprod_lb : L₀ ^ n / Ω_Q ≤ N_r := by
      rw [div_le_iff₀ hΩ_Q_pos]
      dsimp only [N_r]; push_cast
      rw [hΩ_Q_eq, ← Finset.prod_mul_distrib]
      calc L₀ ^ n = ∏ _i : Fin (d + 1), L₀ := by simp [n]
        _ ≤ ∏ i : Fin (d + 1), ((L_vec i : ℝ) + 1) * Real.log (Q i : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => hL₀_pos.le) fun i _ => ?_
            exact ((div_lt_iff₀ (hlogQ_pos i)).mp (Nat.lt_floor_add_one (L₀ / Real.log (Q i : ℝ)))).le
    -- M₀ + 1 ≤ 2^11 * n^4 * W * L₀, 2 * h₀ ≤ 2^16 * n^5 * W^2!
    have hM₀_W : (M₀ : ℝ) + 1 ≤ (2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W * L₀ := by
      have hm := mul_le_mul hK_le hΔ_le (by positivity) (by positivity)
      have hM_cast : (M₀ : ℝ) = (K : ℝ) * (Δ : ℝ) := by dsimp [M₀]; push_cast; ring
      have hbase : (1 : ℝ) ≤ (n : ℝ) ^ 4 * W * L₀ := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hn_r_ge2])
        have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 4 * W := by nlinarith only [h1, hW_ge4]
        nlinarith only [h12, hL₀_ge1]
      have heq : 34 * (n : ℝ) ^ 3 * W * (42 * (n : ℝ) * L₀) = 1428 * ((n : ℝ) ^ 4 * W * L₀) := by ring
      have hc : (1428 + 1 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by norm_num
      rw [hM_cast]; nlinarith only [hm, heq, hbase, hc]
    have h2h₀_W : 2 * (h₀ : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 := by
      have hlog4_nn : 0 ≤ Real.log (4 * (B : ℝ) * L₀ + 4) := Real.log_nonneg (by
        have : (0 : ℝ) ≤ (B : ℝ) * L₀ := by positivity
        linarith only [this])
      have hm := mul_le_mul hK_le hlog4BL₀ hlog4_nn (by positivity)
      have h1 : (h₀ : ℝ) ≤ 34 * ((34 * (n : ℝ) ^ 3 * W) * (20 * (n : ℝ) ^ 2 * W)) + 17 := by
        linarith only [hh₀_le, hm]
      have hbase : (1 : ℝ) ≤ (n : ℝ) ^ 5 * W ^ 2 := by
        have h1' : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith only [hn_r_ge2])
        have h2' : (1 : ℝ) ≤ W ^ 2 := one_le_pow₀ (by linarith only [hW_ge4])
        nlinarith only [h1', h2']
      have heq : 2 * (34 * ((34 * (n : ℝ) ^ 3 * W) * (20 * (n : ℝ) ^ 2 * W))) =
          46240 * ((n : ℝ) ^ 5 * W ^ 2) := by ring
      have hc : (46240 + 34 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) := by norm_num
      nlinarith only [h1, heq, hbase, hc]
    have hrhs_le : ((2 * (h₀ * (M₀ + 1) ^ d) : ℕ) : ℝ) ≤ L₀ ^ n / Ω_Q := by
      rw [le_div_iff₀ hΩ_Q_pos]; push_cast
      have hpow_M : ((M₀ : ℝ) + 1) ^ d ≤ ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W) ^ d * L₀ ^ d := by
        calc ((M₀ : ℝ) + 1) ^ d ≤ ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W * L₀) ^ d :=
              pow_le_pow_left₀ (by positivity) hM₀_W d
          _ = _ := mul_pow _ _ d
      have hprod_le : 2 * (h₀ : ℝ) * ((M₀ : ℝ) + 1) ^ d * Ω_Q ≤
          ((2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 * ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W) ^ d) * Ω_Q * L₀ ^ d := by
        have h1 := mul_le_mul h2h₀_W hpow_M (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 hΩ_Q_pos.le
        linarith only [h2]
      have hcoeff_cmp : (2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 * ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W) ^ d ≤
          C_L * W ^ (n + 2) := by
        have hrew : (2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 * ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W) ^ d =
            (2 : ℝ) ^ (16 + 11 * d) * (n : ℝ) ^ (5 + 4 * d) * W ^ (2 + d) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h1 : (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (11 * d) = (2 : ℝ) ^ (16 + 11 * d) := (pow_add 2 _ _).symm
          have h2 : (n : ℝ) ^ 5 * (n : ℝ) ^ (4 * d) = (n : ℝ) ^ (5 + 4 * d) := (pow_add (n : ℝ) _ _).symm
          have h3 : W ^ 2 * W ^ d = W ^ (2 + d) := (pow_add W _ _).symm
          calc _ = ((2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (11 * d)) *
                   ((n : ℝ) ^ 5 * (n : ℝ) ^ (4 * d)) * (W ^ 2 * W ^ d) := by ring
            _ = _ := by rw [h1, h2, h3]
        rw [hrew]; dsimp only [C_L]
        have he1 : 16 + 11 * d ≤ 11 * n + 16 := by dsimp [n]; omega
        have he2 : 5 + 4 * d ≤ 4 * n + 2 := by dsimp [n]; omega
        have he3 : 2 + d ≤ n + 2 := by dsimp [n]; omega
        have hp1 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he1
        have hp2 := pow_le_pow_right₀ (show (1 : ℝ) ≤ (n : ℝ) by linarith only [hn_r_ge2]) he2
        have hp3 := pow_le_pow_right₀ (show (1 : ℝ) ≤ W by linarith only [hW_ge4]) he3
        exact mul_le_mul (mul_le_mul hp1 hp2 (by positivity) (by positivity)) hp3 (by positivity) (by positivity)
      have hfin : ((2 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ 5 * W ^ 2 * ((2 : ℝ) ^ (11 : ℕ) * (n : ℝ) ^ 4 * W) ^ d) *
          Ω_Q * L₀ ^ d ≤ L₀ ^ n := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff_cmp (by positivity : 0 ≤ Ω_Q * L₀ ^ d)
        have hLn : L₀ ^ n = (C_L * W ^ (n + 2)) * (Ω_Q * L₀ ^ d) := by
          dsimp only [n, L₀]; rw [pow_succ']; ring
        linarith only [h1, hLn]
      linarith only [hprod_le, hfin]
    exact le_trans hrhs_le hprod_lb
  have hK_pos : 1 ≤ K := Nat.le_trans (by norm_num : 1 ≤ 2) (Nat.le_add_left 2 _)
  have hΔ_pos : 1 ≤ Δ := Nat.succ_pos _
  have hh₀_ge16 : 16 ≤ h₀ := Nat.le_add_left 16 _
  have hL₀_eq : L₀ = Ω_Q * ((2 : ℝ) ^ (11 * n + 16) * (n : ℝ) ^ (4 * n + 2)) * W ^ (n + 2) := rfl
  have hV_ge_expr : (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
      Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6) - 1 ≤ (V : ℝ) := by
    have h1 : padicBakerNLogExpr p q B ≤ (V : ℝ) := Nat.le_ceil (padicBakerNLogExpr p q B)
    have heq : padicBakerNLogExpr p q B =
        (2 : ℝ) ^ (22 * n * n + 80 * n) * (n : ℝ) ^ (8 * n * n + 14 * n) *
          Ω_Q ^ (2 * n + 1) * W ^ (2 * n * n + 5 * n + 6) := rfl
    rw [heq] at h1
    linarith only [h1]
  have ⟨hV_ge, harch_lt⟩ := mkPadicBakerNLogParams_ineqs n B K Δ h₀ M₀ V p Ω_Q W L₀ N_r
    hn_ge2 hB hp.two_le hΩ_Q_pos hW_ge4 hL₀_ge1 hL₀_eq hK_pos hK_ge hK_le_exp hK_le hlog4BL₀
    hΔ_pos hΔ_ge hΔ_le hh₀_ge16 hh₀_ge hh₀_le rfl hN_pos hlogN_le hV_ge_expr
  have hV_le : (V : ℝ) ≤ padicBakerNLogExpr p q B + 1 :=
    ceil_padicBakerNLogExpr_le hp hprime B
  exact ⟨{
    L₀ := L₀
    L_vec := L_vec
    K := K
    Δ := Δ
    h₀ := h₀
    M₀ := M₀
    V := V
    hL₀_ge1 := hL₀_ge1
    hK_pos := hK_pos
    hΔ_pos := hΔ_pos
    hh₀_ge16 := hh₀_ge16
    hM₀_eq := rfl
    hL_sum_le := hL_sum_le
    hL_le_2L₀ := hL_le_2L₀
    h2K_ge_N := h2K_ge_N
    hsiegel := hsiegel
    hV_ge := hV_ge
    harch_lt := harch_lt
  }, hV_le⟩

/-- **초등 LTE 환원 보조정리**:
임의의 소수 `p ≥ 2`, `r : ℕ`, 서로 다른 `p`와 서로소인 자연수 `X ≠ Y`에 대해:
`padicValInt p ((X : ℤ)^(p^r) - (Y : ℤ)^(p^r)) ≤ padicValInt p ((X : ℤ)^(padicExp p) - (Y : ℤ)^(padicExp p)) + r`! -/
private lemma padicValInt_pow_prime_pow_sub_le {p : ℕ} [Fact p.Prime]
    {X Y : ℕ} (hX : ¬ p ∣ X) (hY : ¬ p ∣ Y) (hne : X ≠ Y) :
    ∀ r : ℕ,
      padicValInt p ((X : ℤ) ^ (p ^ r) - (Y : ℤ) ^ (p ^ r)) ≤
        padicValInt p ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)) + r := by
  have hp : p.Prime := Fact.out
  have hXe_ne : (X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p) ≠ 0 := by
    intro h0
    have heq : (X : ℕ) ^ (padicExp p) = (Y : ℕ) ^ (padicExp p) := by
      have : ((X ^ padicExp p : ℕ) : ℤ) = ((Y ^ padicExp p : ℕ) : ℤ) := by
        push_cast; linarith only [h0]
      exact_mod_cast this
    exact hne (Nat.pow_left_injective (Nat.ne_of_gt (padicExp_pos hp)) heq)
  intro r
  induction r with
  | zero =>
    simp only [pow_zero, pow_one, add_zero]
    have hdvd : ((X : ℤ) - (Y : ℤ)) ∣ ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)) :=
      sub_dvd_pow_sub_pow (X : ℤ) (Y : ℤ) (padicExp p)
    have hnat : ((X : ℤ) - (Y : ℤ)).natAbs ∣ ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd
    rw [padicValInt, padicValInt]
    exact mult_le_of_dvd (Int.natAbs_ne_zero.mpr hXe_ne) hnat
  | succ r ih =>
    set A : ℕ := X ^ (p ^ r)
    set B_n : ℕ := Y ^ (p ^ r)
    have hA_ndvd : ¬ p ∣ A := fun h => hX (hp.dvd_of_dvd_pow h)
    have hB_ndvd : ¬ p ∣ B_n := fun h => hY (hp.dvd_of_dvd_pow h)
    have hAB_ne : (A : ℤ) - (B_n : ℤ) ≠ 0 := by
      intro h0
      have heq : A = B_n := by exact_mod_cast sub_eq_zero.mp h0
      exact hne (Nat.pow_left_injective (pow_pos hp.pos r).ne' heq)
    have hAp_eq : (X : ℤ) ^ (p ^ (r + 1)) - (Y : ℤ) ^ (p ^ (r + 1)) =
        ((A : ℤ) - (B_n : ℤ)) * ∑ j ∈ Finset.range p, (A : ℤ) ^ j * (B_n : ℤ) ^ (p - 1 - j) := by
      have h1 : (X : ℤ) ^ (p ^ (r + 1)) = (A : ℤ) ^ p := by
        dsimp only [A]; rw [pow_succ, pow_mul]; push_cast; rfl
      have h2 : (Y : ℤ) ^ (p ^ (r + 1)) = (B_n : ℤ) ^ p := by
        dsimp only [B_n]; rw [pow_succ, pow_mul]; push_cast; rfl
      rw [h1, h2]
      have := geom_sum₂_mul (A : ℤ) (B_n : ℤ) p
      linarith only [this]
    -- 1) p = 2 인 경우 분기!
    by_cases hp2 : p = 2
    · subst hp2
      by_cases hr0 : r = 0
      · subst hr0
        -- X^2 - Y^2 ∣ X^4 - Y^4 = X^(padicExp 2) - Y^(padicExp 2)!
        have hdvd : ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2) ∣ ((X : ℤ) ^ (padicExp 2) - (Y : ℤ) ^ (padicExp 2)) := by
          refine ⟨(X : ℤ) ^ 2 + (Y : ℤ) ^ 2, ?_⟩
          simp [padicExp]; ring
        have hnat : ((X : ℤ) ^ 2 - (Y : ℤ) ^ 2).natAbs ∣
            ((X : ℤ) ^ (padicExp 2) - (Y : ℤ) ^ (padicExp 2)).natAbs :=
          Int.natAbs_dvd_natAbs.mpr hdvd
        have hle := mult_le_of_dvd (p := 2) (Int.natAbs_ne_zero.mpr hXe_ne) hnat
        simp only [padicValInt, pow_one, zero_add] at hle ⊢
        omega
      · -- r ≥ 1: A = (X^(2^(r-1)))^2 ≡ 1 (mod 4), B_n ≡ 1 (mod 4) ⇒ A + B_n ≡ 2 (mod 4) ⇒ v_2(A + B_n) ≤ 1!
        have hr1 : 1 ≤ r := by omega
        have hA_odd : A % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
          · exact absurd (Nat.dvd_of_mod_eq_zero h0) hA_ndvd
          · exact h1
        have hB_odd : B_n % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one B_n with h0 | h1
          · exact absurd (Nat.dvd_of_mod_eq_zero h0) hB_ndvd
          · exact h1
        have hA_mod4 : A % 4 = 1 := by
          have hsq : A = (X ^ (2 ^ (r - 1))) ^ 2 := by
            dsimp only [A]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr1]
          set u := X ^ (2 ^ (r - 1))
          have hu_odd : u % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
            · exact absurd (by rw [hsq]; exact dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by norm_num)) hA_ndvd
            · exact h1
          have hu_eq : u = 2 * (u / 2) + 1 := by omega
          rw [hsq, hu_eq]; ring_nf; omega
        have hB_mod4 : B_n % 4 = 1 := by
          have hsq : B_n = (Y ^ (2 ^ (r - 1))) ^ 2 := by
            dsimp only [B_n]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr1]
          set u := Y ^ (2 ^ (r - 1))
          have hu_odd : u % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
            · exact absurd (by rw [hsq]; exact dvd_pow (Nat.dvd_of_mod_eq_zero h0) (by norm_num)) hB_ndvd
            · exact h1
          have hu_eq : u = 2 * (u / 2) + 1 := by omega
          rw [hsq, hu_eq]; ring_nf; omega
        have hsum_val : padicValInt 2 ((A : ℤ) + (B_n : ℤ)) ≤ 1 := by
          rw [padicValInt]
          have hpos : 0 < A + B_n := by omega
          have hnot4 : ¬ (2 ^ 2 ∣ (A + B_n)) := by omega
          have hlt : padicValNat 2 (A + B_n) < 2 := by
            by_contra hge
            have h2 : 2 ≤ padicValNat 2 (A + B_n) := by omega
            exact hnot4 (dvd_trans (pow_dvd_pow 2 h2) (sun_pow_padicValNat_dvd 2 (A + B_n)))
          have hcast : ((A : ℤ) + (B_n : ℤ)).natAbs = A + B_n := by exact_mod_cast Int.natAbs_natCast (A + B_n)
          rw [hcast]; omega
        have hAp2 : (X : ℤ) ^ (2 ^ (r + 1)) - (Y : ℤ) ^ (2 ^ (r + 1)) =
            ((A : ℤ) - (B_n : ℤ)) * ((A : ℤ) + (B_n : ℤ)) := by
          rw [hAp_eq, Finset.sum_range_succ, Finset.sum_range_one]; ring
        have hAB_pos : (A : ℤ) + (B_n : ℤ) ≠ 0 := by omega
        rw [hAp2, padicValInt.mul hAB_ne hAB_pos]
        have hAB_eq : (A : ℤ) - (B_n : ℤ) = (X : ℤ) ^ (2 ^ r) - (Y : ℤ) ^ (2 ^ r) := by
          dsimp only [A, B_n]; push_cast; rfl
        rw [hAB_eq]; omega
    · -- 2) p ≥ 3 (홀수 소수)
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_odd : Odd p := hp.odd_of_ne_two hp2
      set S_sum : ℤ := ∑ j ∈ Finset.range p, (A : ℤ) ^ j * (B_n : ℤ) ^ (p - 1 - j)
      have hS_ne : S_sum ≠ 0 := by
        intro h0
        have hprod0 : (X : ℤ) ^ (p ^ (r + 1)) - (Y : ℤ) ^ (p ^ (r + 1)) = 0 := by
          rw [hAp_eq, h0, mul_zero]
        have heq : X ^ (p ^ (r + 1)) = Y ^ (p ^ (r + 1)) := by
          have : ((X ^ (p ^ (r + 1)) : ℕ) : ℤ) = ((Y ^ (p ^ (r + 1)) : ℕ) : ℤ) := by
            push_cast; linarith only [hprod0]
          exact_mod_cast this
        exact hne (Nat.pow_left_injective (pow_pos hp.pos _).ne' heq)
      by_cases hdvd_AB : (p : ℤ) ∣ ((A : ℤ) - (B_n : ℤ))
      · -- p ∣ A - B_n ⇒ S_sum ≡ p * B_n^(p-1) (mod p^2) ⇒ p^2 ∤ S_sum ⇒ padicValInt p S_sum ≤ 1!
        have hS_not_p2 : ¬ ((p : ℤ) ^ 2 ∣ S_sum) := by
          rcases hdvd_AB with ⟨k, hk⟩
          have hA_eq : (A : ℤ) = (B_n : ℤ) + (p : ℤ) * k := by linarith only [hk]
          -- 각 j < p 에 대해 A^j ≡ B_n^j + j * p * k * B_n^(j-1) (mod p^2)!
          have hterm_mod : ∀ j ∈ Finset.range p,
              ((p : ℤ) ^ 2) ∣ ((A : ℤ) ^ j * (B_n : ℤ) ^ (p - 1 - j) -
                ((B_n : ℤ) ^ (p - 1) + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (p - 2))) := by
            intro j hj
            have hjp : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
            -- (B_n + p*k)^j = ∑_{t=0}^j C(j,t) * (p*k)^t * B_n^(j-t): t ≥ 2 항은 p^2 의 배수!
            have hbin : ((p : ℤ) ^ 2) ∣
                ((B_n : ℤ) + (p : ℤ) * k) ^ j -
                  ((B_n : ℤ) ^ j + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (j - 1)) := by
              by_cases hj0 : j = 0
              · subst hj0; simp
              · have hsp : Finset.range (j + 1) = insert 0 (insert 1 (Finset.Ico 2 (j + 1))) := by
                  ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
                rw [add_comm ((B_n : ℤ)) ((p : ℤ) * k), add_pow]
                rw [show Finset.range (j + 1) = insert 0 (insert 1 (Finset.Ico 2 (j + 1))) from hsp]
                rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
                simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
                  pow_one, Nat.choose_one_right]
                have hrew : (B_n : ℤ) ^ j + ((p : ℤ) * k * (B_n : ℤ) ^ (j - 1) * (j : ℤ) +
                    ∑ m ∈ Finset.Ico 2 (j + 1), ((p : ℤ) * k) ^ m * (B_n : ℤ) ^ (j - m) * (j.choose m : ℤ)) -
                    ((B_n : ℤ) ^ j + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (j - 1)) =
                    ∑ m ∈ Finset.Ico 2 (j + 1), ((p : ℤ) * k) ^ m * (B_n : ℤ) ^ (j - m) * (j.choose m : ℤ) := by
                  ring
                rw [hrew]
                refine Finset.dvd_sum fun m hm => ?_
                have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
                rw [mul_pow]
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hm2) _) _) _
            rw [hA_eq]
            have hmul := dvd_mul_of_dvd_left hbin ((B_n : ℤ) ^ (p - 1 - j))
            have hrew : (((B_n : ℤ) + (p : ℤ) * k) ^ j -
                ((B_n : ℤ) ^ j + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (j - 1))) * (B_n : ℤ) ^ (p - 1 - j) =
                ((B_n : ℤ) + (p : ℤ) * k) ^ j * (B_n : ℤ) ^ (p - 1 - j) -
                ((B_n : ℤ) ^ (p - 1) + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (p - 2)) := by
              by_cases hj0 : j = 0
              · subst hj0; simp
              · have h1 : (B_n : ℤ) ^ j * (B_n : ℤ) ^ (p - 1 - j) = (B_n : ℤ) ^ (p - 1) := by
                  rw [← pow_add, Nat.add_sub_cancel' hjp]
                have h2 : (B_n : ℤ) ^ (j - 1) * (B_n : ℤ) ^ (p - 1 - j) = (B_n : ℤ) ^ (p - 2) := by
                  rw [← pow_add]; congr 1; omega
                calc _ = ((B_n : ℤ) + (p : ℤ) * k) ^ j * (B_n : ℤ) ^ (p - 1 - j) -
                         ((B_n : ℤ) ^ j * (B_n : ℤ) ^ (p - 1 - j) +
                          (j : ℤ) * (p : ℤ) * k * ((B_n : ℤ) ^ (j - 1) * (B_n : ℤ) ^ (p - 1 - j))) := by ring
                  _ = _ := by rw [h1, h2]
            rwa [hrew] at hmul
          have hsum_dvd : ((p : ℤ) ^ 2) ∣
              (S_sum - ∑ j ∈ Finset.range p, ((B_n : ℤ) ^ (p - 1) + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (p - 2))) := by
            dsimp only [S_sum]
            rw [← Finset.sum_sub_distrib]
            exact Finset.dvd_sum hterm_mod
          -- ∑_{j < p} (B_n^(p-1) + j*p*k*B_n^(p-2)) = p*B_n^(p-1) + ((p*(p-1))/2)*p*k*B_n^(p-2) ≡ p*B_n^(p-1) (mod p^2)!
          have hsum_j : ∑ j ∈ Finset.range p, (j : ℤ) = (p : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) := by
            have hnat := Finset.sum_range_id p
            have heven : 2 * ((p - 1) / 2) = p - 1 := by
              rcases hp_odd with ⟨m, hm⟩; omega
            have h2 : 2 * (∑ j ∈ Finset.range p, j) = p * (p - 1) := by
              rw [hnat, Nat.mul_div_cancel']
              rcases hp_odd with ⟨m, hm⟩
              exact ⟨p * m, by
                have hpm : p - 1 = 2 * m := by omega
                rw [hpm]; ring⟩
            have h3 : ∑ j ∈ Finset.range p, j = p * ((p - 1) / 2) := by
              have hmul2 : 2 * (∑ j ∈ Finset.range p, j) = 2 * (p * ((p - 1) / 2)) := by
                rw [h2]
                calc p * (p - 1) = p * (2 * ((p - 1) / 2)) := by rw [heven]
                  _ = 2 * (p * ((p - 1) / 2)) := by ring
              exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul2
            have hcast : ((∑ j ∈ Finset.range p, j : ℕ) : ℤ) = ((p * ((p - 1) / 2) : ℕ) : ℤ) :=
              congrArg Nat.cast h3
            push_cast at hcast; exact hcast
          have hrhs_eval : ∑ j ∈ Finset.range p, ((B_n : ℤ) ^ (p - 1) + (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (p - 2)) =
              (p : ℤ) * (B_n : ℤ) ^ (p - 1) +
                (p : ℤ) ^ 2 * ((((p - 1) / 2 : ℕ) : ℤ) * k * (B_n : ℤ) ^ (p - 2)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hpull : ∑ j ∈ Finset.range p, (j : ℤ) * (p : ℤ) * k * (B_n : ℤ) ^ (p - 2) =
                (∑ j ∈ Finset.range p, (j : ℤ)) * ((p : ℤ) * k * (B_n : ℤ) ^ (p - 2)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hpull, hsum_j]; ring
          rw [hrhs_eval] at hsum_dvd
          intro hp2_S
          have hp2_term : ((p : ℤ) ^ 2) ∣ ((p : ℤ) * (B_n : ℤ) ^ (p - 1)) := by
            have h1 := dvd_sub hp2_S hsum_dvd
            have h2 : S_sum - (S_sum - ((p : ℤ) * (B_n : ℤ) ^ (p - 1) +
                (p : ℤ) ^ 2 * ((((p - 1) / 2 : ℕ) : ℤ) * k * (B_n : ℤ) ^ (p - 2)))) =
                (p : ℤ) * (B_n : ℤ) ^ (p - 1) +
                (p : ℤ) ^ 2 * ((((p - 1) / 2 : ℕ) : ℤ) * k * (B_n : ℤ) ^ (p - 2)) := by ring
            rw [h2] at h1
            exact (dvd_add_left (dvd_mul_right ((p : ℤ) ^ 2) _)).mp h1
          have hp_B : (p : ℤ) ∣ ((B_n : ℤ) ^ (p - 1)) := by
            rcases hp2_term with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have : (p : ℤ) * (B_n : ℤ) ^ (p - 1) = (p : ℤ) * ((p : ℤ) * c) := by linarith only [hc]
            exact mul_left_cancel₀ hp_ne this
          have hnat_B : p ∣ B_n ^ (p - 1) := by exact_mod_cast hp_B
          exact hB_ndvd (hp.dvd_of_dvd_pow hnat_B)
        have hS_val : padicValInt p S_sum ≤ 1 := by
          rw [padicValInt]
          by_contra hge
          have h2 : 2 ≤ padicValNat p S_sum.natAbs := by omega
          have hdvd_nat : p ^ 2 ∣ S_sum.natAbs := dvd_trans (pow_dvd_pow p h2) (sun_pow_padicValNat_dvd p S_sum.natAbs)
          have hdvd_int : ((p : ℤ) ^ 2) ∣ S_sum := Int.dvd_natAbs.mp (by exact_mod_cast hdvd_nat)
          exact hS_not_p2 hdvd_int
        rw [hAp_eq, padicValInt.mul hAB_ne hS_ne]
        have hAB_eq : (A : ℤ) - (B_n : ℤ) = (X : ℤ) ^ (p ^ r) - (Y : ℤ) ^ (p ^ r) := by
          dsimp only [A, B_n]; push_cast; rfl
        rw [hAB_eq]; omega
      · -- p ∤ A - B_n ⇒ p ∤ A^p - B_n^p (Fermat 소정리!) ⇒ padicValInt p (A^p - B_n^p) = 0!
        have hndvd_Ap : ¬ ((p : ℤ) ∣ ((X : ℤ) ^ (p ^ (r + 1)) - (Y : ℤ) ^ (p ^ (r + 1)))) := by
          intro hdvd_p
          have h1 : (X : ℤ) ^ (p ^ (r + 1)) = (A : ℤ) ^ p := by
            dsimp only [A]; rw [pow_succ, pow_mul]; push_cast; rfl
          have h2 : (Y : ℤ) ^ (p ^ (r + 1)) = (B_n : ℤ) ^ p := by
            dsimp only [B_n]; rw [pow_succ, pow_mul]; push_cast; rfl
          rw [h1, h2] at hdvd_p
          have hfltA : ((p : ℤ) ∣ ((A : ℤ) ^ p - (A : ℤ))) := by
            have := ZMod.pow_card (A : ZMod p)
            have h0 : (((A : ℤ) ^ p - (A : ℤ) : ℤ) : ZMod p) = 0 := by
              push_cast; rw [this, sub_self]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
          have hfltB : ((p : ℤ) ∣ ((B_n : ℤ) ^ p - (B_n : ℤ))) := by
            have := ZMod.pow_card (B_n : ZMod p)
            have h0 : (((B_n : ℤ) ^ p - (B_n : ℤ) : ℤ) : ZMod p) = 0 := by
              push_cast; rw [this, sub_self]
            exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
          have hcomb : (A : ℤ) - (B_n : ℤ) =
              ((A : ℤ) ^ p - (B_n : ℤ) ^ p) - ((A : ℤ) ^ p - (A : ℤ)) + ((B_n : ℤ) ^ p - (B_n : ℤ)) := by ring
          exact hdvd_AB (hcomb ▸ dvd_add (dvd_sub hdvd_p hfltA) hfltB)
        have hval0 : padicValInt p ((X : ℤ) ^ (p ^ (r + 1)) - (Y : ℤ) ^ (p ^ (r + 1))) = 0 := by
          rw [padicValInt]
          apply mult_eq_zero_of_not_dvd
          intro h; exact hndvd_Ap (Int.dvd_natAbs.mp (by exact_mod_cast h))
        omega

/-- **정리 26.7 (임의 차원 $n \ge 2$ 무조건부 $p$-진 Baker 정리)**:
임의의 $n \ge 2$, 임의의 소수 $p \ge 2$, $p$로 나누어지지 않는 쌍마다 서로 다른 소수
$q : \mathrm{Fin}\, n \to \mathbb{N}$, 임의의 지수 벡터 $u, v : \mathrm{Fin}\, n \to \mathbb{N}$
($\forall i,\, u_i \le B \wedge v_i \le B$, $1 \le B$, $\prod q_i^{u_i} \neq \prod q_i^{v_i}$)에 대해:
$$v_p\!\left(\prod_{i=0}^{n-1} q_i^{u_i} - \prod_{i=0}^{n-1} q_i^{v_i}\right)
  \le \mathrm{padicBakerNLogExpr}\, p\, q\, B + \log_2(B + 2) + 2!$$ -/
theorem padic_n_log_baker {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (u i)) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) : ℝ) ≤
      padicBakerNLogExpr p q B + 2 * Real.log ((B : ℝ) + 2) + 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    -- 1) 공통 인수 ∏ q_i^{min(u_i, v_i)} 약분 (p ∤ q_i 이므로 v_p 불변!)
    let u' : Fin (d + 1) → ℕ := fun i => u i - min (u i) (v i)
    let v' : Fin (d + 1) → ℕ := fun i => v i - min (u i) (v i)
    let g_fac : ℕ := ∏ i : Fin (d + 1), q i ^ (min (u i) (v i))
    have hg_ndvd : ¬ p ∣ g_fac := by
      dsimp only [g_fac]
      intro hdvd
      rw [prime_dvd_finset_prod_iff hp] at hdvd
      rcases hdvd with ⟨i, _, hi⟩
      exact hndvd i (hp.dvd_of_dvd_pow hi)
    have hfact_eq : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) =
        (g_fac : ℤ) * ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i)) := by
      dsimp only [g_fac, u', v']
      rw [mul_sub, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
      · push_cast; rw [← pow_add, Nat.add_sub_cancel' (min_le_left _ _)]
      · push_cast; rw [← pow_add, Nat.add_sub_cancel' (min_le_right _ _)]
    have hdiff'_ne : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i) ≠ 0 := by
      intro h0
      have h1 : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) = 0 := by
        rw [hfact_eq, h0, mul_zero]
      have h2 : ((∏ i : Fin (d + 1), q i ^ (u i) : ℕ) : ℤ) = ((∏ i : Fin (d + 1), q i ^ (v i) : ℕ) : ℤ) := by
        push_cast; linarith only [h1]
      exact hne (by exact_mod_cast h2)
    have hval_eq : padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) =
        padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i)) := by
      rw [hfact_eq, padicValInt.mul (Nat.cast_ne_zero.mpr (fun h => hg_ndvd (by rw [h]; exact dvd_zero p))) hdiff'_ne]
      have hvg0 : padicValInt p (g_fac : ℤ) = 0 := by
        rw [padicValInt, Int.natAbs_natCast]
        exact mult_eq_zero_of_not_dvd hg_ndvd
      rw [hvg0, zero_add]
    rw [hval_eq]
    -- 2) ∃ i₀, u' i₀ ≠ v' i₀ 이므로 최대공약수 p^r 를 추출해 ¬ p ∣ (u'' i₀ - v'' i₀) 만들기!
    have hex_ne : ∃ i : Fin (d + 1), u' i ≠ v' i := by
      by_contra hall; push Not at hall
      exact hdiff'_ne (by simp [hall])
    -- 모든 좌표 i 에 대해 u' i 와 v' i 중 적어도 하나는 0 이므로, 비영 좌표 중 p-진 평가가 최소인 i₀ 선택!
    let nzSet : Finset (Fin (d + 1)) := Finset.univ.filter fun i => u' i + v' i ≠ 0
    have hnz_ne : nzSet.Nonempty := by
      rcases hex_ne with ⟨i₀, hi₀⟩
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := nzSet.exists_min_image (fun i => padicValNat p (u' i + v' i)) hnz_ne
    set r : ℕ := padicValNat p (u' i₀ + v' i₀)
    have hr_dvd_u : ∀ i, p ^ r ∣ u' i := fun i => by
      by_cases h0 : u' i = 0
      · rw [h0]; exact dvd_zero _
      · have hv0 : v' i = 0 := by dsimp only [u', v'] at h0 ⊢; omega
        have hmem : i ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle : r ≤ padicValNat p (u' i + v' i) := hi₀_min i hmem
        rw [hv0, add_zero] at hle
        exact dvd_trans (pow_dvd_pow p hle) (sun_pow_padicValNat_dvd p _)
    have hr_dvd_v : ∀ i, p ^ r ∣ v' i := fun i => by
      by_cases h0 : v' i = 0
      · rw [h0]; exact dvd_zero _
      · have hu0 : u' i = 0 := by dsimp only [u', v'] at h0 ⊢; omega
        have hmem : i ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle : r ≤ padicValNat p (u' i + v' i) := hi₀_min i hmem
        rw [hu0, zero_add] at hle
        exact dvd_trans (pow_dvd_pow p hle) (sun_pow_padicValNat_dvd p _)
    let u'' : Fin (d + 1) → ℕ := fun i => u' i / p ^ r
    let v'' : Fin (d + 1) → ℕ := fun i => v' i / p ^ r
    have hu''_le : ∀ i, u'' i ≤ B := fun i => le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) (hu i))
    have hv''_le : ∀ i, v'' i ≤ B := fun i => le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) (hv i))
    -- i₀ 에서 ¬ p ∣ (u'' i₀ - v'' i₀)!
    have hi₀_ndvd : ¬ (p : ℤ) ∣ ((u'' i₀ : ℤ) - (v'' i₀ : ℤ)) := by
      have hnz0 : u' i₀ + v' i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hmin0 : u' i₀ = 0 ∨ v' i₀ = 0 := by dsimp only [u', v']; omega
      have hnot_p : ¬ p ∣ ((u' i₀ + v' i₀) / p ^ r) := by
        intro hdvd_p
        have hdvd1 : p ^ (r + 1) ∣ (u' i₀ + v' i₀) := by
          have hmul := Nat.mul_dvd_mul_left (p ^ r) hdvd_p
          rw [← pow_succ, Nat.mul_div_cancel' (dvd_add (hr_dvd_u i₀) (hr_dvd_v i₀))] at hmul
          exact hmul
        have hle := (padicValNat_dvd_iff_le hnz0).mp hdvd1
        omega
      rcases hmin0 with hu0 | hv0
      · have h1 : u'' i₀ = 0 := by dsimp [u'']; rw [hu0]; simp
        have h2 : v'' i₀ = (u' i₀ + v' i₀) / p ^ r := by dsimp [v'']; rw [hu0, zero_add]
        rw [h1, h2]; simp only [Nat.cast_zero, zero_sub, dvd_neg]
        intro h; exact hnot_p (by exact_mod_cast h)
      · have h1 : v'' i₀ = 0 := by dsimp [v'']; rw [hv0]; simp
        have h2 : u'' i₀ = (u' i₀ + v' i₀) / p ^ r := by dsimp [u'']; rw [hv0, add_zero]
        rw [h1, h2]; simp only [Nat.cast_zero, sub_zero]
        intro h; exact hnot_p (by exact_mod_cast h)
    -- r ≤ 2 * log(B + 2)
    have hr_bound : (r : ℝ) ≤ 2 * Real.log ((B : ℝ) + 2) := by
      have hnz0 : u' i₀ + v' i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hsum_le : u' i₀ + v' i₀ ≤ B := by
        have huB := hu i₀; have hvB := hv i₀
        dsimp only [u', v']; omega
      have hpow_le : p ^ r ≤ B := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz0) (sun_pow_padicValNat_dvd p (u' i₀ + v' i₀))) hsum_le
      have h2pow : (2 : ℝ) ^ r ≤ (B : ℝ) + 2 := by
        have h1 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
        have h2 : (2 ^ r : ℕ) ≤ B + 2 := by omega
        exact_mod_cast h2
      have hl := Real.log_le_log (pow_pos (by norm_num) r) h2pow
      rw [Real.log_pow] at hl
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hl, hl2, Nat.cast_nonneg (α := ℝ) r]
    -- 3) LTE 적용: v_p(∏ q^{u'} - ∏ q^{v'}) ≤ v_p(∏ Q^{u''} - ∏ Q^{v''}) + r!
    set X : ℕ := ∏ i : Fin (d + 1), q i ^ (u'' i)
    set Y : ℕ := ∏ i : Fin (d + 1), q i ^ (v'' i)
    have hX_ndvd : ¬ p ∣ X := fun h => by
      rw [prime_dvd_finset_prod_iff hp] at h
      rcases h with ⟨i, _, hi⟩; exact hndvd i (hp.dvd_of_dvd_pow hi)
    have hY_ndvd : ¬ p ∣ Y := fun h => by
      rw [prime_dvd_finset_prod_iff hp] at h
      rcases h with ⟨i, _, hi⟩; exact hndvd i (hp.dvd_of_dvd_pow hi)
    have hX_pow : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) = (X : ℤ) ^ (p ^ r) := by
      unfold X; rw [Nat.cast_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; rw [← pow_mul, Nat.div_mul_cancel (hr_dvd_u i)]
    have hY_pow : (∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i)) = (Y : ℤ) ^ (p ^ r) := by
      dsimp only [Y]; rw [Nat.cast_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast; rw [← pow_mul, Nat.div_mul_cancel (hr_dvd_v i)]
    have hXY_ne : X ≠ Y := by
      intro heq
      exact hdiff'_ne (by rw [hX_pow, hY_pow, heq, sub_self])
    have hlte := padicValInt_pow_prime_pow_sub_le (p := p) hX_ndvd hY_ndvd hXY_ne r
    rw [← hX_pow, ← hY_pow] at hlte
    -- 4) i₀ ↔ Fin.last d 스왑 후 padic_baker_n_log_of_params 적용!
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i₀ (Fin.last d)
    let q' : Fin (d + 1) → ℕ := fun i => q (σ i)
    let u_s : Fin (d + 1) → ℕ := fun i => u'' (σ i)
    let v_s : Fin (d + 1) → ℕ := fun i => v'' (σ i)
    have hinj' : Function.Injective q' := hinj.comp σ.injective
    have hprime' : ∀ i, (q' i).Prime := fun i => hprime (σ i)
    have hndvd' : ∀ i, ¬ p ∣ q' i := fun i => hndvd (σ i)
    have hlast_ndvd : ¬ (p : ℤ) ∣ ((u_s (Fin.last d) : ℤ) - (v_s (Fin.last d) : ℤ)) := by
      dsimp only [u_s, v_s, σ]; rw [Equiv.swap_apply_right]; exact hi₀_ndvd
    rcases mkPadicBakerNLogParams hd hp hprime' hB with ⟨P, hPV_le⟩
    have hnot_dvd := padic_baker_n_log_of_params hd hinj' hprime' hndvd' hB
      (fun i => hu''_le (σ i)) (fun i => hv''_le (σ i)) hlast_ndvd P
    have hprod_X : (X : ℤ) ^ (padicExp p) = ∏ i : Fin (d + 1), ((q' i ^ padicExp p : ℕ) : ℤ) ^ (u_s i) := by
      dsimp only [X, q', u_s]
      rw [Nat.cast_prod, ← Finset.prod_pow, ← Equiv.prod_comp σ (fun i => ((q i ^ u'' i : ℕ) : ℤ) ^ padicExp p)]
      refine Finset.prod_congr rfl fun i _ => by push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    have hprod_Y : (Y : ℤ) ^ (padicExp p) = ∏ i : Fin (d + 1), ((q' i ^ padicExp p : ℕ) : ℤ) ^ (v_s i) := by
      dsimp only [Y, q', v_s]
      rw [Nat.cast_prod, ← Finset.prod_pow, ← Equiv.prod_comp σ (fun i => ((q i ^ v'' i : ℕ) : ℤ) ^ padicExp p)]
      refine Finset.prod_congr rfl fun i _ => by push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
    rw [← hprod_X, ← hprod_Y] at hnot_dvd
    have hval_lt_V : padicValInt p ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)) < P.V := by
      by_contra hge
      have hV_le_val : P.V ≤ padicValInt p ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)) := by omega
      rw [padicValInt] at hV_le_val
      have hdvd_nat : p ^ P.V ∣ ((X : ℤ) ^ (padicExp p) - (Y : ℤ) ^ (padicExp p)).natAbs :=
        dvd_trans (pow_dvd_pow p hV_le_val) (sun_pow_padicValNat_dvd p _)
      exact hnot_dvd (Int.dvd_natAbs.mp (by exact_mod_cast hdvd_nat))
    -- padicBakerNLogExpr p q' B = padicBakerNLogExpr p q B (순열 불변!)
    have hΩ_eq : (∏ i : Fin (d + 1), Real.log (q' i : ℝ)) = ∏ i : Fin (d + 1), Real.log (q i : ℝ) :=
      Equiv.prod_comp σ (fun i => Real.log (q i : ℝ))
    have hexpr_eq : padicBakerNLogExpr p q' B = padicBakerNLogExpr p q B := by
      unfold padicBakerNLogExpr; dsimp only; rw [hΩ_eq]
    rw [hexpr_eq] at hPV_le
    have hfinal_nat : padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i)) ≤
        P.V + r := by omega
    have hfinal_r : (padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u' i)) - ∏ i : Fin (d + 1), (q i : ℤ) ^ (v' i)) : ℝ) ≤
        (P.V : ℝ) + (r : ℝ) := by exact_mod_cast hfinal_nat
    linarith only [hfinal_r, hPV_le, hr_bound]

/-- **따름정리 26.8 (임의 차원 $n \ge 2$ 덧셈 버전 $p$-진 Baker 정리)**:
$a = \prod q_i^{u_i}$, $b = \prod q_i^{v_i}$ ($a \neq b$, $\forall i,\, u_i, v_i \le B$, $1 \le B$)에 대해:
$$v_p(a + b) \le \mathrm{padicBakerNLogExpr}\, p\, q\, (2 B) + 2 \log(2 B + 2) + 2!$$
(증명: $a + b \mid a^2 - b^2 = \prod q_i^{2 u_i} - \prod q_i^{2 v_i}$ 한 줄!) -/
theorem padic_n_log_baker_sum {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValNat p ((∏ i : Fin n, q i ^ (u i)) + ∏ i : Fin n, q i ^ (v i)) : ℝ) ≤
      padicBakerNLogExpr p q (2 * B) + 2 * Real.log ((2 * B : ℕ) + 2 : ℝ) + 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  set X : ℕ := ∏ i : Fin n, q i ^ (u i)
  set Y : ℕ := ∏ i : Fin n, q i ^ (v i)
  have hX2 : (X : ℤ) ^ 2 = ∏ i : Fin n, (q i : ℤ) ^ (2 * u i) := by
    unfold X; rw [Nat.cast_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by push_cast; rw [← pow_mul, mul_comm]
  have hY2 : (Y : ℤ) ^ 2 = ∏ i : Fin n, (q i : ℤ) ^ (2 * v i) := by
    dsimp only [Y]; rw [Nat.cast_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by push_cast; rw [← pow_mul, mul_comm]
  have hne2 : (∏ i : Fin n, q i ^ (2 * u i)) ≠ ∏ i : Fin n, q i ^ (2 * v i) := by
    intro h0
    have heq : X ^ 2 = Y ^ 2 := by
      have : ((X ^ 2 : ℕ) : ℤ) = ((Y ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [hX2, hY2]; exact_mod_cast h0
      exact_mod_cast this
    exact hne (Nat.pow_left_injective (by norm_num : 2 ≠ 0) heq)
  have hmain := padic_n_log_baker hn hp hinj hprime hndvd (u := fun i => 2 * u i) (v := fun i => 2 * v i)
    (B := 2 * B) (by omega) (fun i => by have := hu i; omega) (fun i => by have := hv i; omega) hne2
  have hdvd : ((X + Y : ℕ) : ℤ) ∣ ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) := by
    rw [← hX2, ← hY2]
    refine ⟨(X : ℤ) - (Y : ℤ), by push_cast; ring⟩
  have hdiff_ne : ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) ≠ 0 := by
    intro h0
    have : ((∏ i : Fin n, q i ^ (2 * u i) : ℕ) : ℤ) = ((∏ i : Fin n, q i ^ (2 * v i) : ℕ) : ℤ) := by
      push_cast; linarith only [h0]
    exact hne2 (by exact_mod_cast this)
  have hnat_dvd : (X + Y) ∣ ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rwa [Int.natAbs_natCast] at this
  have hle : padicValNat p (X + Y) ≤
      padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) := by
    rw [padicValInt]
    exact mult_le_of_dvd (Int.natAbs_ne_zero.mpr hdiff_ne) hnat_dvd
  have hle_r : (padicValNat p (X + Y) : ℝ) ≤
      (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (2 * u i)) - ∏ i : Fin n, (q i : ℤ) ^ (2 * v i)) : ℝ) := by
    exact_mod_cast hle
  exact le_trans hle_r hmain

end AbcResearch
