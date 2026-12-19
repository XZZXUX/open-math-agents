/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Baker.PadicNLogBaker
import AbcResearch.Core.CoprimeRootBesicovitch

/-!
# 모듈 32A: 부호 이차 Besicovitch 행렬 엔진(`ℓ = 2`, `Zsqrtd g`) 및 `p ≥ 5` 선형 `ValGe p 1` 툴킷 (`SignedQuadraticBesicovitch`)

이 모듈은 `abc` 추측의 **선형 장벽(`1 + ε`)** 돌파를 위한 세 가지 핵심 엔진을 순수 초등 대수만으로
완벽하게 구축한다 (`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **모든 홀수 소수 $p \ge 3$에서의 이차 비잉여 $g$ 및 `Zsqrtd g` 위 Hensel 제곱근 리프팅**:
   - `exists_quad_nonresidue_nat`: 모든 홀수 소수 $p \ge 3$에 대해 $p \nmid g$이고 $\bmod p$에서 비제곱인 $g \in \mathbb{N}$ 존재.
   - `exists_zsqrtd_sq_root_mod`: 모든 $p \nmid a$ ($a \in \mathbb{Z}$, $-1$ 포함!)에 대해 `Zsqrtd g`에서
     $r^2 \equiv a \pmod{p^M}$인 $r$ 존재!
   - `zsqrtd_sq_sub_dvd_pow`: `Zsqrtd g`의 노름을 이용해 $p^M \mid (u^2 - v^2)$이고 $p \nmid (u + v)$이면
     $p^M \mid (u - v)$!
2. **부호 이차 Besicovitch 행렬 `signedRadMat` ($\ell = 2$, $2^{n+1} \times 2^{n+1}$ 정수 행렬)**:
   - 확대체 $\mathbb{Q}(i, \sqrt{q_0}, \dots, \sqrt{q_{n-1}})$ ($[\cdot : \mathbb{Q}] = 2^{n+1}$)의 곱셈행렬!
   - `signedRadMat_padic_dvd`: `Zsqrtd g` 위 `Matrix.mul_adjugate`만으로
     $\sum_{\delta, \varepsilon} c_{\delta, \varepsilon} r_{\text{neg}}^\delta \prod r_j^{\varepsilon_j} \equiv 0 \pmod{p^M} \implies p^M \mid \det(\mathrm{signedRadMat}\, q\, c)$!
   - `signedRadMat_det_eq_prod_complex`: Walsh–Hadamard 직교행렬로 복소 고유값 분해!
   - `signedRadMat_det_ne_zero`: 실수부/허수부 분리 + `besicovitch_prime_root_det_ne_zero` ($\ell = 2$) 재사용!
3. **`p ≥ 5` 선형 `ValGe p 1` $p$-진 지수·로그·Hermite 보간 툴킷**:
   - `four_mul_padicValNat_le` & `four_mul_padicValNat_factorial_le`: $4 v_p(k) + 1 \le k$ 및 $4 v_p(n!) \le n$!
   - `valGe1_truncExp_add`, `valGe1_truncExp_pow`, `valGe1_truncExp_truncLog`: `ValGe p 1`만으로 `ValGe p (S - S / 4)`!
   - `padic_hermite_poly_valGe_p5` & `quarter_h_delta_le_p5`: $p \ge 5, h \ge 4$에서 정확히 `ValGe p (h * Δ / 4)` 확보!
-/

namespace AbcResearch

open Finset Matrix Polynomial

private lemma sqb_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa using map_sum (Polynomial.lcoeff ℚ n) f s

private lemma sqb_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma sqb_eval_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

private lemma sqb_mult_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (dvd_trans (sun_pow_padicValNat_dvd p a) hab)

/-! ## 1. 홀수 소수 $p \ge 3$에서의 이차 비잉여 $g$ 및 `Zsqrtd g` 위 Hensel 제곱근 리프팅 -/

/-- 보조: `Zsqrtd g`에서 정수 `m`으로 나누어떨어짐은 실수부·허수부 각각 `m`으로 나누어떨어짐과 동치. -/
lemma zsqrtd_int_dvd_iff {g m : ℤ} {z : Zsqrtd g} :
    ((m : Zsqrtd g) ∣ z) ↔ (m ∣ z.re ∧ m ∣ z.im) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩
    · have := congrArg Zsqrtd.re hw; simpa [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using this
    · have := congrArg Zsqrtd.im hw; simpa [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, ha, hb]

/-- 모든 홀수 소수 `p ≠ 2`에 대해 `p ∤ g`이고 `ZMod p`에서 제곱이 아닌 자연수 `g`가 존재한다. -/
theorem exists_quad_nonresidue_nat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : ℕ, ¬ p ∣ g ∧ ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨a.val, ?_, ?_⟩
  · intro hd
    have ha0 : a = 0 := by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val p).mpr hd
    exact ha_nsq (ha0 ▸ ⟨0, by ring⟩)
  · intro x hx
    rw [ZMod.natCast_zmod_val] at hx
    exact ha_nsq ⟨x, by rw [← hx, sq]⟩

/-- 보조: `ZMod p`에서 `g`가 비제곱이면 `x^2 - g * y^2 ≡ 0 (mod p)`은 `p ∣ x ∧ p ∣ y`를 함의한다! -/
lemma dvd_re_im_of_dvd_norm_zsqrtd {p g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p)) {u : Zsqrtd (g : ℤ)}
    (hd : (p : ℤ) ∣ (u.re ^ 2 - (g : ℤ) * u.im ^ 2)) :
    (p : ℤ) ∣ u.re ∧ (p : ℤ) ∣ u.im := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : ((u.re : ZMod p) ^ 2 - (g : ZMod p) * (u.im : ZMod p) ^ 2) = 0 := by
    have h0 : ((u.re ^ 2 - (g : ℤ) * u.im ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0; exact h0
  have him0 : (u.im : ZMod p) = 0 := by
    by_contra hne
    have hsq : ((u.re : ZMod p) * (u.im : ZMod p)⁻¹) ^ 2 = (g : ZMod p) := by
      have h1 : (u.re : ZMod p) ^ 2 = (g : ZMod p) * (u.im : ZMod p) ^ 2 := sub_eq_zero.mp hmod
      rw [mul_pow, h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
    exact hg_nsq _ hsq
  have hre0 : (u.re : ZMod p) = 0 := by
    rw [him0] at hmod
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hmod
    exact eq_zero_of_pow_eq_zero hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0⟩

/-- **보조정리 32A.1 (`zsqrtd_sq_sub_dvd_pow`)**:
`g`가 $\bmod p$ 이차 비잉여이고 `Zsqrtd g`에서 $p^M \mid (u^2 - v^2)$이며 $p \nmid (u + v)$이면,
$p^M \mid (u - v)$! (`Zsqrtd.star` 노름 곱셈만으로 15줄!) -/
theorem zsqrtd_sq_sub_dvd_pow {p M g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {u v : Zsqrtd (g : ℤ)}
    (hsq : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2))
    (hnot : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v)) :
    (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u - v) := by
  set w : Zsqrtd (g : ℤ) := u + v
  set N : ℤ := w.re ^ 2 - (g : ℤ) * w.im ^ 2
  have hN_ndvd : ¬ (p : ℤ) ∣ N := fun hNd => by
    have ⟨h1, h2⟩ := dvd_re_im_of_dvd_norm_zsqrtd hp hg_nsq hNd
    exact hnot (zsqrtd_int_dvd_iff.mpr ⟨h1, h2⟩)
  have hmul_star : w * star w = (N : Zsqrtd (g : ℤ)) := by
    have hw_eq : w = ⟨w.re, w.im⟩ := rfl
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, hw_eq, Zsqrtd.star_mk]
      dsimp only [N]; ring
    · rw [Zsqrtd.im_mul, Zsqrtd.im_intCast, hw_eq, Zsqrtd.star_mk]
      dsimp only; ring
  have hN_dvd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ ((N : Zsqrtd (g : ℤ)) * (u - v)) := by
    have heq : (N : Zsqrtd (g : ℤ)) * (u - v) = star w * (u ^ 2 - v ^ 2) := by
      rw [← hmul_star]; dsimp only [w]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hsq _
  rw [zsqrtd_int_dvd_iff] at hN_dvd ⊢
  have hcop : IsCoprime ((p : ℤ) ^ M) N := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop1 : IsCoprime (p : ℤ) N := hp_int.coprime_iff_not_dvd.mpr hN_ndvd
    exact hcop1.pow_left
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    zero_mul, add_zero, mul_zero] at hN_dvd
  exact ⟨hcop.dvd_of_dvd_mul_left hN_dvd.1, hcop.dvd_of_dvd_mul_left hN_dvd.2⟩

/-- **보조정리 32A.2 (`zsqrtd_sq_eq_mod_prime_cases`)**:
`g`가 $\bmod p$ 이차 비잉여이고 `Zsqrtd g`에서 $p \mid (u^2 - v^2)$이면 $p \mid (u - v)$ 또는 $p \mid (u + v)$! -/
theorem zsqrtd_sq_eq_mod_prime_cases {p g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {u v : Zsqrtd (g : ℤ)}
    (h : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2)) :
    ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u - v) ∨ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v) := by
  by_cases hplus : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v)
  · exact Or.inr hplus
  · left
    have h1 : (((p : ℤ) ^ (1 : ℕ) : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2) := by
      simpa only [pow_one] using h
    simpa only [pow_one] using zsqrtd_sq_sub_dvd_pow hp hg_nsq h1 hplus

/-- 보조: 홀수 소수 `p`에 대해 `a : ℤ`가 `p ∤ a`이고 `ZMod p`에서 제곱이면,
임의의 `M ≥ 1`에 대해 `p^M ∣ (r^2 - a)`인 정수 `r`이 존재한다 (Hensel 리프팅!). -/
lemma exists_int_sq_root_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hsq : IsSquare (a : ZMod p)) :
    ∀ M : ℕ, 1 ≤ M → ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ ((p : ℤ) ^ M) ∣ (r ^ 2 - a) := by
  have : Fact p.Prime := ⟨hp⟩
  intro M hM
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      obtain ⟨y, hy⟩ := hsq
      refine ⟨(y.val : ℤ), ?_, ?_⟩
      · intro hr
        have hy0 : y = 0 := by
          rw [← ZMod.natCast_zmod_val y]
          have h1 : ((y.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
          simpa using h1
        rw [hy0, mul_zero] at hy
        exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hy)
      · rw [pow_one]
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast; rw [ZMod.natCast_zmod_val, sq, ← hy, sub_self]
    · obtain ⟨r, hr_ndvd, hr_dvd⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := hr_dvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2))
      have h2r_ndvd : ¬ (p : ℤ) ∣ (2 * r) := fun h =>
        (hp_int.dvd_or_dvd h).elim h2_ndvd hr_ndvd
      have hcop : IsCoprime (2 * r) (p : ℤ) := (hp_int.coprime_iff_not_dvd.mpr h2r_ndvd).symm
      obtain ⟨u, v, huv⟩ := hcop
      set t : ℤ := -q * u
      refine ⟨r + t * (p : ℤ) ^ k, ?_, ?_⟩
      · intro hdiv
        have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
        have : (p : ℤ) ∣ r := by
          have heq : r = (r + t * (p : ℤ) ^ k) - t * (p : ℤ) ^ k := by ring
          rw [heq]; exact dvd_sub hdiv (dvd_mul_of_dvd_right hpk t)
        exact hr_ndvd this
      · have hcalc : (r + t * (p : ℤ) ^ k) ^ 2 - a =
            (p : ℤ) ^ (k + 1) * (q * v + t ^ 2 * (p : ℤ) ^ (k - 1)) := by
          have hpk1 : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ _ k
          have hpk2 : (p : ℤ) ^ (2 * k) = (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1) := by
            rw [← pow_add]; congr 1; omega
          have h2k : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
          have hq2rt : q + 2 * r * t = q * (p : ℤ) * v := by
            dsimp only [t]
            have h1 : 1 - 2 * r * u = (p : ℤ) * v := by linarith only [huv]
            calc q + 2 * r * (-q * u) = q * (1 - 2 * r * u) := by ring
              _ = q * ((p : ℤ) * v) := by rw [h1]
              _ = q * (p : ℤ) * v := by ring
          calc (r + t * (p : ℤ) ^ k) ^ 2 - a
              = (r ^ 2 - a) + 2 * r * t * (p : ℤ) ^ k + t ^ 2 * ((p : ℤ) ^ k) ^ 2 := by ring
            _ = (p : ℤ) ^ k * (q + 2 * r * t) + t ^ 2 * (p : ℤ) ^ (2 * k) := by rw [hq, h2k]; ring
            _ = (p : ℤ) ^ k * (q * (p : ℤ) * v) + t ^ 2 * ((p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1)) := by
                rw [hq2rt, hpk2]
            _ = (p : ℤ) ^ (k + 1) * (q * v + t ^ 2 * (p : ℤ) ^ (k - 1)) := by rw [hpk1]; ring
        exact ⟨q * v + t ^ 2 * (p : ℤ) ^ (k - 1), hcalc⟩

/-- **정리 32A.3 (`exists_zsqrtd_sq_root_mod`, 모든 $p \nmid a$의 `Zsqrtd g` 제곱근 리프팅)**:
홀수 소수 $p \ge 3$과 이차 비잉여 $g$ ($p \nmid g$)에 대해,
**모든** 정수 $a$ ($p \nmid a$, 특히 $a = -1$ 및 모든 $a = q_i$!)는 `Zsqrtd g`에서 $\bmod p^M$ 제곱근을 갖는다! -/
theorem exists_zsqrtd_sq_root_mod {p M g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 1 ≤ M)
    (hg_ndvd : ¬ p ∣ g) (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃ r : Zsqrtd (g : ℤ),
      ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r ∧
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r ^ 2 - (a : Zsqrtd (g : ℤ))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hsq : IsSquare (a : ZMod p)
  · obtain ⟨r, hr_ndvd, hr_dvd⟩ := exists_int_sq_root_mod hp hp2 ha hsq M hM
    refine ⟨(r : Zsqrtd (g : ℤ)), ?_, ?_⟩
    · intro hd; rw [zsqrtd_int_dvd_iff] at hd; exact hr_ndvd (by simpa [Zsqrtd.re_intCast] using hd.1)
    · rw [zsqrtd_int_dvd_iff]
      refine ⟨?_, by simp [sq, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]⟩
      simpa [sq, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hr_dvd
  · have ha0 : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    have hg0 : ((g : ℤ) : ZMod p) ≠ 0 := fun h0 => by
      have : p ∣ g := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (g : ℤ) p).mp h0)
      exact hg_ndvd this
    have hag0 : ((a * (g : ℤ) : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero ha0 hg0
    have hleg_a : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
    have hg_nsq' : ¬ IsSquare (((g : ℤ) : ZMod p)) := by
      rintro ⟨x, hx⟩; exact hg_nsq x (by rw [sq, ← hx]; push_cast; rfl)
    have hleg_g : legendreSym p (g : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hg_nsq'
    have hag_sq : IsSquare ((a * (g : ℤ) : ℤ) : ZMod p) := by
      rw [← legendreSym.eq_one_iff p hag0, legendreSym.mul, hleg_a, hleg_g]; norm_num
    have hag_ndvd : ¬ (p : ℤ) ∣ (a * (g : ℤ)) := fun h =>
      hag0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
    obtain ⟨r, hr_ndvd, hr_dvd⟩ := exists_int_sq_root_mod hp hp2 hag_ndvd hag_sq M hM
    have hcop_g : IsCoprime (g : ℤ) ((p : ℤ) ^ M) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hg_int : ¬ (p : ℤ) ∣ (g : ℤ) := fun h => hg_ndvd (Int.ofNat_dvd.mp h)
      exact (hp_int.coprime_iff_not_dvd.mpr hg_int).symm.pow_right
    obtain ⟨ginv, w, hgw⟩ := hcop_g
    have hginv_ndvd : ¬ (p : ℤ) ∣ ginv := fun hd => by
      have hpk : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self _ (by omega)
      have h1 : (p : ℤ) ∣ 1 := by
        rw [← hgw]; exact dvd_add (dvd_mul_of_dvd_left hd (g : ℤ)) (dvd_mul_of_dvd_right hpk w)
      exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one h1)
    refine ⟨⟨0, r * ginv⟩, ?_, ?_⟩
    · intro hd; rw [zsqrtd_int_dvd_iff] at hd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hp_int.dvd_or_dvd hd.2).elim hr_ndvd hginv_ndvd
    · rw [zsqrtd_int_dvd_iff]
      refine ⟨?_, by simp [sq, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]⟩
      simp only [sq, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, zero_mul, zero_add]
      have hgg : ((p : ℤ) ^ M) ∣ ((g : ℤ) * ginv - 1) := ⟨-w, by linarith only [hgw]⟩
      have hrew : (g : ℤ) * (r * ginv) * (r * ginv) - a =
          (r ^ 2 - a * (g : ℤ)) * ((g : ℤ) * ginv ^ 2) +
          a * ((g : ℤ) * ginv + 1) * ((g : ℤ) * ginv - 1) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hr_dvd _) (dvd_mul_of_dvd_right hgg _)

/-! ## 2. 부호 이차 Besicovitch 행렬 엔진 `signedRadMat` ($\ell = 2$, $2^{n+1} \times 2^{n+1}$) -/

/-- 부호 이차 기저 인덱스 `(δ, ε) ∈ Fin 2 × (Fin n → Fin 2)`:
기저 원소 $i^\delta \cdot \prod_{j=0}^{n-1} q_j^{\varepsilon_j / 2}$에 대응한다. -/
abbrev SignedIdx (n : ℕ) := Fin 2 × (Fin n → Fin 2)

/-- `SignedIdx n` 위의 XOR (성분별 mod 2 덧셈). -/
def signedXor {n : ℕ} (a b : SignedIdx n) : SignedIdx n :=
  (⟨(a.1.val + b.1.val) % 2, Nat.mod_lt _ (by norm_num)⟩,
   fun j => ⟨((a.2 j).val + (b.2 j).val) % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- `signedXor`는 자기 자신이 역원인 대합(involution)이다! -/
lemma signedXor_self_right {n : ℕ} (a b : SignedIdx n) :
    signedXor (signedXor a b) b = a := by
  ext j
  · simp only [signedXor]; omega
  · simp only [signedXor]; omega

/-- `signedXor`는 고정된 `b`에 대해 `SignedIdx n`의 전단사! -/
def signedXorEquiv {n : ℕ} (b : SignedIdx n) : SignedIdx n ≃ SignedIdx n where
  toFun a := signedXor a b
  invFun a := signedXor a b
  left_inv a := signedXor_self_right a b
  right_inv a := signedXor_self_right a b

/-- `i^δ * X^ε` 곱셈의 정수 행렬 `signedRadMat q c`. -/
def signedRadMat {n : ℕ} (q : Fin n → ℕ) (c : SignedIdx n → ℤ) :
    Matrix (SignedIdx n) (SignedIdx n) ℤ :=
  fun row col =>
    let α := signedXor row col
    let signCarry : ℤ := if α.1.val = 1 ∧ col.1.val = 1 then -1 else 1
    let radCarry : ℤ := ∏ j : Fin n, if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1
    c α * signCarry * radCarry

/-- 핵심 대수 항등식: 임의의 가환환 `R`에서 `r_neg^2 = -1`, `r_j^2 = q_j`이면
`v α = r_neg^{α.1} * ∏ r_j^{α.2 j}`는 `signedRadMat q c`의 고유벡터! -/
lemma signedRadMat_vecMul_ring {n : ℕ} {R : Type*} [CommRing R]
    (q : Fin n → ℕ) (c : SignedIdx n → ℤ)
    (r_neg : R) (r : Fin n → R)
    (hr_neg : r_neg ^ 2 = -1) (hr : ∀ j : Fin n, r j ^ 2 = (q j : R))
    (col : SignedIdx n) :
    let v : SignedIdx n → R := fun α => r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val
    ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : R) =
      (∑ α : SignedIdx n, (c α : R) * v α) * v col := by
  intro v
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (signedXorEquiv col) _ _ fun row => ?_
  dsimp only [signedXorEquiv, Equiv.coe_fn_mk, signedRadMat, v]
  set α := signedXor row col
  have hrow_eq : row = signedXor α col := (signedXor_self_right row col).symm
  have hsign : r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R) =
      r_neg ^ α.1.val * r_neg ^ col.1.val := by
    have h1 : row.1.val = (α.1.val + col.1.val) % 2 := by
      have := congrArg (fun x : SignedIdx n => x.1.val) hrow_eq; simpa [signedXor] using this
    have hα_cases : α.1.val = 0 ∨ α.1.val = 1 := by omega
    have hc_cases : col.1.val = 0 ∨ col.1.val = 1 := by omega
    rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc <;>
      simp [h1, hα, hc, hr_neg, ← sq]
  have hrad : (∏ j : Fin n, r j ^ (row.2 j).val) *
      (∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R)) =
      (∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (row.2 j).val = ((α.2 j).val + (col.2 j).val) % 2 := by
      have := congrArg (fun x : SignedIdx n => (x.2 j).val) hrow_eq; simpa [signedXor] using this
    have hα_cases : (α.2 j).val = 0 ∨ (α.2 j).val = 1 := by omega
    have hc_cases : (col.2 j).val = 0 ∨ (col.2 j).val = 1 := by omega
    rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc <;>
      simp [hj, hα, hc, hr j, ← sq]
  simp only [Int.cast_mul, Int.cast_prod]
  calc r_neg ^ row.1.val * (∏ j : Fin n, r j ^ (row.2 j).val) *
        ((c α : R) * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R) *
          ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R))
      = (c α : R) *
        (r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R)) *
        ((∏ j : Fin n, r j ^ (row.2 j).val) *
          ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R)) := by ring
    _ = (c α : R) * (r_neg ^ α.1.val * r_neg ^ col.1.val) *
        ((∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val)) := by rw [hsign, hrad]
    _ = (c α : R) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val) *
        (r_neg ^ col.1.val * ∏ j : Fin n, r j ^ (col.2 j).val) := by ring

/-- **정리 32A.4 (`signedRadMat_padic_dvd`, `Zsqrtd g` 위 `Matrix.mul_adjugate` 행렬식 가분성)**:
`Zsqrtd g`에서 $r_{\text{neg}}^2 \equiv -1$, $r_j^2 \equiv q_j \pmod{p^M}$이고
$\sum_{\alpha} c_\alpha r_{\text{neg}}^{\alpha_1} \prod r_j^{\alpha_2 j} \equiv 0 \pmod{p^M}$이면,
정수 행렬식 `(signedRadMat q c).det`는 정확히 `(p : ℤ) ^ M`의 배수이다! -/
theorem signedRadMat_padic_dvd {n p M g : ℕ}
    {q : Fin n → ℕ} {c : SignedIdx n → ℤ}
    {r_neg : Zsqrtd (g : ℤ)} {r : Fin n → Zsqrtd (g : ℤ)}
    (hr_neg : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_neg ^ 2 - (-1 : Zsqrtd (g : ℤ))))
    (hr : ∀ j : Fin n, (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r j ^ 2 - (q j : Zsqrtd (g : ℤ))))
    (hsum : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
      ∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val)) :
    ((p : ℤ) ^ M) ∣ (signedRadMat q c).det := by
  set P : Zsqrtd (g : ℤ) := (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ))
  let v : SignedIdx n → Zsqrtd (g : ℤ) := fun α => r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val
  have hcol : ∀ col : SignedIdx n,
      P ∣ ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ)) := by
    intro col
    have hdiff : P ∣ ((∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ))) -
        (∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * v α) * v col) := by
      rw [Finset.sum_mul]
      have hreidx : ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ)) =
          ∑ α : SignedIdx n, v (signedXor α col) * ((signedRadMat q c (signedXor α col) col : ℤ) : Zsqrtd (g : ℤ)) :=
        Fintype.sum_equiv (signedXorEquiv col) _ _ fun row => by
          dsimp only [signedXorEquiv, Equiv.coe_fn_mk]
          rw [signedXor_self_right]
      rw [hreidx, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun α _ => ?_
      set row := signedXor α col
      have hα_eq : signedXor row col = α := signedXor_self_right α col
      have hsign : P ∣ (r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) -
          r_neg ^ α.1.val * r_neg ^ col.1.val) := by
        have h1 : row.1.val = (α.1.val + col.1.val) % 2 := rfl
        have hα_cases : α.1.val = 0 ∨ α.1.val = 1 := by omega
        have hc_cases : col.1.val = 0 ∨ col.1.val = 1 := by omega
        rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc
        · simp [h1, hα, hc]
        · simp [h1, hα, hc]
        · simp [h1, hα, hc]
        · simp only [h1, hα, hc, and_self, ↓reduceIte, show (1 + 1) % 2 = 0 by norm_num, pow_zero,
            pow_one, one_mul, Int.cast_neg, Int.cast_one]
          have hrew : (-1 : Zsqrtd (g : ℤ)) - r_neg * r_neg = -(r_neg ^ 2 - (-1 : Zsqrtd (g : ℤ))) := by ring
          rw [hrew]; exact dvd_neg.mpr hr_neg
      have hrad : P ∣ ((∏ j : Fin n, r j ^ (row.2 j).val) *
          (∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) -
          (∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hterm : ∀ j : Fin n,
            P ∣ (r j ^ (row.2 j).val *
              ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) -
              r j ^ (α.2 j).val * r j ^ (col.2 j).val) := fun j => by
          have hj : (row.2 j).val = ((α.2 j).val + (col.2 j).val) % 2 := rfl
          have hα_cases : (α.2 j).val = 0 ∨ (α.2 j).val = 1 := by omega
          have hc_cases : (col.2 j).val = 0 ∨ (col.2 j).val = 1 := by omega
          rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc
          · simp [hj, hα, hc]
          · simp [hj, hα, hc]
          · simp [hj, hα, hc]
          · simp only [hj, hα, hc, and_self, ↓reduceIte, show (1 + 1) % 2 = 0 by norm_num, pow_zero,
              pow_one, one_mul, Int.cast_natCast]
            have hrew : (q j : Zsqrtd (g : ℤ)) - r j * r j = -(r j ^ 2 - (q j : Zsqrtd (g : ℤ))) := by ring
            rw [hrew]; exact dvd_neg.mpr (hr j)
        have hprod_dvd : ∀ s : Finset (Fin n),
            ∀ (f₁ f₂ : Fin n → Zsqrtd (g : ℤ)), (∀ j ∈ s, P ∣ (f₁ j - f₂ j)) →
              P ∣ ((∏ j ∈ s, f₁ j) - (∏ j ∈ s, f₂ j)) := fun s f₁ f₂ hf => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            have hrew : f₁ x * ∏ j ∈ s, f₁ j - f₂ x * ∏ j ∈ s, f₂ j =
                (f₁ x - f₂ x) * ∏ j ∈ s, f₁ j + f₂ x * ((∏ j ∈ s, f₁ j) - ∏ j ∈ s, f₂ j) := by ring
            rw [hrew]
            exact dvd_add (dvd_mul_of_dvd_left (hf x (Finset.mem_insert_self x s)) _)
              (dvd_mul_of_dvd_right (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) _)
        exact hprod_dvd Finset.univ _ _ fun j _ => hterm j
      dsimp only [signedRadMat, v]
      rw [hα_eq]
      simp only [Int.cast_mul, Int.cast_prod]
      set S₁ := r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
      set S₂ := r_neg ^ α.1.val * r_neg ^ col.1.val
      set R₁ := (∏ j : Fin n, r j ^ (row.2 j).val) *
        ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
      set R₂ := (∏ j : Fin n, r j ^ (α.2 j).val) * ∏ j : Fin n, r j ^ (col.2 j).val
      have hrew : r_neg ^ row.1.val * (∏ j : Fin n, r j ^ (row.2 j).val) *
          ((c α : Zsqrtd (g : ℤ)) * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) *
            ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) -
          (c α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val) *
            (r_neg ^ col.1.val * ∏ j : Fin n, r j ^ (col.2 j).val) =
          (c α : Zsqrtd (g : ℤ)) * ((S₁ - S₂) * R₁ + S₂ * (R₁ - R₂)) := by
        dsimp only [S₁, S₂, R₁, R₂]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hsign R₁) (dvd_mul_of_dvd_right hrad S₂)) _
    have hprod_sum : P ∣ ((∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * v α) * v col) :=
      dvd_mul_of_dvd_left hsum (v col)
    have hadd := dvd_add hdiff hprod_sum
    simpa only [sub_add_cancel] using hadd
  let M_mat : Matrix (SignedIdx n) (SignedIdx n) (Zsqrtd (g : ℤ)) :=
    (signedRadMat q c).map (Int.cast : ℤ → Zsqrtd (g : ℤ))
  let idx0 : SignedIdx n := (⟨0, by norm_num⟩, fun _ => ⟨0, by norm_num⟩)
  have hmul_adj : ∑ col : SignedIdx n,
      (∑ row : SignedIdx n, v row * M_mat row col) * M_mat.adjugate col idx0 =
      M_mat.det * v idx0 := by
    calc ∑ col : SignedIdx n, (∑ row : SignedIdx n, v row * M_mat row col) * M_mat.adjugate col idx0
        = ∑ row : SignedIdx n, v row * ∑ col : SignedIdx n, M_mat row col * M_mat.adjugate col idx0 := by
            simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ row : SignedIdx n, v row * (M_mat * M_mat.adjugate) row idx0 := rfl
      _ = ∑ row : SignedIdx n, v row * (M_mat.det • (1 : Matrix (SignedIdx n) (SignedIdx n) (Zsqrtd (g : ℤ)))) row idx0 := by
            rw [Matrix.mul_adjugate]
      _ = M_mat.det * v idx0 := by
            simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
  have hdet_dvd_zsqrtd : P ∣ M_mat.det := by
    have hv0 : v idx0 = 1 := by simp [v, idx0]
    have hdiv : P ∣ (M_mat.det * v idx0) := by
      rw [← hmul_adj]
      exact Finset.dvd_sum fun col _ => dvd_mul_of_dvd_left (hcol col) _
    rwa [hv0, mul_one] at hdiv
  have hdet_map : M_mat.det = ((signedRadMat q c).det : Zsqrtd (g : ℤ)) := by
    dsimp only [M_mat]
    exact ((Int.castRingHom (Zsqrtd (g : ℤ))).map_det (signedRadMat q c)).symm
  rw [hdet_map] at hdet_dvd_zsqrtd
  rw [zsqrtd_int_dvd_iff] at hdet_dvd_zsqrtd
  simpa [Zsqrtd.re_intCast] using hdet_dvd_zsqrtd.1

/-- `signedRadMat q c`의 복소 고유값 `signedRadEigenval q c s`. -/
noncomputable def signedRadEigenval {n : ℕ} (q : Fin n → ℕ) (c : SignedIdx n → ℤ)
    (s : SignedIdx n) : ℂ :=
  ∑ α : SignedIdx n,
    (c α : ℂ) *
      ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
        ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val))

/-- **정리 32A.5 (`signedRadMat_det_eq_prod_complex`, Walsh–Hadamard 복소 고유값 분해)**:
`((signedRadMat q c).det : ℂ) = ∏ s : SignedIdx n, signedRadEigenval q c s`! -/
theorem signedRadMat_det_eq_prod_complex {n : ℕ} {q : Fin n → ℕ}
    (hq_pos : ∀ j : Fin n, 0 < q j) (c : SignedIdx n → ℤ) :
    ((signedRadMat q c).det : ℂ) = ∏ s : SignedIdx n, signedRadEigenval q c s := by
  let H : Matrix (SignedIdx n) (SignedIdx n) ℂ := fun s α =>
    (-1 : ℂ) ^ (s.1.val * α.1.val + ∑ j : Fin n, (s.2 j).val * (α.2 j).val)
  let D : SignedIdx n → ℂ := fun α =>
    Complex.I ^ α.1.val * ∏ j : Fin n, (Real.sqrt (q j : ℝ) : ℂ) ^ (α.2 j).val
  let Ψ : Matrix (SignedIdx n) (SignedIdx n) ℂ := H * Matrix.diagonal D
  have hΨ_entry : ∀ s α : SignedIdx n,
      Ψ s α = (((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
        ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val) := by
    intro s α
    dsimp only [Ψ]
    rw [Matrix.mul_diagonal]
    dsimp only [H, D]
    simp_rw [mul_pow]
    rw [← pow_mul, Finset.prod_mul_distrib]
    have hprod_neg : ∏ j : Fin n, ((-1 : ℂ) ^ (s.2 j).val) ^ (α.2 j).val =
        (-1 : ℂ) ^ (∑ j : Fin n, (s.2 j).val * (α.2 j).val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => (pow_mul (-1 : ℂ) _ _).symm
    rw [hprod_neg, pow_add]; ring
  let M_C : Matrix (SignedIdx n) (SignedIdx n) ℂ :=
    (signedRadMat q c).map (Int.cast : ℤ → ℂ)
  have hdiag : Ψ * M_C = Matrix.diagonal (signedRadEigenval q c) * Ψ := by
    ext s col
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [M_C, Matrix.map_apply]
    have hsq_neg : ((-1 : ℂ) ^ s.1.val * Complex.I) ^ 2 = -1 := by
      rw [mul_pow, ← pow_mul, mul_comm s.1.val 2, pow_mul]
      norm_num [Complex.I_sq]
    have hsq_q : ∀ j : Fin n, ((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ 2 = (q j : ℂ) := by
      intro j
      rw [mul_pow, ← pow_mul, mul_comm (s.2 j).val 2, pow_mul]
      have hsqrt : ((Real.sqrt (q j : ℝ) : ℂ)) ^ 2 = (q j : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [hsqrt]; norm_num
    have heig := signedRadMat_vecMul_ring q c ((-1 : ℂ) ^ s.1.val * Complex.I)
      (fun j => (-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) hsq_neg hsq_q col
    simp_rw [hΨ_entry]
    simpa only [signedRadEigenval] using heig
  have hHH : H * Hᵀ = ((2 : ℂ) ^ (n + 1)) • (1 : Matrix (SignedIdx n) (SignedIdx n) ℂ) := by
    ext s t
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hentry : ∑ α : SignedIdx n, H s α * Hᵀ α t =
        (∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + t.1.val) * δ.val)) *
          ∏ j : Fin n, (∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j).val + (t.2 j).val) * e.val)) := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Matrix.transpose_apply]
      dsimp only [H]
      rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← pow_add]
      congr 1
      have hsum_eq : ∑ j : Fin n, ((s.2 j).val + (t.2 j).val) * (ε j).val =
          (∑ j : Fin n, (s.2 j).val * (ε j).val) + ∑ j : Fin n, (t.2 j).val * (ε j).val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
      rw [hsum_eq]; ring
    rw [hentry]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, mul_one]
      have h1 : ∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + s.1.val) * δ.val) = 2 := by
        rw [Fin.sum_univ_two]
        have hev : ((-1 : ℂ) ^ (s.1.val + s.1.val)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simp only [Fin.val_zero, mul_zero, pow_zero, Fin.val_one, mul_one, hev]
        norm_num
      have h2 : ∀ j : Fin n, ∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j).val + (s.2 j).val) * e.val) = 2 := by
        intro j; rw [Fin.sum_univ_two]
        have hev : ((-1 : ℂ) ^ ((s.2 j).val + (s.2 j).val)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simp only [Fin.val_zero, mul_zero, pow_zero, Fin.val_one, mul_one, hev]
        norm_num
      simp [h1, h2, pow_succ, mul_comm]
    · simp only [hst, ↓reduceIte, mul_zero]
      by_cases h1 : s.1 ≠ t.1
      · have hzero : ∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + t.1.val) * δ.val) = 0 := by
          rw [Fin.sum_univ_two]
          have hsum1 : s.1.val + t.1.val = 1 := by
            have := s.1.isLt; have := t.1.isLt
            have hne : s.1.val ≠ t.1.val := fun h => h1 (Fin.ext h)
            omega
          simp [hsum1]
        rw [hzero, zero_mul]
      · push Not at h1
        have h2 : ∃ j : Fin n, s.2 j ≠ t.2 j := by
          by_contra hall; push Not at hall
          exact hst (Prod.ext h1 (funext hall))
        obtain ⟨j₀, hj₀⟩ := h2
        have hzero : ∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j₀).val + (t.2 j₀).val) * e.val) = 0 := by
          rw [Fin.sum_univ_two]
          have hsum1 : (s.2 j₀).val + (t.2 j₀).val = 1 := by
            have := (s.2 j₀).isLt; have := (t.2 j₀).isLt
            have hne : (s.2 j₀).val ≠ (t.2 j₀).val := fun h => hj₀ (Fin.ext h)
            omega
          simp [hsum1]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  have hH_det_ne : H.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hHH
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    have hne : ((2 : ℂ) ^ (n + 1)) ^ Fintype.card (SignedIdx n) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (by norm_num))
    exact hne hdet.symm
  have hD_det_ne : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun α _ => ?_
    dsimp only [D]
    refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq_pos j)).ne'
  have hΨ_det_ne : Ψ.det ≠ 0 := by
    dsimp only [Ψ]; rw [Matrix.det_mul]; exact mul_ne_zero hH_det_ne hD_det_ne
  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul Ψ M_C, Matrix.det_mul (Matrix.diagonal (signedRadEigenval q c)) Ψ,
      Matrix.det_diagonal] at hdet_eq
  have hMC_det : M_C.det = ∏ s : SignedIdx n, signedRadEigenval q c s :=
    mul_left_cancel₀ hΨ_det_ne (by rw [hdet_eq, mul_comm])
  have hmap_det : M_C.det = ((signedRadMat q c).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det (signedRadMat q c)).symm
  rw [← hmap_det, hMC_det]

/-- **정리 32A.6 (`signedRadMat_det_ne_zero`, 부호 이차 Besicovitch 비소멸 정리)**:
서로 다른 소수 `q : Fin n → ℕ`과 `0`이 아닌 정수 벡터 `c : SignedIdx n → ℤ`에 대해
`(signedRadMat q c).det ≠ 0`! -/
theorem signedRadMat_det_ne_zero {n : ℕ} {q : Fin n → ℕ}
    (hq_inj : Function.Injective q) (hq_prime : ∀ j : Fin n, (q j).Prime)
    {c : SignedIdx n → ℤ} (hc : ∃ α : SignedIdx n, c α ≠ 0) :
    (signedRadMat q c).det ≠ 0 := by
  intro hdet0
  have hdetC : ((signedRadMat q c).det : ℂ) = 0 := by exact_mod_cast hdet0
  rw [signedRadMat_det_eq_prod_complex (fun j => (hq_prime j).pos) c] at hdetC
  obtain ⟨s, _, hs0⟩ := Finset.prod_eq_zero_iff.mp hdetC
  let c0 : RadIdx n 2 → ℤ := fun ε => c (⟨0, by norm_num⟩, ε)
  let c1 : RadIdx n 2 → ℤ := fun ε => c (⟨1, by norm_num⟩, ε)
  let realPart : (RadIdx n 2 → ℤ) → ℝ := fun f =>
    ∑ ε : Fin n → Fin 2, (f ε : ℝ) *
      ∏ j : Fin n, ((-1 : ℝ) ^ (s.2 j).val * Real.sqrt (q j : ℝ)) ^ (ε j).val
  have hsplit : signedRadEigenval q c s =
      (realPart c0 : ℂ) + (-1 : ℂ) ^ s.1.val * Complex.I * (realPart c1 : ℂ) := by
    dsimp only [signedRadEigenval, realPart, c0, c1]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ε _ => by
      change (c (⟨1, by norm_num⟩, ε) : ℂ) * _ = _
      ring
  rw [hsplit] at hs0
  have hs1_cases : s.1.val = 0 ∨ s.1.val = 1 := by omega
  have hre0 : realPart c0 = 0 := by
    have h := congrArg Complex.re hs0
    rcases hs1_cases with hs1 | hs1 <;> simp [hs1] at h <;> linarith
  have him0 : realPart c1 = 0 := by
    have h := congrArg Complex.im hs0
    rcases hs1_cases with hs1 | hs1 <;> simp [hs1] at h <;> linarith
  have hrad_eq : ∀ f : RadIdx n 2 → ℤ,
      radEigenval q f s.2 = (realPart f : ℂ) := by
    intro f
    dsimp only [radEigenval, realPart]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hzeta : radZeta 2 = -1 := by
      dsimp only [radZeta]
      rw [show (2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_pi_mul_I
    have hrpow : (((q j : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = (Real.sqrt (q j : ℝ) : ℂ) := by
      congr 1; rw [Real.sqrt_eq_rpow]; norm_num
    rw [hzeta, hrpow]
  have hc0_zero : ∀ ε, c0 ε = 0 := by
    by_contra hne; push Not at hne
    have hdet_ne := besicovitch_prime_root_det_ne_zero Nat.prime_two hq_inj hq_prime hne
    have hdetC : ((radMat (by norm_num : 0 < 2) q c0).det : ℂ) = 0 := by
      rw [radMat_det_eq_prod_complex (by norm_num : 0 < 2) (fun j => (hq_prime j).pos) c0]
      exact Finset.prod_eq_zero (Finset.mem_univ s.2) (by rw [hrad_eq, hre0, Complex.ofReal_zero])
    exact hdet_ne (by exact_mod_cast hdetC)
  have hc1_zero : ∀ ε, c1 ε = 0 := by
    by_contra hne; push Not at hne
    have hdet_ne := besicovitch_prime_root_det_ne_zero Nat.prime_two hq_inj hq_prime hne
    have hdetC : ((radMat (by norm_num : 0 < 2) q c1).det : ℂ) = 0 := by
      rw [radMat_det_eq_prod_complex (by norm_num : 0 < 2) (fun j => (hq_prime j).pos) c1]
      exact Finset.prod_eq_zero (Finset.mem_univ s.2) (by rw [hrad_eq, him0, Complex.ofReal_zero])
    exact hdet_ne (by exact_mod_cast hdetC)
  obtain ⟨⟨δ, ε⟩, hne⟩ := hc
  have hδ_cases : δ.val = 0 ∨ δ.val = 1 := by omega
  rcases hδ_cases with hδ | hδ
  · have : δ = ⟨0, by norm_num⟩ := Fin.ext hδ
    subst this; exact hne (hc0_zero ε)
  · have : δ = ⟨1, by norm_num⟩ := Fin.ext hδ
    subst this; exact hne (hc1_zero ε)

/-! ## 3. `p ≥ 5` 선형 `ValGe p 1` $p$-진 지수·로그·Hermite 보간 툴킷 -/

/-- 보조: `5^t ≥ 4 * t + 1` (모든 자연수 `t`). -/
lemma four_mul_add_one_le_five_pow (t : ℕ) : 4 * t + 1 ≤ 5 ^ t := by
  induction t with
  | zero => norm_num
  | succ m ih =>
    have : 5 ^ (m + 1) = 5 * 5 ^ m := by rw [pow_succ, mul_comm]
    omega

/-- **보조정리 32A.7 (`four_mul_padicValNat_le`)**:
$p \ge 5$ 소수와 모든 $k \ge 1$에 대해 $4 \cdot v_p(k) + 1 \le k$! -/
lemma four_mul_padicValNat_le {p k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    4 * padicValNat p k + 1 ≤ k := by
  have hdvd : p ^ padicValNat p k ∣ k := sun_pow_padicValNat_dvd p k
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have h5 : 5 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp5 _
  exact le_trans (four_mul_add_one_le_five_pow _) (le_trans h5 hle)

/-- **보조정리 32A.8 (`four_mul_padicValNat_factorial_le`)**:
$p \ge 5$ 소수와 모든 자연수 $n$에 대해 $4 \cdot v_p(n!) \le n$ (Legendre 공식)! -/
lemma four_mul_padicValNat_factorial_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    4 * padicValNat p n.factorial ≤ n := by
  have hp : p.Prime := Fact.out
  rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
  have hsum : ∀ m : ℕ, (p - 1) * (∑ i ∈ Finset.Ico 1 (m + 1), n / p ^ i) ≤ n := by
    intro m
    suffices hr : ((p - 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ)) ≤ (n : ℝ) by
      exact_mod_cast hr
    have hterm : ∀ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by
      intro i _
      have h1 : (n / p ^ i) * p ^ i ≤ n := Nat.div_mul_le_self n (p ^ i)
      have h1r : ((n / p ^ i : ℕ) : ℝ) * (p : ℝ) ^ i ≤ (n : ℝ) := by exact_mod_cast h1
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ i := by exact_mod_cast pow_pos hp.pos i
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp_pos]; exact h1r
    have hgeom : ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
      have hr_lt : (1 / (p : ℝ)) < 1 := by
        rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
      have h1sub : (1 : ℝ) - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp [hpne]
      have hsum_eq : ∀ k : ℕ, (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 / (p : ℝ)) ^ i =
          1 / (p : ℝ) - (1 / (p : ℝ)) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), mul_add, ih, pow_succ]
          ring
      have hnn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (m + 1) := by positivity
      have hle : (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i ≤ 1 / (p : ℝ) := by
        linarith only [hsum_eq m, hnn]
      rw [h1sub] at hle
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      rw [le_div_iff₀ hpm1_pos]
      have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
      have hl : (p : ℝ) * ((((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) =
          (∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) * ((p - 1 : ℕ) : ℝ) := by
        field_simp [hp_pos.ne']
      have hr' : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']
      linarith only [hmul, hl, hr']
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    calc ((p - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ)
        ≤ ((p - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), (n : ℝ) * (1 / (p : ℝ)) ^ i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hpm1_pos.le
      _ = ((p - 1 : ℕ) : ℝ) * ((n : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) := by
          rw [← Finset.mul_sum]
      _ ≤ ((p - 1 : ℕ) : ℝ) * ((n : ℝ) * (1 / ((p - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)) hpm1_pos.le
      _ = (n : ℝ) := by field_simp [hpm1_pos.ne']
  have h4le : 4 ≤ p - 1 := by omega
  exact le_trans (Nat.mul_le_mul_right _ h4le) (hsum (Nat.log p n))

/-- `5 ≤ p`이고 `ValGe p 1 a`이면 각 항 `a^k / k!`는 `ValGe p (k - k / 4)`를 만족한다! -/
lemma valGe1_pow_div_factorial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℚ} (ha : ValGe p 1 a) (k : ℕ) :
    ValGe p ((k - k / 4 : ℕ) : ℤ) (a ^ k / (k.factorial : ℚ)) := by
  have h1 := valGe_pow ha k
  have h2 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) h1
  have hfac := four_mul_padicValNat_factorial_le (p := p) (n := k) hp5
  refine valGe_mono ?_ h2
  omega

/-- `5 ≤ p`이고 `ValGe p 1 γ`이면 각 로그 항 `(-1)^(k-1) * γ^k / k` (`k ≥ 1`)는 `ValGe p (k - k / 4)`! -/
lemma valGe1_log_term {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {γ : ℚ} (hγ : ValGe p 1 γ) {k : ℕ} (hk : 1 ≤ k) :
    ValGe p ((k - k / 4 : ℕ) : ℤ) (((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)) := by
  have hpow := valGe_pow hγ k
  have hsign : ValGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
    have : ((-1 : ℚ) ^ (k - 1)) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
    rw [this]; exact valGe_int_zero _
  have hmul := valGe_mul hsign hpow
  simp only [zero_add] at hmul
  have hdiv := valGe_div_nat (p := p) (by omega : k ≠ 0) hmul
  have hvk := four_mul_padicValNat_le (p := p) hp5 hk
  refine valGe_mono ?_ hdiv
  omega

/-- `5 ≤ p`이고 `ValGe p 1 γ`이면 `ValGe p 1 (truncLog S γ)`! -/
lemma valGe1_truncLog {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {γ : ℚ} (hγ : ValGe p 1 γ) (S : ℕ) :
    ValGe p 1 (truncLog S γ) := by
  unfold truncLog
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  refine valGe_mono ?_ (valGe1_log_term hp5 hγ hk1)
  omega

/-- `5 ≤ p`이고 `ValGe p 1 a`이면 `ValGe p 0 (truncExp S a)`! -/
lemma valGe1_truncExp {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℚ} (ha : ValGe p 1 a) (S : ℕ) :
    ValGe p 0 (truncExp S a) := by
  unfold truncExp
  refine valGe_sum fun k _ => valGe_mono (by omega) (valGe1_pow_div_factorial hp5 ha k)

/-- `5 ≤ p`, `ValGe p 1 a`, `1 ≤ S`이면 `ValGe p 1 (truncExp S a - 1)`! -/
lemma valGe1_truncExp_sub_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 1 ≤ S) {a : ℚ} (ha : ValGe p 1 a) :
    ValGe p 1 (truncExp S a - 1) := by
  unfold truncExp
  have hsplit : ∑ k ∈ Finset.range S, a ^ k / (k.factorial : ℚ) =
      1 + ∑ k ∈ Finset.Ico 1 S, a ^ k / (k.factorial : ℚ) := by
    rw [show Finset.range S = insert 0 (Finset.Ico 1 S) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
    rw [Finset.sum_insert (by simp)]
    simp
  rw [hsplit, add_sub_cancel_left]
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  exact valGe_mono (by omega) (valGe1_pow_div_factorial hp5 ha k)

/-- **정리 32A.9 (`valGe1_truncExp_add`, `p ≥ 5` 선형 절단 지수 덧셈 법칙)**:
`5 ≤ p`, `ValGe p 1 a`, `ValGe p 1 b`이면
`ValGe p (S - S / 4) (truncExp S a * truncExp S b - truncExp S (a + b))`! -/
theorem valGe1_truncExp_add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S a * truncExp S b - truncExp S (a + b)) := by
  unfold truncExp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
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
    · congr 1; ext ⟨i, j⟩
      simp only [low, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, hlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, hk⟩
    · intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro ij h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsplit, hlow_eq, add_sub_cancel_left]
  refine valGe_sum fun ij hij => ?_
  have hge : S ≤ ij.1 + ij.2 := by have := (Finset.mem_filter.mp hij).2; omega
  have h1 := valGe1_pow_div_factorial hp5 ha ij.1
  have h2 := valGe1_pow_div_factorial hp5 hb ij.2
  refine valGe_mono ?_ (valGe_mul h1 h2)
  omega

/-- `5 ≤ p`, `ValGe p 1 a`이면 `ValGe p (S - S / 4) ((truncExp S a)^m - truncExp S (m * a))`. -/
theorem valGe1_truncExp_pow {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {a : ℚ} (ha : ValGe p 1 a) : ∀ m : ℕ,
    ValGe p ((S - S / 4 : ℕ) : ℤ) ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a))
  | 0 => by
    by_cases hS : S = 0
    · subst hS
      simp only [Nat.zero_div, tsub_zero, Nat.cast_zero, pow_zero, truncExp, Finset.range_zero,
        Finset.sum_empty, sub_zero]
      exact valGe_nat_zero 1
    · have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
      simp [h0, valGe_zero]
  | m + 1 => by
    have ih := valGe1_truncExp_pow hp5 S ha m
    have hma : ValGe p 1 ((m : ℚ) * a) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m) ha
    have hadd := valGe1_truncExp_add hp5 S hma ha
    have hrew : (truncExp S a) ^ (m + 1) - truncExp S (((m + 1 : ℕ) : ℚ) * a) =
        ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a)) * truncExp S a +
        (truncExp S ((m : ℚ) * a) * truncExp S a - truncExp S ((m : ℚ) * a + a)) := by
      push_cast; rw [pow_succ]; ring
    rw [hrew]
    refine valGe_add ?_ hadd
    simpa using valGe_mul ih (valGe1_truncExp hp5 ha S)

/-- **정리 32A.10 (`valGe1_truncExp_truncLog`, `p ≥ 5` 선형 절단 지수·로그 역함수 법칙)**:
`5 ≤ p`, `ValGe p 1 γ`이면 `ValGe p (S - S / 4) (truncExp S (truncLog S γ) - (1 + γ))`! -/
theorem valGe1_truncExp_truncLog {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S (truncLog S γ) - (1 + γ)) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Nat.zero_div, tsub_zero, Nat.cast_zero, truncExp, Finset.range_zero, Finset.sum_empty,
      zero_sub]
    exact valGe_neg (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ))
  by_cases hS1 : S = 1
  · subst hS1
    simp only [truncExp, truncLog, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    have : (1 : ℚ) - (1 + γ) = -γ := by ring
    rw [this]; exact valGe_neg (valGe_mono (by omega) hγ)
  have hS2 : 2 ≤ S := by omega
  let E_poly : ℚ[X] := ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * X ^ m
  let L_poly : ℚ[X] := ∑ k ∈ Finset.Ico 1 S, C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k
  let P_poly : ℚ[X] := E_poly.comp L_poly
  have hL_coeff0 : L_poly.coeff 0 = 0 := by
    simp only [L_poly, sqb_finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    simp [show (0 : ℕ) ≠ k by omega]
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
  have h1X_L' : (1 + X) * Polynomial.derivative L_poly = 1 - (-X) ^ (S - 1) := by
    rw [hL_deriv]
    have hrew : ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k =
        ∑ k ∈ Finset.range (S - 1), (-X) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow (C : ℚ →+* ℚ[X]) (-1 : ℚ) k]
    rw [hrew]
    have hgeom := geom_sum_mul (-X : ℚ[X]) (S - 1)
    have hneg : (1 + X) * ∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k =
        -((∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k) * ((-X : ℚ[X]) - 1)) := by ring
    rw [hneg, hgeom]; ring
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
      · rw [ih ab.1 (by omega), zero_mul]
  have hode_coeff : ∀ k < S - 1, ((1 + X) * Polynomial.derivative P_poly - P_poly).coeff k = 0 := by
    intro k hk
    have hP_deriv : Polynomial.derivative P_poly =
        (Polynomial.derivative E_poly).comp L_poly * Polynomial.derivative L_poly := by
      rw [derivative_comp, mul_comm]
    have hE_split : E_poly = Polynomial.derivative E_poly +
        C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1) := by
      dsimp only [E_poly]; rw [hE_deriv]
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
  have hP0 : P_poly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [P_poly, E_poly]
    rw [eval_comp, hL_eval0, sqb_eval_finset_sum]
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
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1]; simp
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
      · subst hk1; have h := hrec 2 (by omega) hkS; norm_num at h; exact h
      · have h := hrec (k + 1) (by omega) hkS
        rw [Nat.add_sub_cancel, ih (by omega) (by omega), mul_zero] at h
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact (mul_eq_zero.mp h).resolve_left hne
  have hP_eval : P_poly.eval γ = truncExp S (truncLog S γ) := by
    dsimp only [P_poly, E_poly, L_poly, truncExp, truncLog]
    rw [eval_comp, sqb_eval_finset_sum, sqb_eval_finset_sum]
    have hL_ev : ∑ k ∈ Finset.Ico 1 S, (C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k).eval γ =
        ∑ k ∈ Finset.Ico 1 S, (-1 : ℚ) ^ (k - 1) * γ ^ k / (k : ℚ) := by
      refine Finset.sum_congr rfl fun k _ => by simp [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hL_ev]
    refine Finset.sum_congr rfl fun m _ => by simp [eval_mul, eval_C, eval_pow, eval_X, div_eq_inv_mul]
  rw [← hP_eval]
  have hsub_eval : P_poly.eval γ - (1 + γ) =
      ∑ n ∈ Finset.Ico S (P_poly.natDegree + 1), P_poly.coeff n * γ ^ n := by
    rw [Polynomial.eval_eq_sum_range]
    by_cases hdeg : P_poly.natDegree + 1 ≤ S
    · rw [Finset.Ico_eq_empty_of_le hdeg, Finset.sum_empty]
      have hpad : ∑ n ∈ Finset.range (P_poly.natDegree + 1), P_poly.coeff n * γ ^ n =
          ∑ n ∈ Finset.range S, P_poly.coeff n * γ ^ n :=
        Finset.sum_subset (Finset.range_mono hdeg) fun n _ hnot => by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hnot; omega), zero_mul]
      rw [hpad]
      have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : ∑ n ∈ Finset.Ico 2 S, P_poly.coeff n * γ ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [hP_zero n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2, zero_mul]
      rw [h0, hP0, hP1]; ring
    · have hsplit : Finset.range (P_poly.natDegree + 1) =
          Finset.range S ∪ Finset.Ico S (P_poly.natDegree + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range S) (Finset.Ico S (P_poly.natDegree + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlow : ∑ n ∈ Finset.range S, P_poly.coeff n * γ ^ n = 1 + γ := by
        have hs : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h0 : ∑ n ∈ Finset.Ico 2 S, P_poly.coeff n * γ ^ n = 0 :=
          Finset.sum_eq_zero fun n hn => by
            rw [hP_zero n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2, zero_mul]
        rw [h0, hP0, hP1]; ring
      rw [hlow, add_sub_cancel_left]
  rw [hsub_eval]
  have hL_pow_val : ∀ (m n : ℕ),
      ValGe p (-(((n - m) / 4 : ℕ) : ℤ)) ((L_poly ^ m).coeff n) := by
    intro m
    induction m with
    | zero =>
      intro n; rw [pow_zero, coeff_one]
      split_ifs
      · exact valGe_mono (by omega) (valGe_nat_zero 1)
      · exact valGe_zero _ _
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul]
      refine valGe_sum fun ij hij => ?_
      have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hlt : ij.1 < m
      · rw [hL_pow_coeff m ij.1 hlt, zero_mul]; exact valGe_zero _ _
      · by_cases hj0 : ij.2 = 0
        · rw [hj0, hL_coeff0, mul_zero]; exact valGe_zero _ _
        · have hL_ij2 : ValGe p (-(((ij.2 - 1) / 4 : ℕ) : ℤ)) (L_poly.coeff ij.2) := by
            dsimp only [L_poly]
            rw [sqb_finset_sum_coeff]
            refine valGe_sum fun k hk => ?_
            rw [coeff_C_mul, coeff_X_pow]
            split_ifs with heq
            · subst heq
              have hk1 : 1 ≤ ij.2 := by omega
              have hsign : ValGe p 0 ((-1 : ℚ) ^ (ij.2 - 1)) := by
                have : ((-1 : ℚ) ^ (ij.2 - 1)) = (((-1 : ℤ) ^ (ij.2 - 1) : ℤ) : ℚ) := by push_cast; rfl
                rw [this]; exact valGe_int_zero _
              have hdiv : ValGe p (0 - (padicValNat p ij.2 : ℤ)) (((-1 : ℚ) ^ (ij.2 - 1)) / (ij.2 : ℚ)) :=
                valGe_div_nat (p := p) (by omega : ij.2 ≠ 0) hsign
              have hvk := four_mul_padicValNat_le (p := p) hp5 hk1
              rw [mul_one]; exact valGe_mono (by omega) hdiv
            · rw [mul_zero]; exact valGe_zero _ _
          have hm1 := valGe_mul (ih ij.1) hL_ij2
          refine valGe_mono ?_ hm1
          omega
  refine valGe_sum fun n hn => ?_
  have hnS : S ≤ n := (Finset.mem_Ico.mp hn).1
  have hcoeff_n : P_poly.coeff n =
      ∑ m ∈ Finset.range S, (m.factorial : ℚ)⁻¹ * (L_poly ^ m).coeff n := by
    dsimp only [P_poly, E_poly]
    rw [Polynomial.sum_comp, sqb_finset_sum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  rw [hcoeff_n, Finset.sum_mul]
  refine valGe_sum fun m _ => ?_
  by_cases hnm : n < m
  · rw [hL_pow_coeff m n hnm, mul_zero, zero_mul]; exact valGe_zero _ _
  · have h1 := hL_pow_val m n
    have hdiv : ValGe p (-(((n - m) / 4 : ℕ) : ℤ) - (padicValNat p m.factorial : ℤ))
        ((m.factorial : ℚ)⁻¹ * (L_poly ^ m).coeff n) := by
      rw [inv_mul_eq_div]
      exact valGe_div_nat (p := p) (Nat.factorial_ne_zero m) h1
    have hfac := four_mul_padicValNat_factorial_le (p := p) (n := m) hp5
    have hpow := valGe_pow hγ n
    refine valGe_mono ?_ (valGe_mul hdiv hpow)
    omega

/-- **정리 32A.11 (`padic_hermite_poly_valGe_p5`, `p ≥ 5` 첨예화 Hermite 보간 평가)**:
`5 ≤ p`, `1 ≤ h`, `1 ≤ Δ`일 때 차수 `< h * Δ`인 다항식 `P : ℚ[X]`가 모든 `i < h`, `t < Δ`에서
`ValGe p M ((P.comp (X + C i)).coeff t)`이면, 임의의 정수 `x : ℤ`에 대해
`ValGe p (M - Δ * (h / 4) - Δ * Nat.log p h) (P.eval x)`! -/
theorem padic_hermite_poly_valGe_p5 {p h Δ : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 1 ≤ h) (hΔ : 1 ≤ Δ) {M : ℤ} {P : ℚ[X]}
    (hdeg : ∀ k ≥ h * Δ, P.coeff k = 0)
    (htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M ((P.comp (X + C (i.val : ℚ))).coeff t)) :
    ∀ x : ℤ, ValGe p (M - (Δ : ℤ) * ((h / 4 : ℕ) : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ)) := by
  set e_h : ℕ := Nat.log p h
  let denomInt : Fin h → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, ((i.val : ℤ) - (j.val : ℤ))
  have hdenom_ne : ∀ i : Fin h, denomInt i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0; exact hne (Fin.ext (by omega))
  have hdenom_val : ∀ i : Fin h, padicValInt p (denomInt i) ≤ h / 4 := by
    intro i
    have hnat_dvd : (denomInt i).natAbs ∣ h.factorial := by
      have h1 : (denomInt i).natAbs = i.val.factorial * (h - 1 - i.val).factorial := by
        dsimp only [denomInt]
        rw [sun_natAbs_prod]
        let lo : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => j.val < i.val)
        let hi : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => ¬ j.val < i.val)
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j.val < i.val)]
        congr 1
        · have hbij : ∏ j ∈ lo, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (i.val + 1), k := by
            refine Finset.prod_nbij (fun j => i.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              dsimp only at heq; exact Fin.ext (by omega)
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val - k, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, ne_eq, Fin.ext_iff]; omega
            · intro j hj; have hlt := (Finset.mem_filter.mp hj).2
              have : ((i.val : ℤ) - (j.val : ℤ)) = ((i.val - j.val : ℕ) : ℤ) := by omega
              rw [this, Int.natAbs_natCast]
          rw [hbij]; clear hbij lo hi
          generalize i.val = m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
        · have hbij : ∏ j ∈ hi, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (h - 1 - i.val + 1), k := by
            refine Finset.prod_nbij (fun j => j.val - i.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
              have hjlt := j.isLt; simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq; exact Fin.ext (by omega)
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, ne_eq, Fin.ext_iff]; omega
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
              have : ((i.val : ℤ) - (j.val : ℤ)) = -(((j.val - i.val : ℕ) : ℤ)) := by omega
              rw [this, Int.natAbs_neg]; exact Int.natAbs_natCast _
          rw [hbij]; clear hbij lo hi
          generalize h - 1 - i.val = m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
      have h2 : i.val.factorial * (h - 1 - i.val).factorial ∣ (h - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ h - 1 by have := i.isLt; omega)
        exact ⟨(h - 1).choose i.val, by linarith only [this]⟩
      have h3 : (h - 1).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (Nat.sub_le h 1)
      rw [h1]; exact dvd_trans h2 h3
    rw [padicValInt]
    have hmle := sqb_mult_le_of_dvd (p := p) (Nat.factorial_ne_zero h) hnat_dvd
    have h4 := four_mul_padicValNat_factorial_le (p := p) (n := h) hp5
    omega
  let L_poly : Fin h → ℚ[X] := fun i =>
    ∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
  let A_scaled : Fin h → ℚ[X] := fun i =>
    (∏ j ∈ Finset.univ.erase i,
      (1 + C (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X)) ^ Δ
  have hA_val0 : ∀ i : Fin h, PolyValGe p 0 (A_scaled i) := by
    intro i
    refine polyValGe_pow_zero (polyValGe_prod_zero fun j hj => ?_) Δ
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hd_ne : ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := fun h0 => hne (Fin.ext (by omega))
    have hd_lt : ((i.val : ℤ) - (j.val : ℤ)).natAbs < h := by have := i.isLt; have := j.isLt; omega
    have hvd_le : padicValInt p ((i.val : ℤ) - (j.val : ℤ)) ≤ e_h := by
      rw [padicValInt]
      have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := Int.natAbs_pos.mpr hd_ne
      have hpow_le : p ^ padicValNat p ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ h :=
        le_trans (Nat.le_of_dvd hpos (sun_pow_padicValNat_dvd _ _)) hd_lt.le
      exact Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt hpow_le
    have hcoeff0 : ValGe p 0 (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) := by
      have hp_val : ValGe p (e_h : ℤ) ((p : ℚ) ^ e_h) := by
        have hp1 : ValGe p 1 (p : ℚ) := Or.inr (by rw [padicValRat.self (Fact.out : p.Prime).one_lt])
        simpa using valGe_pow hp1 e_h
      exact valGe_mono (by omega) (valGe_div_int (p := p) hd_ne hp_val)
    intro n; rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    refine valGe_add ?_ ?_
    · split_ifs
      · exact valGe_nat_zero 1
      · exact valGe_zero _ _
    · split_ifs
      · simpa using hcoeff0
      · rw [mul_zero]; exact valGe_zero _ _
  have hA_coeff0 : ∀ i : Fin h, (A_scaled i).coeff 0 = 1 := by
    intro i; rw [coeff_zero_eq_eval_zero]; dsimp only [A_scaled]
    rw [eval_pow, sqb_eval_finset_prod]
    have : ∏ j ∈ Finset.univ.erase i,
        (1 + C ((p : ℚ) ^ e_h / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X).eval 0 = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    rw [this, one_pow]
  let R_scaled : Fin h → ℚ[X] := fun i => 1 - A_scaled i
  let B_scaled : Fin h → ℚ[X] := fun i => ∑ k ∈ Finset.range Δ, (R_scaled i) ^ k
  have hR_coeff0 : ∀ i : Fin h, (R_scaled i).coeff 0 = 0 := fun i => by
    dsimp only [R_scaled]; simp [coeff_sub, coeff_one, hA_coeff0 i]
  have hR_val0 : ∀ i : Fin h, PolyValGe p 0 (R_scaled i) := fun i =>
    polyValGe_sub (fun n => by rw [coeff_one]; split_ifs <;> [exact valGe_nat_zero 1; exact valGe_zero _ _])
      (hA_val0 i)
  have hB_val0 : ∀ i : Fin h, PolyValGe p 0 (B_scaled i) := fun i =>
    polyValGe_sum fun k _ => polyValGe_pow_zero (hR_val0 i) k
  have hAB_mod : ∀ (i : Fin h) (k : ℕ), k < Δ → (A_scaled i * B_scaled i - 1).coeff k = 0 := by
    intro i k hk
    have hgeom : A_scaled i * B_scaled i - 1 = -(R_scaled i) ^ Δ := by
      have h1 : A_scaled i = 1 - R_scaled i := by dsimp [R_scaled]; ring
      rw [h1]; dsimp only [B_scaled]
      have hg := geom_sum_mul (R_scaled i) Δ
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
      intro r hr; rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hR_coeff0 i, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  let sInv : ℚ := ((p : ℚ) ^ e_h)⁻¹
  have hsInv_ne : (p : ℚ) ^ e_h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let B_poly : Fin h → ℚ[X] := fun i => (B_scaled i).comp (C sInv * X)
  let T_shift : Fin h → ℚ[X] := fun i =>
    ∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r
  let T_poly : Fin h → ℚ[X] := fun i => (T_shift i).comp (X - C (i.val : ℚ))
  let Q_poly : ℚ[X] := ∑ i : Fin h, (L_poly i) ^ Δ * T_poly i
  have hQ_eq_P : Q_poly = P := by
    have hdeg_Q : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
      intro k hk
      dsimp only [Q_poly]; rw [sqb_finset_sum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg_L : (L_poly i).natDegree ≤ h - 1 := by
        dsimp only [L_poly]
        have hsum_le : ∑ j ∈ Finset.univ.erase i,
            ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree ≤
            ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
          have h1 := natDegree_mul_le (p := X - C (j.val : ℚ))
            (q := C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹))
          rw [natDegree_C, add_zero] at h1; exact le_trans h1 (natDegree_X_sub_C_le _)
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
    have hdvd_i : ∀ i : Fin h, (X - C (i.val : ℚ)) ^ Δ ∣ (Q_poly - P) := by
      intro i
      suffices hshift : X ^ Δ ∣ (Q_poly - P).comp (X + C (i.val : ℚ)) by
        rcases hshift with ⟨R, hR⟩
        refine ⟨R.comp (X - C (i.val : ℚ)), ?_⟩
        have hcomp := congrArg (fun f => f.comp (X - C (i.val : ℚ))) hR
        simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp] at hcomp
        exact hcomp
      rw [X_pow_dvd_iff]
      intro r hr
      rw [sub_comp, coeff_sub]; dsimp only [Q_poly]; rw [Polynomial.sum_comp, sqb_finset_sum_coeff]
      have hother : ∀ j ∈ Finset.univ, j ≠ i →
          (((L_poly j) ^ Δ * T_poly j).comp (X + C (i.val : ℚ))).coeff r = 0 := by
        intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        have hL_dvd : (X - C (i.val : ℚ)) ∣ L_poly j := by
          dsimp only [L_poly]; rw [← Finset.mul_prod_erase _ _ hi_mem]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hpow_dvd : (X - C (i.val : ℚ)) ^ Δ ∣ (L_poly j) ^ Δ * T_poly j :=
          dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hL_dvd Δ) _
        rcases hpow_dvd with ⟨R, hR⟩
        rw [hR, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
        exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ Δ) _)) r hr
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h)]
      have hLA : ((L_poly i) ^ Δ).comp (X + C (i.val : ℚ)) = (A_scaled i).comp (C sInv * X) := by
        dsimp only [L_poly, A_scaled]
        rw [pow_comp, pow_comp, Polynomial.prod_comp, Polynomial.prod_comp]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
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
        rw [h1]; congr 1; rw [← mul_assoc, ← map_mul]; congr 2
        dsimp only [sInv]; field_simp [hsInv_ne, hd_ne]
      have hT_comp : (T_poly i).comp (X + C (i.val : ℚ)) = T_shift i := by
        dsimp only [T_poly]; rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
      rw [mul_comp, hLA, hT_comp]
      have hAB_y : ∀ k < Δ, (((A_scaled i).comp (C sInv * X)) * B_poly i - 1).coeff k = 0 := by
        intro k hk; dsimp only [B_poly]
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
        intro k hk; dsimp only [T_shift]; rw [sqb_finset_sum_coeff]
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
      rw [coeff_sub] at hstep2; exact hstep2
    have hprod_dvd : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ) ∣ (Q_poly - P) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => hdvd_i i
      intro i _ j _ hij
      have hcop1 : IsCoprime (X - C (i.val : ℚ)) (X - C (j.val : ℚ)) := by
        have hdiff : ((j.val : ℚ) - (i.val : ℚ)) ≠ 0 := fun h0 =>
          hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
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
  intro x
  rw [← hQ_eq_P]; dsimp only [Q_poly]; rw [sqb_eval_finset_sum]
  refine valGe_sum fun i _ => ?_
  rw [eval_mul, eval_pow]
  have hL_val : ValGe p (-((Δ : ℤ) * ((h / 4 : ℕ) : ℤ))) (((L_poly i).eval (x : ℚ)) ^ Δ) := by
    have hL_ev : (L_poly i).eval (x : ℚ) =
        ((∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ)) : ℤ) : ℚ) / ((denomInt i : ℤ) : ℚ) := by
      dsimp only [L_poly, denomInt]
      rw [sqb_eval_finset_prod, Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => by simp [eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv]
    have h1 := valGe_div_int (p := p) (hdenom_ne i)
      (valGe_int_zero (p := p) (∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ))))
    have h2 : ValGe p (-((h / 4 : ℕ) : ℤ)) ((L_poly i).eval (x : ℚ)) := by
      rw [hL_ev]; have hv := hdenom_val i; exact valGe_mono (by omega) h1
    have h3 := valGe_pow h2 Δ
    exact valGe_mono (by rw [mul_neg]) h3
  have hT_val : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) ((T_poly i).eval (x : ℚ)) := by
    dsimp only [T_poly, T_shift]
    rw [eval_comp, sqb_eval_finset_sum]
    refine valGe_sum fun r hr => ?_
    have hrΔ : r < Δ := Finset.mem_range.mp hr
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have hx_int : ValGe p 0 ((((x - (i.val : ℤ) : ℤ) : ℚ)) ^ r) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (x - (i.val : ℤ))) r
    have hev_x : (X - C (i.val : ℚ)).eval (x : ℚ) = ((x - (i.val : ℤ) : ℤ) : ℚ) := by
      simp [eval_sub, eval_X, eval_C]
    rw [hev_x]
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
        have h1 : ValGe p 0 ((B_scaled i).coeff tu.2) := hB_val0 i tu.2
        have h2 : ValGe p (-((tu.2 : ℤ) * (e_h : ℤ))) (sInv ^ tu.2) := by
          dsimp only [sInv]
          rw [inv_pow, ← pow_mul, ← one_div]
          have hdiv := valGe_div_nat (p := p) (pow_ne_zero (e_h * tu.2) (Fact.out : p.Prime).ne_zero)
            (valGe_nat_zero (p := p) 1)
          have hmult : padicValNat p (p ^ (e_h * tu.2)) = e_h * tu.2 := by
            have hp : p.Prime := Fact.out
            rw [← Nat.factorization_def _ hp, hp.factorization_pow]; simp
          rw [hmult] at hdiv
          refine valGe_mono ?_ (by simpa only [Nat.cast_one, Nat.cast_pow] using hdiv)
          push_cast; linarith
        simpa using valGe_mul h1 h2
      have hmul := valGe_mul ht_val hB_tu
      refine valGe_mono ?_ hmul
      have hle : (tu.2 : ℤ) * (e_h : ℤ) ≤ (Δ : ℤ) * (e_h : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith only [hle]
    simpa using valGe_mul hcoeff_r hx_int
  have hmul := valGe_mul hL_val hT_val
  exact valGe_mono (by linarith) hmul

/-- **보조정리 32A.12 (`quarter_h_delta_le_p5`)**:
$p \ge 5, h \ge 4$이면 `h * Δ / 4 ≤ (h * Δ - (h * Δ) / 4) - Δ * (h / 4) - Δ * Nat.log p h`! -/
lemma quarter_h_delta_le_p5 {p h Δ : ℕ} (hp5 : 5 ≤ p) (hh : 4 ≤ h) :
    ((h * Δ / 4 : ℕ) : ℤ) ≤
      ((h * Δ - (h * Δ) / 4 : ℕ) : ℤ) - (Δ : ℤ) * ((h / 4 : ℕ) : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ) := by
  have hlog_le : Nat.log p h ≤ h / 4 := by
    have hlt : h < p ^ (h / 4 + 1) := by
      have h5 : 4 * (h / 4 + 1) + 1 ≤ 5 ^ (h / 4 + 1) := four_mul_add_one_le_five_pow (h / 4 + 1)
      have hp_pow : 5 ^ (h / 4 + 1) ≤ p ^ (h / 4 + 1) := Nat.pow_le_pow_left hp5 _
      omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  have h1 : Δ * (h / 4) ≤ h * Δ / 4 := by
    have hmul : 4 * (Δ * (h / 4)) ≤ h * Δ := by
      have : 4 * (h / 4) ≤ h := Nat.mul_div_le h 4
      nlinarith only [this]
    omega
  have h2 : Δ * Nat.log p h ≤ h * Δ / 4 := le_trans (Nat.mul_le_mul_left Δ hlog_le) h1
  omega

end AbcResearch
