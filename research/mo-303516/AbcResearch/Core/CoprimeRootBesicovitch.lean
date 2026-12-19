/- Adapted from Miyamoto-Renya/ABC-RESEARCH for Lean 4.33.1. Apache-2.0. -/
import AbcResearch.Baker.PadicNLogBaker

/-!
# 모듈 28A: 서로소 근 Besicovitch 행렬 엔진 (`CoprimeRootBesicovitch`)

이 모듈은 임의의 $n \ge 2$개 소수에 대한 **단일-지수 $p$-진 Baker 정리**($n^{O(n)} \cdot p^1 \cdot \Omega^1$)
및 이를 통한 **무조건적 전역 Stewart–Tijdeman `abc` 정리**($\omega(a), \omega(b), \omega(c)$ 제한 완전 제거!)의
4대 핵심 기반을 순수 초등 대수·행렬론만으로 구축한다 (`sorry` / `admit` / 커스텀 `axiom` 0개):

1. **`exists_coprime_prime_le`**:
   임의의 소수 $p \ge 2$에 대해 $\ell \nmid p(p - 1)$인 소수 $\ell$이 존재하며,
   $(\ell : \mathbb{R}) \le 24 \log(p + 2) (\log(\log(p + 4) + 2) + 5) + 44$.
   (`Nat.centralBinom` + `padicValNat_choose`만의 순수 초등 30줄 증명, PNT 불필요!)
2. **`exists_coprime_pow_root_mod` & `valGe_sub_of_pow_coprime_valGe`**:
   $\gcd(\ell, p(p-1)) = 1$이므로 $(\mathbb{Z}/p^M\mathbb{Z})^\times$에서 $x \mapsto x^\ell$은 **전단사**!
   따라서 모든 $p \nmid q_i$에 대해 $r_i^\ell \equiv q_i \pmod{p^M}$인 정수 $r_i$가 존재하고,
   $p$-진 단위원 $x, y \in \mathbb{Q}$가 $x^\ell \equiv y^\ell \pmod{p^M}$이면 $x \equiv y \pmod{p^M}$!
3. **`radMat` (정수 곱셈행렬 엔진)**:
   $\mathbb{Z}[X_0, \dots, X_{n-1}]/(X_i^\ell - q_i)$의 곱셈행렬 `radMat q c` ($\ell^n \times \ell^n$ 정수 행렬)에 대해:
   - **`radMat_padic_dvd`**: $r_i^\ell \equiv q_i \pmod{p^M}$이고 $p^M \mid \sum_\varepsilon c_\varepsilon \prod r_i^{\varepsilon_i}$이면
     $p^M \mid \det(\mathrm{radMat}\, q\, c)$! (`Matrix.mul_adjugate`만으로 15줄!)
   - **`radMat_det_eq_prod_complex`**: 복소 고유값 분해
     $(\det(\mathrm{radMat}\, q\, c) : \mathbb{C}) = \prod_{a : \mathrm{Fin}\, n \to \mathrm{Fin}\, \ell} \lambda_a(c)$!
4. **`besicovitch_prime_root_det_ne_zero`**:
   임의의 소수 $\ell \ge 2$와 서로 다른 소수 $q_0, \dots, q_{n-1}$ 및 $0$이 아닌 정수 벡터 $c$에 대해
   $\det(\mathrm{radMat}\, q\, c) \neq 0$, 따라서 $1 \le |\det(\mathrm{radMat}\, q\, c)|$!
   (원분다항식 $\Phi_\ell$의 기약성 + 10줄 Capelli + $\mathbb{Q}(\zeta)/\mathbb{Q}$ 노름 모순만으로 증명!)
-/

namespace AbcResearch

open Finset Matrix Polynomial

/-! ## 1. `p(p - 1)`과 서로소인 작은 소수 `ℓ`의 존재성 (`Nat.centralBinom`) -/

/-- 임의의 소수 `p ≥ 2`에 대해 `p`와 `p - 1`을 모두 나누지 않는 작은 소수 `ℓ`이 존재한다:
`ℓ ≤ 24 * log(p + 2) * (log(log(p + 4) + 2) + 5) + 44`! -/
theorem exists_coprime_prime_le {p : ℕ} (hp : p.Prime) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ p ∧ ¬ ℓ ∣ (p - 1) ∧
      (ℓ : ℝ) ≤ 24 * Real.log ((p : ℝ) + 2) * (Real.log (Real.log ((p : ℝ) + 4) + 2) + 5) + 44 := by
  set N : ℕ := p * (p - 1)
  have hN_pos : 0 < N := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  -- 1) #(N.primeFactors) < 4 * log(p + 2)
  have hcard_N : (N.primeFactors.card : ℝ) ≤ 4 * Real.log ((p : ℝ) + 2) := by
    have h2pow : 2 ^ N.primeFactors.card ≤ N := by
      calc 2 ^ N.primeFactors.card
          = ∏ _r ∈ N.primeFactors, 2 := by simp
        _ ≤ ∏ r ∈ N.primeFactors, r :=
            Finset.prod_le_prod' fun r hr => (Nat.prime_of_mem_primeFactors hr).two_le
        _ ≤ N := Nat.le_of_dvd hN_pos (Nat.prod_primeFactors_dvd N)
    have hN_lt : (N : ℝ) ≤ ((p : ℝ) + 2) ^ (2 : ℕ) := by
      have hp1 : (p - 1 : ℕ) ≤ p := Nat.sub_le p 1
      have hnat : N ≤ (p + 2) ^ 2 := by
        dsimp only [N]; nlinarith only [hp1]
      exact_mod_cast hnat
    have hpow_r : (2 : ℝ) ^ N.primeFactors.card ≤ ((p : ℝ) + 2) ^ (2 : ℕ) :=
      le_trans (by exact_mod_cast h2pow) hN_lt
    have hl := Real.log_le_log (pow_pos (by norm_num) _) hpow_r
    rw [Real.log_pow, Real.log_pow] at hl
    have hl2 : (1 / 2 : ℝ) < Real.log (2 : ℝ) := by linarith only [Real.log_two_gt_d9]
    have hc_nn : (0 : ℝ) ≤ (N.primeFactors.card : ℝ) := Nat.cast_nonneg _
    push_cast at hl
    nlinarith only [hl, hl2, hc_nn]
  -- 2) m 선택: m = ⌈12 * L * (log(L + 2) + 5)⌉ + 20, L = log(p + 2)
  set L : ℝ := Real.log ((p : ℝ) + 2)
  have hp_r2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hL_gt1 : (1 : ℝ) < L := by
    have h4 : (4 : ℝ) ≤ (p : ℝ) + 2 := by linarith only [hp_r2]
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have h2 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith only [h1, h2, Real.log_two_gt_d9]
  set A_log : ℝ := Real.log (Real.log ((p : ℝ) + 4) + 2) + 5
  have hL_le_L4 : L ≤ Real.log ((p : ℝ) + 4) :=
    Real.log_le_log (by linarith only [hp_r2]) (by linarith only [hp_r2])
  have hlogL_le : Real.log L ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
    Real.log_le_log (by linarith only [hL_gt1]) (by linarith only [hL_le_L4])
  have hA_ge5 : (5 : ℝ) ≤ A_log := by
    have : 0 ≤ Real.log (Real.log ((p : ℝ) + 4) + 2) :=
      Real.log_nonneg (by linarith only [hL_gt1, hL_le_L4])
    dsimp only [A_log]; linarith only [this]
  set m : ℕ := Nat.ceil (12 * L * A_log) + 20
  have hm_ge20 : 20 ≤ m := Nat.le_add_left 20 _
  have hm_ge : 12 * L * A_log + 20 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (12 * L * A_log)
    dsimp only [m]; push_cast; linarith only [h1]
  have hm_le : (m : ℝ) ≤ 12 * L * A_log + 21 := by
    have h1 := Nat.ceil_lt_add_one (by nlinarith only [hL_gt1, hA_ge5] : 0 ≤ 12 * L * A_log)
    dsimp only [m]; push_cast; linarith only [h1]
  -- 3) centralBinom 소수 개수 하한: m < (#P + 1) * log(4 * m)
  set P_set : Finset ℕ := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have hcb_sub : m.centralBinom.primeFactors ⊆ P_set := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hr
    have hr_dvd_fac : r ∣ (2 * m).factorial :=
      dvd_trans hr_dvd (by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        exact ⟨m.factorial * (2 * m - m).factorial, by rw [← hch]; ring⟩)
    have hr_le : r ≤ 2 * m := hr_prime.dvd_factorial.mp hr_dvd_fac
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_prime⟩
  have hcb_le_pow : m.centralBinom ≤ (2 * m) ^ P_set.card := by
    have hfac := Nat.prod_factorization_pow_eq_self hcb_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← hfac]
    calc ∏ r ∈ m.centralBinom.primeFactors, r ^ m.centralBinom.factorization r
        ≤ ∏ _r ∈ m.centralBinom.primeFactors, (2 * m) := by
          refine Finset.prod_le_prod' fun r hr => ?_
          have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
          haveI : Fact r.Prime := ⟨hr_prime⟩
          rw [Nat.factorization_def _ hr_prime]
          have hmult : padicValNat r ((2 * m).choose m) ≤ Nat.log r (2 * m) := by
            rw [padicValNat_choose (show m ≤ 2 * m by omega) (Nat.lt_succ_self (Nat.log r (2 * m)))]
            calc ({i ∈ Finset.Ico 1 (Nat.log r (2 * m) + 1) |
                    r ^ i ≤ m % r ^ i + (2 * m - m) % r ^ i}).card
                ≤ (Finset.Ico 1 (Nat.log r (2 * m) + 1)).card := Finset.card_filter_le _ _
              _ = Nat.log r (2 * m) := by simp
          calc r ^ padicValNat r m.centralBinom
              ≤ r ^ Nat.log r (2 * m) := Nat.pow_le_pow_right hr_prime.pos hmult
            _ ≤ 2 * m := Nat.pow_log_le_self r (by omega)
      _ = (2 * m) ^ m.centralBinom.primeFactors.card := by simp
      _ ≤ (2 * m) ^ P_set.card :=
          Nat.pow_le_pow_right (by omega) (Finset.card_le_card hcb_sub)
  have h4m_bound : 4 ^ m ≤ (4 * m) ^ (P_set.card + 1) := by
    have h1 : 4 ^ m ≤ (2*m+1) * m.centralBinom := by
      calc
        _ = 2 ^ (2*m) := by rw [pow_mul]; norm_num
        _ = ∑ j ∈ Finset.range (2*m+1), (2*m).choose j := (Nat.sum_range_choose _).symm
        _ ≤ ∑ _j ∈ Finset.range (2*m+1), m.centralBinom :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_centralBinom j m
        _ = _ := by simp
    have h2 : 2 * m + 1 ≤ 4 * m := by omega
    have h3 : (2 * m) ^ P_set.card ≤ (4 * m) ^ P_set.card :=
      Nat.pow_le_pow_left (by omega) _
    calc 4 ^ m ≤ (2 * m + 1) * m.centralBinom := h1
      _ ≤ (4 * m) * (2 * m) ^ P_set.card := Nat.mul_le_mul h2 hcb_le_pow
      _ ≤ (4 * m) * (4 * m) ^ P_set.card := Nat.mul_le_mul_left _ h3
      _ = (4 * m) ^ (P_set.card + 1) := (pow_succ' _ _).symm
  have hm_lt_P : (m : ℝ) < ((P_set.card : ℝ) + 1) * Real.log (4 * (m : ℝ)) := by
    have h4r : (4 : ℝ) ^ m ≤ (4 * (m : ℝ)) ^ (P_set.card + 1) := by exact_mod_cast h4m_bound
    have hl := Real.log_le_log (pow_pos (by norm_num) m) h4r
    rw [Real.log_pow, Real.log_pow] at hl
    have hl4 : (1 : ℝ) < Real.log (4 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; linarith only [Real.log_two_gt_d9]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    push_cast at hl
    nlinarith only [hl, hl4, hm_pos_r]
  -- 4) log(4 * m) ≤ 2 * A_log, 그리고 (4 * L + 1) * (2 * A_log) < m ⇒ #N < #P_set!
  have hlog4m_le : Real.log (4 * (m : ℝ)) ≤ 2 * A_log := by
    have h4m_le : 4 * (m : ℝ) ≤ 100 * L * A_log := by
      nlinarith only [hm_le, hL_gt1, hA_ge5]
    have hm_pos_r : (0 : ℝ) < 4 * (m : ℝ) := by
      have : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge20
      linarith only [this]
    have h1 := Real.log_le_log hm_pos_r h4m_le
    rw [Real.log_mul (by nlinarith only [hL_gt1] : (100 * L : ℝ) ≠ 0) (by linarith only [hA_ge5]),
        Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) (by linarith only [hL_gt1])] at h1
    have hl100 : Real.log (100 : ℝ) ≤ 5 := by
      have h := Real.log_le_log (by norm_num) (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
      rw [Real.log_pow] at h; push_cast at h; linarith only [h, Real.log_two_lt_d9]
    have hlA : Real.log A_log ≤ A_log - 1 := Real.log_le_sub_one_of_pos (by linarith only [hA_ge5])
    have hlL_le : Real.log L ≤ A_log - 5 := by dsimp only [A_log]; linarith only [hlogL_le]
    linarith only [h1, hl100, hlA, hlL_le]
  have hcard_lt : N.primeFactors.card < P_set.card := by
    by_contra hge
    have hle : (P_set.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by exact_mod_cast (show P_set.card ≤ N.primeFactors.card by omega)
    have hP_le : (P_set.card : ℝ) + 1 ≤ 4 * L + 1 := by linarith only [hle, hcard_N]
    have hlog4m_pos : 0 ≤ Real.log (4 * (m : ℝ)) := by
      have h20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge20
      exact Real.log_nonneg (by linarith only [h20])
    have hprod : ((P_set.card : ℝ) + 1) * Real.log (4 * (m : ℝ)) ≤ (4 * L + 1) * (2 * A_log) :=
      mul_le_mul hP_le hlog4m_le hlog4m_pos (by linarith only [hL_gt1])
    nlinarith only [hm_lt_P, hprod, hm_ge, hL_gt1, hA_ge5]
  -- 5) P_set \ N.primeFactors 에서 ℓ 추출!
  have hnot_sub : ¬ P_set ⊆ N.primeFactors := fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
  obtain ⟨ℓ, hℓ_P, hℓ_notN⟩ := Finset.not_subset.mp hnot_sub
  have hℓ_prime : ℓ.Prime := (Finset.mem_filter.mp hℓ_P).2
  have hℓ_le_2m : ℓ ≤ 2 * m := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hℓ_P).1; omega
  have hℓ_ndvd_N : ¬ ℓ ∣ N := fun hdvd =>
    hℓ_notN (Nat.mem_primeFactors.mpr ⟨hℓ_prime, hdvd, hN_pos.ne'⟩)
  refine ⟨ℓ, hℓ_prime, fun h => hℓ_ndvd_N (dvd_mul_of_dvd_left h _),
    fun h => hℓ_ndvd_N (dvd_mul_of_dvd_right h _), ?_⟩
  have hℓ_r : (ℓ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hℓ_le_2m
  dsimp only [L, A_log] at hm_le
  linarith only [hℓ_r, hm_le]

/-! ## 2. 서로소 ℓ-제곱근의 유일성 및 존재성 (mod `p^M`) -/

/-- `gcd(ℓ, p(p-1)) = 1`이면 임의의 `M ≥ 1`에 대해 `Nat.Coprime ℓ (Nat.totient (p ^ M))`! -/
lemma coprime_totient_prime_pow {p ℓ M : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hndvd_p : ¬ ℓ ∣ p) (hndvd_pm1 : ¬ ℓ ∣ (p - 1)) (hM : 1 ≤ M) :
    Nat.Coprime ℓ (p ^ M).totient := by
  rw [Nat.totient_prime_pow hp (by omega : 0 < M)]
  refine Nat.Coprime.mul_right ?_ ?_
  · exact ((hℓ.coprime_iff_not_dvd).mpr hndvd_p).pow_right _
  · exact (hℓ.coprime_iff_not_dvd).mpr hndvd_pm1

/-- `Nat.Coprime a b`이고 `1 ≤ b`이면 `a * d ≡ 1 [MOD b]`인 자연수 `d ≥ 1`이 존재한다! -/
private lemma exists_nat_mul_mod_eq_one {a b : ℕ} (hcop : Nat.Coprime a b) (hb : 1 ≤ b) :
    ∃ d : ℕ, 1 ≤ d ∧ (a * d) % b = 1 % b := by
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [hcop.gcd_eq_one] at hg
  -- a * gcdA + b * gcdB = 1 (in ℤ). Shift gcdA by a multiple of b to get d ≥ 1!
  set k : ℤ := a.gcdA b
  set t : ℤ := |k| + 1
  have ht_pos : (0 : ℤ) < k + t * (b : ℤ) := by
    have hb1 : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hneg : -|k| ≤ k := neg_abs_le k
    dsimp only [t]; nlinarith only [hneg, hb1, abs_nonneg k]
  set d : ℕ := (k + t * (b : ℤ)).toNat
  have hd_eq : (d : ℤ) = k + t * (b : ℤ) := Int.toNat_of_nonneg ht_pos.le
  have hd_pos : 1 ≤ d := by omega
  refine ⟨d, hd_pos, ?_⟩
  have hdvd : (b : ℤ) ∣ ((a : ℤ) * (d : ℤ) - 1) := by
    refine ⟨(a : ℤ) * t - a.gcdB b, ?_⟩
    have hg1 : (1 : ℤ) = (a : ℤ) * k + (b : ℤ) * a.gcdB b := by exact_mod_cast hg
    rw [hd_eq]; linarith only [hg1]
  have hmod_z : ((a * d : ℕ) : ℤ) % (b : ℤ) = (1 : ℤ) % (b : ℤ) := by
    have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (by push_cast; exact hdvd))
    exact h1
  exact_mod_cast hmod_z

/-- `z ∈ ZMod (p ^ M)`가 단위원이고 `(ℓ * d) % totient = 1 % totient`이면 `z ^ (ℓ * d) = z`! -/
private lemma zmod_unit_pow_mul_eq_self {p ℓ M d : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hd : 1 ≤ d) (hmod : (ℓ * d) % (p ^ M).totient = 1 % (p ^ M).totient)
    (z : ZMod (p ^ M)) (hz : IsUnit z) :
    z ^ (ℓ * d) = z := by
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  rcases hz with ⟨u, rfl⟩
  have htot_one : (u : ZMod (p ^ M)) ^ (p ^ M).totient = 1 := by
    rw [← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  by_cases ht1 : (p ^ M).totient = 1
  · rw [ht1, pow_one] at htot_one
    rw [htot_one, one_pow]
  · have htot_pos : 1 ≤ (p ^ M).totient := Nat.totient_pos.mpr (pow_pos hp.pos M)
    have h1m : 1 % (p ^ M).totient = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m] at hmod
    have hdiv := Nat.div_add_mod (ℓ * d) (p ^ M).totient
    have hld_eq : ℓ * d = (p ^ M).totient * ((ℓ * d) / (p ^ M).totient) + 1 := by omega
    rw [hld_eq, pow_add, pow_mul, pow_one, htot_one, one_pow, one_mul]

/-- **보조정리 28A.2 (`exists_coprime_pow_root_mod`)**:
`p ∤ q`, `ℓ ∤ p`, `ℓ ∤ (p - 1)`이면 임의의 `M ≥ 1`에 대해
`p ∤ r`이고 `(p : ℤ)^M ∣ ((r : ℤ)^ℓ - (q : ℤ))`인 자연수 `r`이 존재한다! -/
theorem exists_coprime_pow_root_mod {p ℓ M q : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hndvd_p : ¬ ℓ ∣ p) (hndvd_pm1 : ¬ ℓ ∣ (p - 1)) (hM : 1 ≤ M) (hq : ¬ p ∣ q) :
    ∃ r : ℕ, ¬ p ∣ r ∧ ((p : ℤ) ^ M) ∣ ((r : ℤ) ^ ℓ - (q : ℤ)) := by
  have hcop_tot := coprime_totient_prime_pow hp hℓ hndvd_p hndvd_pm1 hM
  have htot_pos : 1 ≤ (p ^ M).totient := Nat.totient_pos.mpr (pow_pos hp.pos M)
  obtain ⟨d, hd_pos, hmod⟩ := exists_nat_mul_mod_eq_one hcop_tot htot_pos
  refine ⟨q ^ d, fun h => hq (hp.dvd_of_dvd_pow h), ?_⟩
  have hcop_q : Nat.Coprime q (p ^ M) := ((hp.coprime_iff_not_dvd).mpr hq).symm.pow_right M
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hq_unit : IsUnit ((q : ZMod (p ^ M))) := (ZMod.isUnit_iff_coprime q (p ^ M)).mpr hcop_q
  have hzmod : ((q : ZMod (p ^ M)) ^ d) ^ ℓ = (q : ZMod (p ^ M)) := by
    rw [← pow_mul, mul_comm d ℓ]
    exact zmod_unit_pow_mul_eq_self hp hℓ hd_pos hmod _ hq_unit
  have hz_sub : ((((q ^ d : ℕ) : ℤ) ^ ℓ - (q : ℤ) : ℤ) : ZMod (p ^ M)) = 0 := by
    push_cast; exact sub_eq_zero.mpr hzmod
  have hdvd_nat := (ZMod.intCast_zmod_eq_zero_iff_dvd (((q ^ d : ℕ) : ℤ) ^ ℓ - (q : ℤ)) (p ^ M)).mp hz_sub
  push_cast at hdvd_nat; exact hdvd_nat

/-- **보조정리 28A.3 (정수 ℓ-제곱 단사성 mod `p^M`)**:
`p ∤ x`, `p ∤ y`, `ℓ ∤ p(p-1)`이고 `(p : ℤ)^M ∣ (x^ℓ - y^ℓ)`이면 `(p : ℤ)^M ∣ (x - y)`! -/
theorem int_dvd_sub_of_pow_coprime_dvd {p ℓ M : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hndvd_p : ¬ ℓ ∣ p) (hndvd_pm1 : ¬ ℓ ∣ (p - 1)) (hM : 1 ≤ M)
    {x y : ℤ} (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y)
    (hdvd : ((p : ℤ) ^ M) ∣ (x ^ ℓ - y ^ ℓ)) :
    ((p : ℤ) ^ M) ∣ (x - y) := by
  have hcop_tot := coprime_totient_prime_pow hp hℓ hndvd_p hndvd_pm1 hM
  have htot_pos : 1 ≤ (p ^ M).totient := Nat.totient_pos.mpr (pow_pos hp.pos M)
  obtain ⟨d, hd_pos, hmod⟩ := exists_nat_mul_mod_eq_one hcop_tot htot_pos
  haveI : NeZero (p ^ M) := ⟨(pow_pos hp.pos M).ne'⟩
  have hunit_of_ndvd : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → IsUnit (z : ZMod (p ^ M)) := fun z hz => by
    have hpm_pos : (0 : ℤ) < ((p ^ M : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos M
    have hnn : 0 ≤ z % ((p ^ M : ℕ) : ℤ) := Int.emod_nonneg z hpm_pos.ne'
    set zn : ℕ := (z % ((p ^ M : ℕ) : ℤ)).toNat
    have hzn_eq : (zn : ℤ) = z % ((p ^ M : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    have hzn_zmod : (z : ZMod (p ^ M)) = (zn : ZMod (p ^ M)) := by
      have hdvd_diff : ((p ^ M : ℕ) : ℤ) ∣ (z - (zn : ℤ)) := by
        rw [hzn_eq]
        exact ⟨z / ((p ^ M : ℕ) : ℤ), by have := Int.emod_add_mul_ediv z ((p ^ M : ℕ) : ℤ); linarith only [this]⟩
      have h0 : ((z - (zn : ℤ) : ℤ) : ZMod (p ^ M)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_diff
      push_cast at h0; exact sub_eq_zero.mp h0
    have hzn_ndvd : ¬ p ∣ zn := fun h => by
      have hp_dvd_pm : (p : ℤ) ∣ ((p ^ M : ℕ) : ℤ) := by
        have : p ∣ p ^ M := dvd_pow_self p (by omega)
        exact_mod_cast this
      have h1 : (p : ℤ) ∣ (zn : ℤ) := by exact_mod_cast h
      rw [hzn_eq] at h1
      have hdiv := Int.emod_add_mul_ediv z ((p ^ M : ℕ) : ℤ)
      have hz_dvd : (p : ℤ) ∣ z := by
        rw [← hdiv]
        exact dvd_add h1 (dvd_mul_of_dvd_left hp_dvd_pm _)
      exact hz hz_dvd
    rw [hzn_zmod]
    exact (ZMod.isUnit_iff_coprime zn (p ^ M)).mpr (((hp.coprime_iff_not_dvd).mpr hzn_ndvd).symm.pow_right M)
  have hcop_x : IsUnit (x : ZMod (p ^ M)) := hunit_of_ndvd x hx
  have hcop_y : IsUnit (y : ZMod (p ^ M)) := hunit_of_ndvd y hy
  have hpow_eq : (x : ZMod (p ^ M)) ^ ℓ = (y : ZMod (p ^ M)) ^ ℓ := by
    have hz : ((x ^ ℓ - y ^ ℓ : ℤ) : ZMod (p ^ M)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ ℓ - y ^ ℓ) (p ^ M)).mpr (by push_cast; exact hdvd)
    push_cast at hz; exact sub_eq_zero.mp hz
  have hxy_zmod : (x : ZMod (p ^ M)) = (y : ZMod (p ^ M)) := by
    calc (x : ZMod (p ^ M)) = (x : ZMod (p ^ M)) ^ (ℓ * d) :=
            (zmod_unit_pow_mul_eq_self hp hℓ hd_pos hmod _ hcop_x).symm
      _ = ((x : ZMod (p ^ M)) ^ ℓ) ^ d := pow_mul _ _ _
      _ = ((y : ZMod (p ^ M)) ^ ℓ) ^ d := by rw [hpow_eq]
      _ = (y : ZMod (p ^ M)) ^ (ℓ * d) := (pow_mul _ _ _).symm
      _ = (y : ZMod (p ^ M)) := zmod_unit_pow_mul_eq_self hp hℓ hd_pos hmod _ hcop_y
  have hsub0 : ((x - y : ℤ) : ZMod (p ^ M)) = 0 := by push_cast; exact sub_eq_zero.mpr hxy_zmod
  have hres := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (p ^ M)).mp hsub0
  push_cast at hres; exact hres

/-- **보조정리 28A.4 (유리수 ℓ-제곱 단사성 `valGe_sub_of_pow_coprime_valGe`)**:
`x, y ∈ ℚ`가 `p`-진 단위원(`ValGe p 0 x`, `ValGe p 0 y`, `x ≠ 0`, `y ≠ 0`, `ValGe p 0 x⁻¹`, `ValGe p 0 y⁻¹`)이고
`ValGe p M (x ^ ℓ - y ^ ℓ)`이면 `ValGe p M (x - y)`! -/
theorem valGe_sub_of_pow_coprime_valGe {p ℓ M : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hndvd_p : ¬ ℓ ∣ p) (hndvd_pm1 : ¬ ℓ ∣ (p - 1)) (hM : 1 ≤ M)
    {x y : ℚ} (hx0 : ValGe p 0 x) (hy0 : ValGe p 0 y)
    (hx_inv : ValGe p 0 x⁻¹) (hy_inv : ValGe p 0 y⁻¹)
    (hx_ne : x ≠ 0) (hy_ne : y ≠ 0)
    (hpow : ValGe p (M : ℤ) (x ^ ℓ - y ^ ℓ)) :
    ValGe p (M : ℤ) (x - y) := by
  have hp : p.Prime := Fact.out
  have hval_rat_split : ∀ z : ℚ, z ≠ 0 →
      padicValRat p z = (padicValInt p z.num : ℤ) - (padicValNat p z.den : ℤ) := fun z hz => by
    have hnum_ne : (z.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hz)
    have hden_ne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    conv_lhs => rw [← Rat.num_div_den z]
    rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
  have h1_le_mult : ∀ m : ℕ, m ≠ 0 → p ∣ m → 1 ≤ padicValNat p m := fun m hm0 hdvd => by
    rw [← Nat.factorization_def m hp]
    exact (hp.dvd_iff_one_le_factorization hm0).mp hdvd
  have hxd_ndvd : ¬ p ∣ x.den := by
    intro h
    have hle : 1 ≤ padicValNat p x.den := h1_le_mult x.den x.den_nz h
    rcases hx0 with h0 | hval
    · exact hx_ne h0
    · have hnum_cop : ¬ p ∣ x.num.natAbs := fun hn =>
        hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hn h)
      have hnum0 : padicValNat p x.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnum_cop
      rw [hval_rat_split x hx_ne, padicValInt, hnum0] at hval
      omega
  have hyd_ndvd : ¬ p ∣ y.den := by
    intro h
    have hle : 1 ≤ padicValNat p y.den := h1_le_mult y.den y.den_nz h
    rcases hy0 with h0 | hval
    · exact hy_ne h0
    · have hnum_cop : ¬ p ∣ y.num.natAbs := fun hn =>
        hp.not_dvd_one (y.reduced ▸ Nat.dvd_gcd hn h)
      have hnum0 : padicValNat p y.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hnum_cop
      rw [hval_rat_split y hy_ne, padicValInt, hnum0] at hval
      omega
  have hxn_ndvd : ¬ (p : ℤ) ∣ x.num := by
    intro h
    have hnat : p ∣ x.num.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr h
    have hle : 1 ≤ padicValInt p x.num := by
      rw [padicValInt]
      exact h1_le_mult x.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx_ne)) hnat
    rcases hx_inv with h0 | hval
    · exact inv_ne_zero hx_ne h0
    · rw [padicValRat.inv, hval_rat_split x hx_ne] at hval
      have hd0 : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hxd_ndvd
      rw [hd0] at hval; omega
  have hyn_ndvd : ¬ (p : ℤ) ∣ y.num := by
    intro h
    have hnat : p ∣ y.num.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr h
    have hle : 1 ≤ padicValInt p y.num := by
      rw [padicValInt]
      exact h1_le_mult y.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy_ne)) hnat
    rcases hy_inv with h0 | hval
    · exact inv_ne_zero hy_ne h0
    · rw [padicValRat.inv, hval_rat_split y hy_ne] at hval
      have hd0 : padicValNat p y.den = 0 := padicValNat.eq_zero_of_not_dvd hyd_ndvd
      rw [hd0] at hval; omega
  set X : ℤ := x.num * (y.den : ℤ)
  set Y : ℤ := y.num * (x.den : ℤ)
  have hX_ndvd : ¬ (p : ℤ) ∣ X := fun h => by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h2
    · exact hxn_ndvd h1
    · exact hyd_ndvd (by exact_mod_cast h2)
  have hY_ndvd : ¬ (p : ℤ) ∣ Y := fun h => by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h2
    · exact hyn_ndvd h1
    · exact hxd_ndvd (by exact_mod_cast h2)
  have hxd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hpow_int : ((X ^ ℓ - Y ^ ℓ : ℤ) : ℚ) =
      (x.den : ℚ) ^ ℓ * (y.den : ℚ) ^ ℓ * (x ^ ℓ - y ^ ℓ) := by
    dsimp only [X, Y]
    push_cast
    rw [mul_pow, mul_pow]
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    conv_rhs => arg 2; rw [hx_eq, hy_eq]
    rw [div_pow, div_pow]
    field_simp [hxd_ne, hyd_ne]
  have hval_int : ValGe p (M : ℤ) ((X ^ ℓ - Y ^ ℓ : ℤ) : ℚ) := by
    rw [hpow_int]
    have h1 := valGe_mul (valGe_mul (valGe_pow (valGe_nat_zero x.den) ℓ)
      (valGe_pow (valGe_nat_zero y.den) ℓ)) hpow
    simpa using h1
  have hdvd_pow : ((p : ℤ) ^ M) ∣ (X ^ ℓ - Y ^ ℓ) := dvd_int_of_valGe hval_int
  have hdvd_sub : ((p : ℤ) ^ M) ∣ (X - Y) :=
    int_dvd_sub_of_pow_coprime_dvd hp hℓ hndvd_p hndvd_pm1 hM hX_ndvd hY_ndvd hdvd_pow
  have hxy_eq : x - y = ((X - Y : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    dsimp only [X, Y]
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    conv_lhs => rw [hx_eq, hy_eq]
    push_cast; field_simp [hxd_ne, hyd_ne]
  rw [hxy_eq]
  have hnum_val : ValGe p (M : ℤ) ((X - Y : ℤ) : ℚ) := valGe_int_of_dvd hdvd_sub
  have hden_ndvd : ¬ p ∣ (x.den * y.den) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hxd_ndvd h1
    · exact hyd_ndvd h2
  have hdiv := valGe_div_nat (p := p) (Nat.mul_ne_zero x.den_nz y.den_nz) hnum_val
  have hmult0 : padicValNat p (x.den * y.den) = 0 := padicValNat.eq_zero_of_not_dvd hden_ndvd
  rw [hmult0] at hdiv
  simpa using hdiv

/-! ## 3. 정수 곱셈행렬 `radMat`의 $p$-진 가분성 및 복소 고유값 분해 -/

/-- `n`-변수 `ℓ`-제곱근 기저 인덱스: `Fin n → Fin ℓ` (크기 `ℓ^n`). -/
abbrev RadIdx (n ℓ : ℕ) := Fin n → Fin ℓ

/-- 인덱스 차 `(δ - γ) mod ℓ` (`Fin ℓ` 값). -/
def radSub {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) : RadIdx n ℓ :=
  fun i => ⟨if (γ i).val ≤ (δ i).val then (δ i).val - (γ i).val else (δ i).val + ℓ - (γ i).val, by
    split_ifs with h
    · have := (δ i).isLt; omega
    · have := (δ i).isLt; have := (γ i).isLt; omega⟩

/-- 인덱스 합 `(ε + γ) mod ℓ` (`Fin ℓ` 값). -/
def radAdd {n ℓ : ℕ} (hℓ : 0 < ℓ) (ε γ : RadIdx n ℓ) : RadIdx n ℓ :=
  fun i => ⟨((ε i).val + (γ i).val) % ℓ, Nat.mod_lt _ hℓ⟩

/-- 올림(carry) 지시자: `δ i < γ i`이면 1, 아니면 0. -/
def radCarry {n ℓ : ℕ} (δ γ : RadIdx n ℓ) (i : Fin n) : ℕ :=
  if (δ i).val < (γ i).val then 1 else 0

lemma radSub_add_eq {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) (i : Fin n) :
    (radSub hℓ δ γ i).val + (γ i).val = (δ i).val + ℓ * radCarry δ γ i := by
  dsimp only [radSub, radCarry]
  split_ifs <;> omega

lemma radAdd_radSub {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) :
    radAdd hℓ (radSub hℓ δ γ) γ = δ := by
  funext i; apply Fin.ext
  have h := radSub_add_eq hℓ δ γ i
  dsimp only [radAdd]; rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (δ i).isLt]

lemma radSub_radAdd {n ℓ : ℕ} (hℓ : 0 < ℓ) (ε γ : RadIdx n ℓ) :
    radSub hℓ (radAdd hℓ ε γ) γ = ε := by
  funext i; apply Fin.ext
  have hε := (ε i).isLt; have hγ := (γ i).isLt
  change (if (γ i).val ≤ ((ε i).val + (γ i).val) % ℓ
    then ((ε i).val + (γ i).val) % ℓ - (γ i).val
    else ((ε i).val + (γ i).val) % ℓ + ℓ - (γ i).val) = (ε i).val
  by_cases hlt : (ε i).val + (γ i).val < ℓ
  · have hmod : ((ε i).val + (γ i).val) % ℓ = (ε i).val + (γ i).val := Nat.mod_eq_of_lt hlt
    rw [hmod, if_pos (by omega)]; omega
  · have hmod : ((ε i).val + (γ i).val) % ℓ = (ε i).val + (γ i).val - ℓ := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, if_neg (by omega)]; omega

/-- `ℤ[X_0, ..., X_{n-1}] / (X_i^ℓ - q_i)`에서 `∑ ε, c ε * X^ε` 곱셈의 `ℓ^n × ℓ^n` 정수 행렬! -/
def radMat {n ℓ : ℕ} (hℓ : 0 < ℓ) (q : Fin n → ℕ) (c : RadIdx n ℓ → ℤ) :
    Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℤ :=
  fun δ γ => c (radSub hℓ δ γ) * ∏ i : Fin n, (q i : ℤ) ^ (radCarry δ γ i)

/-- **정리 28A.5 (`radMat_padic_dvd`, 정수 곱셈행렬의 $p$-진 가분성)**:
정수 `r : Fin n → ℤ`가 모든 `i`에 대해 `(p : ℤ)^M ∣ (r i ^ ℓ - q i)`를 만족하고,
`(p : ℤ)^M ∣ (∑ ε, c ε * ∏ i, (r i)^(ε i))`이면:
**`(p : ℤ)^M ∣ (radMat hℓ q c).det`**! -/
theorem radMat_padic_dvd {n ℓ p M : ℕ} (hℓ : 0 < ℓ)
    {q : Fin n → ℕ} {c : RadIdx n ℓ → ℤ} {r : Fin n → ℤ}
    (hr_pow : ∀ i : Fin n, ((p : ℤ) ^ M) ∣ (r i ^ ℓ - (q i : ℤ)))
    (heval : ((p : ℤ) ^ M) ∣ (∑ ε : RadIdx n ℓ, c ε * ∏ i : Fin n, (r i) ^ (ε i).val)) :
    ((p : ℤ) ^ M) ∣ (radMat hℓ q c).det := by
  let v : RadIdx n ℓ → ℤ := fun δ => ∏ i : Fin n, (r i) ^ (δ i).val
  -- 1) 모든 γ에 대해 (vᵀ * radMat) γ = ∑ δ, v δ * radMat δ γ ≡ (∑ ε, c ε * v ε) * v γ ≡ 0 (mod p^M)!
  have hrow_dvd : ∀ γ : RadIdx n ℓ,
      ((p : ℤ) ^ M) ∣ (∑ δ : RadIdx n ℓ, v δ * radMat hℓ q c δ γ) := by
    intro γ
    -- 각 δ에서 v δ * ∏ q_i^(carry δ γ i) ≡ v (radSub δ γ) * v γ (mod p^M)
    have hterm_diff : ∀ δ : RadIdx n ℓ,
        ((p : ℤ) ^ M) ∣ (v δ * (∏ i : Fin n, (q i : ℤ) ^ (radCarry δ γ i)) -
          v (radSub hℓ δ γ) * v γ) := by
      intro δ
      have hprod_eq : v (radSub hℓ δ γ) * v γ =
          ∏ i : Fin n, ((r i) ^ (δ i).val * ((r i) ^ ℓ) ^ (radCarry δ γ i)) := by
        dsimp only [v]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add, ← pow_mul, ← pow_add, radSub_add_eq hℓ δ γ i]
      have hlhs_eq : v δ * (∏ i : Fin n, (q i : ℤ) ^ (radCarry δ γ i)) =
          ∏ i : Fin n, ((r i) ^ (δ i).val * (q i : ℤ) ^ (radCarry δ γ i)) := by
        dsimp only [v]; rw [← Finset.prod_mul_distrib]
      rw [hlhs_eq, hprod_eq]
      -- ∏ a_i - ∏ b_i 가 p^M 의 배수 (각 i 에서 p^M ∣ a_i - b_i)
      have hfac_dvd : ∀ i : Fin n, ((p : ℤ) ^ M) ∣
          ((r i) ^ (δ i).val * (q i : ℤ) ^ (radCarry δ γ i) -
           (r i) ^ (δ i).val * ((r i) ^ ℓ) ^ (radCarry δ γ i)) := fun i => by
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        dsimp only [radCarry]
        split_ifs
        · simp only [pow_one]
          have := dvd_neg.mpr (hr_pow i)
          rwa [neg_sub] at this
        · simp
      -- Finset.prod 차분 가분성 보조귀납
      have hprod_dvd : ∀ (s : Finset (Fin n)) (a b : Fin n → ℤ),
          (∀ i ∈ s, ((p : ℤ) ^ M) ∣ (a i - b i)) →
          ((p : ℤ) ^ M) ∣ (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _ _ _; simp
        | insert x s hxs ih =>
          intro a b hab
          rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
          have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
              (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
          rw [hsplit]
          exact dvd_add (dvd_mul_of_dvd_left (hab x (Finset.mem_insert_self x s)) _)
            (dvd_mul_of_dvd_right (ih a b fun i hi => hab i (Finset.mem_insert_of_mem hi)) _)
      exact hprod_dvd Finset.univ _ _ fun i _ => hfac_dvd i
    -- ∑ δ, c (radSub δ γ) * v (radSub δ γ) * v γ = (∑ ε, c ε * v ε) * v γ
    have hsum_eq : ∑ δ : RadIdx n ℓ, c (radSub hℓ δ γ) * (v (radSub hℓ δ γ) * v γ) =
        (∑ ε : RadIdx n ℓ, c ε * v ε) * v γ := by
      rw [Finset.sum_mul]
      refine Finset.sum_equiv
        { toFun := fun δ => radSub hℓ δ γ
          invFun := fun ε => radAdd hℓ ε γ
          left_inv := fun δ => radAdd_radSub hℓ δ γ
          right_inv := fun ε => radSub_radAdd hℓ ε γ }
        (fun _ => by simp) (fun δ _ => by dsimp; ring)
    have hdiff_sum : ((p : ℤ) ^ M) ∣
        ((∑ δ : RadIdx n ℓ, v δ * radMat hℓ q c δ γ) - (∑ ε : RadIdx n ℓ, c ε * v ε) * v γ) := by
      rw [← hsum_eq, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun δ _ => ?_
      dsimp only [radMat]
      have hrew : v δ * (c (radSub hℓ δ γ) * ∏ i : Fin n, (q i : ℤ) ^ radCarry δ γ i) -
          c (radSub hℓ δ γ) * (v (radSub hℓ δ γ) * v γ) =
          c (radSub hℓ δ γ) * (v δ * (∏ i : Fin n, (q i : ℤ) ^ radCarry δ γ i) -
            v (radSub hℓ δ γ) * v γ) := by ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (hterm_diff δ) _
    have hmain : ((p : ℤ) ^ M) ∣ ((∑ ε : RadIdx n ℓ, c ε * v ε) * v γ) :=
      dvd_mul_of_dvd_left heval _
    have hadd := dvd_add hdiff_sum hmain
    rwa [sub_add_cancel] at hadd
  -- 2) adjugate 항등식: ∑ γ, (∑ δ, v δ * M δ γ) * (adj M) γ 0 = det M * v 0 = det M!
  let z0 : RadIdx n ℓ := fun _ => ⟨0, hℓ⟩
  have hv0 : v z0 = 1 := by dsimp only [v, z0]; simp
  have hadj_id : ∑ γ : RadIdx n ℓ, (∑ δ : RadIdx n ℓ, v δ * radMat hℓ q c δ γ) *
      (radMat hℓ q c).adjugate γ z0 = (radMat hℓ q c).det := by
    calc ∑ γ : RadIdx n ℓ, (∑ δ : RadIdx n ℓ, v δ * radMat hℓ q c δ γ) *
            (radMat hℓ q c).adjugate γ z0
        = ∑ γ : RadIdx n ℓ, ∑ δ : RadIdx n ℓ,
            v δ * (radMat hℓ q c δ γ * (radMat hℓ q c).adjugate γ z0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun δ _ => by ring
      _ = ∑ δ : RadIdx n ℓ, v δ *
            ∑ γ : RadIdx n ℓ, radMat hℓ q c δ γ * (radMat hℓ q c).adjugate γ z0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ δ : RadIdx n ℓ, v δ * ((radMat hℓ q c * (radMat hℓ q c).adjugate) δ z0) := rfl
      _ = ∑ δ : RadIdx n ℓ, v δ * (((radMat hℓ q c).det • (1 : Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℤ)) δ z0) := by
          rw [Matrix.mul_adjugate]
      _ = v z0 * (radMat hℓ q c).det := by
          rw [Finset.sum_eq_single z0]
          · simp [Matrix.one_apply]
          · intro δ _ hne; simp [Matrix.one_apply, hne]
          · intro h; exact absurd (Finset.mem_univ z0) h
      _ = (radMat hℓ q c).det := by rw [hv0, one_mul]
  rw [← hadj_id]
  exact Finset.dvd_sum fun γ _ => dvd_mul_of_dvd_left (hrow_dvd γ) _

/-- 복소 원시 ℓ-제곱근 `ζ_ℓ = exp(2πi / ℓ)`! -/
noncomputable def radZeta (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

/-- 복소 켤레 고유값 `λ_a(c) = ∑ ε, c ε * ∏ i, (ζ^{a i} * q_i^{1/ℓ})^{ε i}`! -/
noncomputable def radEigenval {n ℓ : ℕ} (q : Fin n → ℕ) (c : RadIdx n ℓ → ℤ)
    (a : RadIdx n ℓ) : ℂ :=
  ∑ ε : RadIdx n ℓ, (c ε : ℂ) *
    ∏ i : Fin n, (radZeta ℓ ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val

/-- **정리 28A.6 (`radMat_det_eq_prod_complex`, 복소 고유값 분해)**:
모든 `q i ≥ 1`과 `ℓ ≥ 1`에 대해:
**`((radMat hℓ q c).det : ℂ) = ∏ a : RadIdx n ℓ, radEigenval q c a`**! -/
theorem radMat_det_eq_prod_complex {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {q : Fin n → ℕ} (hq_pos : ∀ i, 0 < q i) (c : RadIdx n ℓ → ℤ) :
    ((radMat hℓ q c).det : ℂ) = ∏ a : RadIdx n ℓ, radEigenval q c a := by
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ (by omega)
  have hζ_pow : radZeta ℓ ^ ℓ = 1 := hζ.pow_eq_one
  have hζ_ne : radZeta ℓ ≠ 0 := hζ.ne_zero (by omega)
  let root_r : Fin n → ℝ := fun i => (q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))
  have hroot_pos : ∀ i, 0 < root_r i := fun i =>
    Real.rpow_pos_of_pos (by exact_mod_cast hq_pos i) _
  have hroot_pow : ∀ i, (root_r i : ℂ) ^ ℓ = (q i : ℂ) := fun i => by
    have hr : root_r i ^ ℓ = (q i : ℝ) := by
      dsimp only [root_r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hq_pos i).le)]
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hℓne, Real.rpow_one]
    exact_mod_cast hr
  -- 행렬 V_{a, δ} = ∏ i, (ζ^{a i} * root_r i)^{δ i}, W_{δ, b} = (1 / ℓ^n) * ∏ i, (ζ^{a i} * root_r i)^{-δ i}
  let V : Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℂ :=
    fun a δ => ∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val
  let W : Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℂ :=
    fun δ b => ((ℓ : ℂ) ^ n)⁻¹ *
      ∏ i : Fin n, ((radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val
  -- 1) V * W = 1 ⇒ det V ≠ 0!
  have hVW : V * W = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum_prod : ∑ δ : RadIdx n ℓ, V a δ * W δ b =
        ((ℓ : ℂ) ^ n)⁻¹ *
          ∏ i : Fin n, ∑ k : Fin ℓ, (radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹) ^ k.val := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      dsimp only [V, W]
      have hrew : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
          (((ℓ : ℂ) ^ n)⁻¹ * ∏ i : Fin n, ((radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val) =
          ((ℓ : ℂ) ^ n)⁻¹ * ∏ i : Fin n,
            ((radZeta ℓ ^ (a i).val * (root_r i : ℂ)) * (radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val := by
        rw [← mul_assoc, mul_comm _ (((ℓ : ℂ) ^ n)⁻¹), mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => (mul_pow _ _ _).symm
      rw [hrew]; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hri_ne : (root_r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hroot_pos i).ne'
      have hzb_ne : radZeta ℓ ^ (b i).val ≠ 0 := pow_ne_zero _ hζ_ne
      congr 1
      rw [mul_inv]; field_simp [hri_ne, hzb_ne]
    rw [hsum_prod]
    have h1d : ∀ i : Fin n,
        ∑ k : Fin ℓ, (radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹) ^ k.val =
        if a i = b i then (ℓ : ℂ) else 0 := fun i => by
      by_cases hab : a i = b i
      · rw [if_pos hab, hab, mul_inv_cancel₀ (pow_ne_zero _ hζ_ne)]
        simp
      · rw [if_neg hab]
        set z : ℂ := radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹
        have hz_ne1 : z ≠ 1 := by
          intro h1
          have heq : radZeta ℓ ^ (a i).val = radZeta ℓ ^ (b i).val := by
            have := mul_inv_eq_one₀ (pow_ne_zero _ hζ_ne) |>.mp h1
            exact this
          exact hab (Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr (a i).isLt)
            (Finset.mem_range.mpr (b i).isLt) heq))
        have hz_pow : z ^ ℓ = 1 := by
          dsimp only [z]
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ ℓ, mul_comm _ ℓ, pow_mul, pow_mul, hζ_pow, one_pow, one_pow, inv_one, mul_one]
        have hgeom : (∑ k : Fin ℓ, z ^ k.val) * (z - 1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), geom_sum_mul, hz_pow, sub_self]
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)
    simp_rw [h1d]
    by_cases hab : a = b
    · rw [if_pos hab, hab]
      simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
    · rw [if_neg hab]
      have ⟨i₀, hi₀⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
      have hprod0 : (∏ i : Fin n, if a i = b i then (ℓ : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
      rw [hprod0, mul_zero]
  have hdetV_ne : V.det ≠ 0 := by
    intro h0
    have h1 : (V * W).det = 1 := by rw [hVW, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  -- 2) V * (radMat.map Int.cast) = diagonal (radEigenval q c) * V
  have hdiag : V * (radMat hℓ q c).map (Int.cast : ℤ → ℂ) =
      Matrix.diagonal (radEigenval q c) * V := by
    ext a γ
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    dsimp only [radEigenval]
    rw [Finset.sum_mul]
    refine Finset.sum_equiv
      { toFun := fun δ => radSub hℓ δ γ
        invFun := fun ε => radAdd hℓ ε γ
        left_inv := fun δ => radAdd_radSub hℓ δ γ
        right_inv := fun ε => radSub_radAdd hℓ ε γ }
      (fun _ => by simp) (fun δ _ => ?_)
    dsimp only [V, radMat, Matrix.map_apply]
    push_cast
    have hprod_eq : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
        (∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i) =
        (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (radSub hℓ δ γ i).val) *
        (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (γ i).val) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, radSub_add_eq hℓ δ γ i, pow_add, pow_mul]
      congr 1
      have hbase : (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ ℓ = (q i : ℂ) := by
        rw [mul_pow, ← pow_mul, mul_comm (a i).val ℓ, pow_mul, hζ_pow, one_pow, one_mul, hroot_pow i]
      rw [hbase]
    dsimp only [Equiv.coe_fn_mk]
    calc (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
            ((c (radSub hℓ δ γ) : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i)
        = (c (radSub hℓ δ γ) : ℂ) *
            ((∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
             (∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i)) := by ring
      _ = (c (radSub hℓ δ γ) : ℂ) *
            ((∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (radSub hℓ δ γ i).val) *
             (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (γ i).val)) := by rw [hprod_eq]
      _ = _ := by ring
  -- 3) 양변 행렬식 취해 det V 소거!
  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ a, radEigenval q c a)] at hdet_eq
  have hmap : ((radMat hℓ q c).map (Int.cast : ℤ → ℂ)).det = ((radMat hℓ q c).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) (radMat hℓ q c)).symm
  rw [hmap] at hdet_eq
  exact mul_left_cancel₀ hdetV_ne hdet_eq

/-! ## 4. 소수 ℓ-제곱근에 대한 Besicovitch 비소멸 정리 (`besicovitch_prime_root_det_ne_zero`) -/

private lemma finset_sum_coeff' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

/-- `ℚ(ζ_ℓ)`의 기저 표현: `P : Fin (ℓ - 1) → ℚ`을 `∑ j, P j * ζ^j ∈ ℂ`로 사상한다. -/
private noncomputable def evalZeta (ℓ : ℕ) (P : Fin (ℓ - 1) → ℚ) : ℂ :=
  ∑ j : Fin (ℓ - 1), (P j : ℂ) * radZeta ℓ ^ j.val

/-- `evalZeta ℓ P = 0 ↔ P = 0` (`Polynomial.cyclotomic.irreducible_rat`!). -/
private lemma evalZeta_eq_zero_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (P : Fin (ℓ - 1) → ℚ) :
    evalZeta ℓ P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    let f : ℚ[X] := ∑ j : Fin (ℓ - 1), Polynomial.C (P j) * Polynomial.X ^ j.val
    have hdeg_f : f.natDegree < ℓ - 1 ∨ f = 0 := by
      by_cases hf0 : f = 0
      · exact Or.inr hf0
      · left
        have hle : ∀ k ≥ ℓ - 1, f.coeff k = 0 := fun k hk => by
          dsimp only [f]
          rw [finset_sum_coeff']
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ j.val := by have := j.isLt; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        by_contra hge
        have hlc := hle f.natDegree (by omega)
        exact hf0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have haeval_f : Polynomial.aeval (radZeta ℓ) f = 0 := by
      dsimp only [f]
      rw [map_sum]
      have heq : ∑ j : Fin (ℓ - 1), Polynomial.aeval (radZeta ℓ) (Polynomial.C (P j) * Polynomial.X ^ j.val) =
          evalZeta ℓ P := by
        dsimp only [evalZeta]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [heq]; exact h0
    have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
    have hΦ_irr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hℓ.pos
    have hΦ_deg : (Polynomial.cyclotomic ℓ ℚ).natDegree = ℓ - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
    have hΦ_eval : Polynomial.aeval (radZeta ℓ) (Polynomial.cyclotomic ℓ ℚ) = 0 := by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      rw [Polynomial.cyclotomic_prime ℚ ℓ, map_sum]
      have hgeom : (∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hne1 : radZeta ℓ ≠ 1 := hζ.ne_one hℓ.one_lt
      have hsum0 : ∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
      simpa using hsum0
    -- f = 0 이어야 한다 (아니면 gcd(f, Φ_ℓ) = 1 이므로 aeval ζ = 0 모순!)
    have hf0 : f = 0 := by
      by_contra hne
      have hnotdvd : ¬ Polynomial.cyclotomic ℓ ℚ ∣ f := fun hdvd => by
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        rw [hΦ_deg] at hle
        rcases hdeg_f with hlt | h0'
        · omega
        · exact hne h0'
      have hcop : IsCoprime (Polynomial.cyclotomic ℓ ℚ) f :=
        (hΦ_irr.coprime_iff_not_dvd).mpr hnotdvd
      rcases hcop with ⟨u, v, huv⟩
      have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) huv
      rw [map_add, map_mul, map_mul, map_one, hΦ_eval, haeval_f, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    funext j
    have hc := congrArg (fun p : ℚ[X] => p.coeff j.val) hf0
    dsimp only [f] at hc
    rw [finset_sum_coeff', Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro h; rw [h]; dsimp only [evalZeta]; simp

/-- `ℚ(ζ_ℓ)`의 원소 `x = evalZeta ℓ P`의 켤레곱(노름)은 유리수이며 `x^ℓ = r ∈ ℚ`이면
`N(x)^ℓ = r^(ℓ - 1)`을 만족한다! -/
private lemma rat_norm_zeta_pow_eq {ℓ : ℕ} (hℓ : ℓ.Prime)
    {P : Fin (ℓ - 1) → ℚ} {r : ℚ} (hr : (evalZeta ℓ P) ^ ℓ = (r : ℂ)) :
    ∃ u : ℚ, u ^ ℓ = r ^ (ℓ - 1) := by
  let f : ℚ[X] := ∑ j : Fin (ℓ - 1), Polynomial.C (P j) * Polynomial.X ^ j.val
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hΦ_dvd : Polynomial.cyclotomic ℓ ℚ ∣ (f ^ ℓ - Polynomial.C r) := by
    have hΦ_irr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hℓ.pos
    by_contra hndvd
    rcases (hΦ_irr.coprime_iff_not_dvd).mpr hndvd with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) huv
    have hΦ_eval : Polynomial.aeval (radZeta ℓ) (Polynomial.cyclotomic ℓ ℚ) = 0 := by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      rw [Polynomial.cyclotomic_prime ℚ ℓ, map_sum]
      have hgeom : (∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hsum0 : ∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
      simpa using hsum0
    have hf_eval : Polynomial.aeval (radZeta ℓ) f = evalZeta ℓ P := by
      dsimp only [f, evalZeta]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [map_add, map_mul, map_mul, map_one, hΦ_eval, mul_zero, zero_add,
        map_sub, map_pow, hf_eval, Polynomial.aeval_C, hr] at h1
    simp only [eq_ratCast, sub_self, mul_zero] at h1
    exact zero_ne_one h1
  let Φ : ℚ[X] := Polynomial.cyclotomic ℓ ℚ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic ℓ ℚ
  have hΦ_deg : Φ.natDegree = ℓ - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
  let pb := AdjoinRoot.powerBasis' hΦ_monic
  let α : AdjoinRoot Φ := AdjoinRoot.mk Φ f
  have hα_pow : α ^ ℓ = algebraMap ℚ (AdjoinRoot Φ) r := by
    dsimp only [α]
    rw [← map_pow, ← sub_eq_zero]
    have : AdjoinRoot.mk Φ (f ^ ℓ) - algebraMap ℚ (AdjoinRoot Φ) r =
        AdjoinRoot.mk Φ (f ^ ℓ - Polynomial.C r) := by
      rw [map_sub]; rfl
    rw [this, AdjoinRoot.mk_eq_zero]
    exact hΦ_dvd
  let toMat := LinearMap.toMatrixAlgEquiv pb.basis
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ := toMat (Algebra.lmul ℚ (AdjoinRoot Φ) α)
  refine ⟨M.det, ?_⟩
  have hM_pow : M ^ ℓ = toMat (Algebra.lmul ℚ (AdjoinRoot Φ) (α ^ ℓ)) := by
    dsimp only [M]
    rw [← map_pow toMat (Algebra.lmul ℚ (AdjoinRoot Φ) α) ℓ]
    congr 1
    exact (map_pow (Algebra.lmul ℚ (AdjoinRoot Φ)) α ℓ).symm
  have hM_r : toMat (Algebra.lmul ℚ (AdjoinRoot Φ) (algebraMap ℚ (AdjoinRoot Φ) r)) =
      r • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) := by
    have hlmul_r : Algebra.lmul ℚ (AdjoinRoot Φ) (algebraMap ℚ (AdjoinRoot Φ) r) =
        r • (1 : Module.End ℚ (AdjoinRoot Φ)) := by
      ext x
      change algebraMap ℚ (AdjoinRoot Φ) r * x = r • x
      exact (Algebra.smul_def r x).symm
    rw [hlmul_r, map_smul, map_one]
  calc M.det ^ ℓ = (M ^ ℓ).det := (Matrix.det_pow M ℓ).symm
    _ = (r • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ)).det := by rw [hM_pow, hα_pow, hM_r]
    _ = r ^ pb.dim := by simp [Matrix.det_smul]
    _ = r ^ (ℓ - 1) := by
        have hdim : pb.dim = ℓ - 1 := by
          dsimp only [pb]; rw [AdjoinRoot.powerBasis'_dim, hΦ_deg]
        rw [hdim]

/-- `ℚ(ζ_ℓ)`의 원소들의 곱셈이 닫혀있음 (`evalZeta`의 폐포성)! -/
private lemma evalZeta_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (P Q : Fin (ℓ - 1) → ℚ) :
    ∃ R : Fin (ℓ - 1) → ℚ, evalZeta ℓ P * evalZeta ℓ Q = evalZeta ℓ R := by
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R := fun k => by
    have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
      have hdiv := Nat.div_add_mod k ℓ
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hmod]
    by_cases hlt : k % ℓ < ℓ - 1
    · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_⟩
      dsimp only [evalZeta]
      rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
      · simp
      · intro j _ hne
        have : j.val ≠ k % ℓ := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have heq : k % ℓ = ℓ - 1 := by omega
      rw [heq]
      refine ⟨fun _ => -1, ?_⟩
      dsimp only [evalZeta]
      have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
      have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
          (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
        have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
        rwa [Nat.sub_add_cancel hℓ.pos] at h
      rw [hsplit] at hsum0
      have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
          -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hfin]
      exact eq_neg_of_add_eq_zero_right hsum0
  have hsum_rep : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ),
      (∀ i ∈ s, ∃ R : Fin (ℓ - 1) → ℚ, f i = evalZeta ℓ R) →
      ∃ R : Fin (ℓ - 1) → ℚ, ∑ i ∈ s, f i = evalZeta ℓ R := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty => intro _ _; exact ⟨0, by dsimp [evalZeta]; simp⟩
    | insert a s has ih =>
      intro f hf
      obtain ⟨Ra, hRa⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨Rs, hRs⟩ := ih f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨Ra + Rs, ?_⟩
      rw [Finset.sum_insert has, hRa, hRs]
      dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [add_mul]
  have hmul_eq : evalZeta ℓ P * evalZeta ℓ Q =
      ∑ j : Fin (ℓ - 1), ∑ k : Fin (ℓ - 1),
        (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val) := by
    dsimp only [evalZeta]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [hmul_eq]
  refine hsum_rep (Finset.univ : Finset (Fin (ℓ - 1)))
    (fun j : Fin (ℓ - 1) => ∑ k : Fin (ℓ - 1), (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val)) ?_
  intro j _
  refine hsum_rep (Finset.univ : Finset (Fin (ℓ - 1)))
    (fun k : Fin (ℓ - 1) => (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val)) ?_
  intro k _
  obtain ⟨Rjk, hRjk⟩ := hpow_rep (j.val + k.val)
  refine ⟨fun t => P j * Q k * Rjk t, ?_⟩
  have hrew : (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val) =
      ((P j * Q k : ℚ) : ℂ) * radZeta ℓ ^ (j.val + k.val) := by
    rw [pow_add]; push_cast; ring
  rw [hrew, hRjk]; dsimp only [evalZeta]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by push_cast; ring

/-- `ℚ(ζ_ℓ)`는 `ℂ`의 부분체(역원 존재)! -/
private lemma evalZeta_inv {ℓ : ℕ} (hℓ : ℓ.Prime) (P : Fin (ℓ - 1) → ℚ) (hP : P ≠ 0) :
    ∃ Q : Fin (ℓ - 1) → ℚ, evalZeta ℓ P * evalZeta ℓ Q = 1 := by
  let f : ℚ[X] := ∑ j : Fin (ℓ - 1), Polynomial.C (P j) * Polynomial.X ^ j.val
  have hf_ne : f ≠ 0 := by
    intro h0; apply hP; funext j
    have hc := congrArg (fun p : ℚ[X] => p.coeff j.val) h0
    dsimp only [f] at hc
    rw [finset_sum_coeff', Polynomial.coeff_zero, Finset.sum_eq_single j] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro k _ hkj
      have hne' : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hdeg_f : f.natDegree < ℓ - 1 := by
    have hle : ∀ k ≥ ℓ - 1, f.coeff k = 0 := fun k hk => by
      dsimp only [f]; rw [finset_sum_coeff']
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : k ≠ j.val := by have := j.isLt; omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    by_contra hge
    exact hf_ne (Polynomial.leadingCoeff_eq_zero.mp (hle f.natDegree (by omega)))
  have hΦ_irr : Irreducible (Polynomial.cyclotomic ℓ ℚ) := Polynomial.cyclotomic.irreducible_rat hℓ.pos
  have hΦ_deg : (Polynomial.cyclotomic ℓ ℚ).natDegree = ℓ - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
  have hndvd : ¬ Polynomial.cyclotomic ℓ ℚ ∣ f := fun hdvd => by
    have := Polynomial.natDegree_le_of_dvd hdvd hf_ne; omega
  rcases (hΦ_irr.coprime_iff_not_dvd).mpr hndvd with ⟨u, v, huv⟩
  set g : ℚ[X] := v %ₘ Polynomial.cyclotomic ℓ ℚ
  have hΦ_monic : (Polynomial.cyclotomic ℓ ℚ).Monic := Polynomial.cyclotomic.monic ℓ ℚ
  have hdeg_g : g.natDegree < ℓ - 1 := by
    by_cases hg0 : g = 0
    · rw [hg0, Polynomial.natDegree_zero]; have := hℓ.two_le; omega
    · have hlt := Polynomial.degree_modByMonic_lt v hΦ_monic
      rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hΦ_monic.ne_zero, hΦ_deg] at hlt
      exact_mod_cast hlt
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hΦ_eval : Polynomial.aeval (radZeta ℓ) (Polynomial.cyclotomic ℓ ℚ) = 0 := by
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    rw [Polynomial.cyclotomic_prime ℚ ℓ, map_sum]
    have hgeom : (∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i) * (radZeta ℓ - 1) = 0 := by
      rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
    have hsum0 : ∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
    simpa using hsum0
  have hv_eval : Polynomial.aeval (radZeta ℓ) v = Polynomial.aeval (radZeta ℓ) g := by
    have hdiv := Polynomial.modByMonic_add_div v (Polynomial.cyclotomic ℓ ℚ)
    have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) hdiv
    rw [map_add, map_mul, hΦ_eval, zero_mul, add_zero] at h1
    exact h1.symm
  refine ⟨fun j => g.coeff j.val, ?_⟩
  have hf_eval : Polynomial.aeval (radZeta ℓ) f = evalZeta ℓ P := by
    dsimp only [f, evalZeta]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by simp
  have hg_eval : Polynomial.aeval (radZeta ℓ) g = evalZeta ℓ (fun j => g.coeff j.val) := by
    have hgs : g = ∑ j : Fin (ℓ - 1), Polynomial.C (g.coeff j.val) * Polynomial.X ^ j.val := by
      ext k
      rw [finset_sum_coeff']
      by_cases hk : k < ℓ - 1
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        · intro j _ hne
          have hne' : k ≠ j.val := fun h => hne (Fin.ext h.symm)
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        symm; refine Finset.sum_eq_zero fun j _ => ?_
        have hne : k ≠ j.val := by have := j.isLt; omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    conv_lhs => rw [hgs]
    dsimp only [evalZeta]; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by simp
  have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) huv
  rw [map_add, map_mul, map_mul, map_one, hΦ_eval, mul_zero, zero_add, hv_eval, hf_eval, hg_eval, mul_comm] at h1
  exact h1

private lemma sum_radIdx_succ {n ℓ : ℕ} (f : RadIdx (n + 1) ℓ → ℂ) :
    ∑ ε : RadIdx (n + 1) ℓ, f ε =
      ∑ k : Fin ℓ, ∑ ε' : RadIdx n ℓ, f (Fin.snoc ε' k) := by
  let e : (RadIdx n ℓ × Fin ℓ) ≃ RadIdx (n + 1) ℓ :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ε => (fun i => ε i.castSucc, ε (Fin.last n))
      left_inv := fun ⟨ε', k⟩ => Prod.ext (funext fun i => by simp) (by simp)
      right_inv := fun ε => by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last _ _
        · exact Fin.snoc_castSucc _ _ j }
  rw [← Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type_right _

-- Capelli-Besicovitch 920-line induction over n combining cyclotomic subfields, ramification, and polynomial splitting
set_option maxHeartbeats 1600000 in
-- large inductive algebraic proof establishing ℚ(ζ_ℓ)-linear independence of ℓ-th prime roots
/-- **핵심 귀납 정리 28A.7 (`besicovitch_zeta_linear_indep`)**:
임의의 소수 `ℓ ≥ 2`와 서로 다른 소수 `q : Fin n → ℕ`에 대해,
기저 `W_ε = ∏ i, (q i : ℝ)^(ε i / ℓ)` (`ε : Fin n → Fin ℓ`)는 `ℚ(ζ_ℓ)` 위에서 선형독립이다! -/
theorem besicovitch_zeta_linear_indep {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ {n : ℕ} {q : Fin n → ℕ}, Function.Injective q → (∀ i, (q i).Prime) →
    ∀ (P : RadIdx n ℓ → Fin (ℓ - 1) → ℚ),
      (∑ ε : RadIdx n ℓ, evalZeta ℓ (P ε) *
        ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val) = 0 →
      ∀ ε, P ε = 0 := by
  intro n
  induction n with
  | zero =>
    intro q _ _ P hsum ε
    have hε0 : ε = Fin.elim0 := funext fun i => i.elim0
    have h0 : evalZeta ℓ (P ε) = 0 := by
      have : (Finset.univ : Finset (RadIdx 0 ℓ)) = {ε} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [this, Finset.sum_singleton] at hsum
      simpa using hsum
    exact (evalZeta_eq_zero_iff hℓ (P ε)).mp h0
  | succ n ih =>
    intro q hinj hprime P hsum
    let q' : Fin n → ℕ := fun i => q i.castSucc
    have hinj' : Function.Injective q' := fun i₁ i₂ h =>
      Fin.castSucc_injective n (hinj h)
    have hprime' : ∀ i : Fin n, (q' i).Prime := fun i => hprime i.castSucc
    have hqn_prime : (q (Fin.last n)).Prime := hprime (Fin.last n)
    have hqn_ne : ∀ i : Fin n, q' i ≠ q (Fin.last n) := fun i h =>
      (Fin.castSucc_lt_last i).ne (hinj h)
    let w_n : ℂ := (((q (Fin.last n) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)
    have hwn_pow : w_n ^ ℓ = (q (Fin.last n) : ℂ) := by
      have hr : ((q (Fin.last n) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q (Fin.last n) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hqn_prime.pos.le)]
        have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        rw [one_div_mul_cancel hℓne, Real.rpow_one]
      dsimp only [w_n]; exact_mod_cast hr
    let W' : RadIdx n ℓ → ℂ := fun ε =>
      ∏ i : Fin n, (((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val
    -- 1) K_n = { ∑ ε, evalZeta ℓ (C ε) * W' ε } ⊂ ℂ 를 ℂ 의 Subfield 로 구성!
    -- 원소 표현: C : RadIdx n ℓ → Fin (ℓ - 1) → ℚ ↦ evalK C := ∑ ε, evalZeta ℓ (C ε) * W' ε
    let evalK : (RadIdx n ℓ → Fin (ℓ - 1) → ℚ) → ℂ := fun C =>
      ∑ ε : RadIdx n ℓ, evalZeta ℓ (C ε) * W' ε
    have hevalK_inj : ∀ C₁ C₂, evalK C₁ = evalK C₂ → C₁ = C₂ := fun C₁ C₂ h => by
      have h0 : evalK (fun ε j => C₁ ε j - C₂ ε j) = 0 := by
        dsimp only [evalK]
        have : ∑ ε : RadIdx n ℓ, evalZeta ℓ (fun j => C₁ ε j - C₂ ε j) * W' ε =
            evalK C₁ - evalK C₂ := by
          dsimp only [evalK]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [← sub_mul]; congr 1
          dsimp only [evalZeta]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [this, h, sub_self]
      have hzero := ih hinj' hprime' (fun ε j => C₁ ε j - C₂ ε j) h0
      funext ε j
      have := congrFun (hzero ε) j
      exact sub_eq_zero.mp this
    -- evalK 는 덧셈·곱셈·스칼라(ℚ)·ζ·역원에 닫혀있다!
    let Kset : Set ℂ := Set.range evalK
    have hK_zero : (0 : ℂ) ∈ Kset := ⟨0, by dsimp [evalK, evalZeta]; simp⟩
    have hK_one : (1 : ℂ) ∈ Kset := by
      let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
      have h1 : ∃ P1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ P1 = 1 := by
        refine ⟨fun j => if j.val = 0 then 1 else 0, ?_⟩
        dsimp only [evalZeta]
        rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
        · simp
        · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨P1, hP1⟩ := h1
      refine ⟨fun ε => if ε = e0 then P1 else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single e0]
      · rw [if_pos rfl, hP1, one_mul]; dsimp only [W', e0]; simp
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ e0) h
    have hK_add : ∀ x y, x ∈ Kset → y ∈ Kset → x + y ∈ Kset := by
      rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
      refine ⟨fun ε j => C₁ ε j + C₂ ε j, ?_⟩
      dsimp only [evalK]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← add_mul]; congr 1
      dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hK_neg : ∀ x, x ∈ Kset → -x ∈ Kset := by
      rintro _ ⟨C, rfl⟩
      refine ⟨fun ε j => -C ε j, ?_⟩
      dsimp only [evalK]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← neg_mul]; congr 1
      dsimp only [evalZeta]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hK_rat : ∀ r : ℚ, (r : ℂ) ∈ Kset := fun r => by
      obtain ⟨C1, hC1⟩ := hK_one
      refine ⟨fun ε j => r * C1 ε j, ?_⟩
      have : evalK (fun ε j => r * C1 ε j) = (r : ℂ) * evalK C1 := by
        dsimp only [evalK]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [← mul_assoc]; congr 1
        dsimp only [evalZeta]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [this, hC1, mul_one]
    have hK_zeta : radZeta ℓ ∈ Kset := by
      have hR1_ex : ∃ R1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ R1 = radZeta ℓ := by
        by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          refine ⟨fun _ => -1, ?_⟩
          have hζ : IsPrimitiveRoot (radZeta 2) 2 := Complex.isPrimitiveRoot_exp 2 (by norm_num)
          have hsq : radZeta 2 ^ 2 = 1 := hζ.pow_eq_one
          have hne1 : radZeta 2 ≠ 1 := hζ.ne_one (by norm_num)
          have hneg : radZeta 2 = -1 := by
            have : (radZeta 2 - 1) * (radZeta 2 + 1) = 0 := by linear_combination hsq
            have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
            linear_combination this
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [hneg]
          · intro j _ hne; exact absurd (Fin.ext (by have := j.isLt; omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlt : 1 < ℓ - 1 := by have := hℓ.two_le; omega
          refine ⟨fun j => if j.val = 1 then 1 else 0, ?_⟩
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨1, hlt⟩]
          · simp
          · intro j _ hne; have : j.val ≠ 1 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨R1, hR1⟩ := hR1_ex
      let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
      refine ⟨fun ε => if ε = e0 then R1 else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single e0]
      · rw [if_pos rfl, hR1]; dsimp only [W', e0]; simp
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ e0) h
    have hK_mul : ∀ x y, x ∈ Kset → y ∈ Kset → x * y ∈ Kset := by
      rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
      -- W' ε₁ * W' ε₂ = (∏ q' i ^ carry) * W' (radAdd ε₁ ε₂)
      have hsum_K : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ),
          (∀ i ∈ s, f i ∈ Kset) → (∑ i ∈ s, f i) ∈ Kset := by
        intro ι _ s
        induction s using Finset.induction_on with
        | empty => intro _ _; exact hK_zero
        | insert a s has ihs =>
          intro f hf; rw [Finset.sum_insert has]
          exact hK_add _ _ (hf a (Finset.mem_insert_self a s))
            (ihs f fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hmul_K : evalK C₁ * evalK C₂ =
          ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
            (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂) := by
        dsimp only [evalK]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ε₁ _ => Finset.mul_sum _ _ _
      rw [hmul_K]
      refine hsum_K (Finset.univ : Finset (RadIdx n ℓ))
        (fun ε₁ : RadIdx n ℓ => ∑ ε₂ : RadIdx n ℓ, (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂)) ?_
      intro ε₁ _
      refine hsum_K (Finset.univ : Finset (RadIdx n ℓ))
        (fun ε₂ : RadIdx n ℓ => (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂)) ?_
      intro ε₂ _
      obtain ⟨R12, hR12⟩ := evalZeta_mul hℓ (C₁ ε₁) (C₂ ε₂)
      let δ : RadIdx n ℓ := radAdd hℓ.pos ε₁ ε₂
      let qprod : ℕ := ∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ)
      have hW_mul : W' ε₁ * W' ε₂ = (qprod : ℂ) * W' δ := by
        dsimp only [W', qprod, δ, radAdd]
        rw [← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
        have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
          have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
            have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
            rw [one_div_mul_cancel hℓne, Real.rpow_one]
          exact_mod_cast hr
        rw [hri_pow, Nat.cast_pow]
      refine ⟨fun ε => if ε = δ then (fun j => (qprod : ℚ) * R12 j) else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single δ]
      · rw [if_pos rfl]
        have hez : evalZeta ℓ (fun j => (qprod : ℚ) * R12 j) = (qprod : ℂ) * evalZeta ℓ R12 := by
          dsimp only [evalZeta]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hez, ← hR12]
        calc (qprod : ℂ) * (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * W' δ
            = (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * ((qprod : ℂ) * W' δ) := by ring
          _ = (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * (W' ε₁ * W' ε₂) := by rw [← hW_mul]
          _ = _ := by ring
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ δ) h
    -- Kset 은 ℚ 위의 유한차원 부분환이므로 역원에도 닫혀있다 (ℂ의 부분체)!
    have hK_inv : ∀ x, x ∈ Kset → x ≠ 0 → x⁻¹ ∈ Kset := by
      intro x hx hx0
      -- x · (·) 는 유한차원 ℚ-선형공간 (RadIdx n ℓ → Fin (ℓ - 1) → ℚ) 위의 단사 선형사상 ⇒ 전사 ⇒ ∃ y ∈ Kset, x * y = 1!
      let V_space := RadIdx n ℓ → Fin (ℓ - 1) → ℚ
      -- 각 basis 원소 (ε, j) 에 대해 x * evalK (single) ∈ Kset 이므로 ℚ-선형사상 T : V_space →ₗ[ℚ] V_space 정의!
      have hex_mul : ∀ C : V_space, ∃ C' : V_space, evalK C' = x * evalK C := fun C =>
        hK_mul x (evalK C) hx ⟨C, rfl⟩
      let Tfun : V_space → V_space := fun C => (hex_mul C).choose
      have hT_eval : ∀ C, evalK (Tfun C) = x * evalK C := fun C => (hex_mul C).choose_spec
      let T : V_space →ₗ[ℚ] V_space :=
        { toFun := Tfun
          map_add' := fun C₁ C₂ => by
            apply hevalK_inj
            rw [hT_eval]
            have hadd_eq : ∀ A B : V_space, evalK (A + B) = evalK A + evalK B := fun A B => by
              dsimp only [evalK]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ε _ => ?_
              rw [← add_mul]; congr 1; dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                change ((A ε j + B ε j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                  (A ε j : ℂ) * radZeta ℓ ^ j.val + (B ε j : ℂ) * radZeta ℓ ^ j.val
                push_cast; ring
            rw [hadd_eq, hadd_eq, hT_eval, hT_eval, mul_add]
          map_smul' := fun r C => by
            apply hevalK_inj
            rw [hT_eval]
            have hsmul_eq : ∀ (a : ℚ) (A : V_space), evalK (a • A) = (a : ℂ) * evalK A := fun a A => by
              dsimp only [evalK]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε _ => ?_
              rw [← mul_assoc]; congr 1; dsimp only [evalZeta]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                change ((a * A ε j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                  (a : ℂ) * ((A ε j : ℂ) * radZeta ℓ ^ j.val)
                push_cast; ring
            rw [RingHom.id_apply, hsmul_eq, hsmul_eq, hT_eval]; ring }
      have hT_inj : Function.Injective T := fun C₁ C₂ h => by
        apply hevalK_inj
        have h1 : evalK (Tfun C₁) = evalK (Tfun C₂) := congrArg evalK h
        rw [hT_eval, hT_eval] at h1
        exact mul_left_cancel₀ hx0 h1
      have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
      obtain ⟨C1, hC1⟩ := hK_one
      obtain ⟨Cy, hCy⟩ := hT_surj C1
      refine ⟨Cy, ?_⟩
      have hxy : x * evalK Cy = 1 := by
        rw [← hT_eval Cy, ← hC1]; exact congrArg evalK hCy
      exact mul_left_cancel₀ hx0 (by rw [hxy, mul_inv_cancel₀ hx0])
    -- K 를 ℂ 의 Subfield 로 패키징!
    let K : Subfield ℂ :=
      { carrier := Kset
        mul_mem' := fun hx hy => hK_mul _ _ hx hy
        one_mem' := hK_one
        add_mem' := fun hx hy => hK_add _ _ hx hy
        zero_mem' := hK_zero
        neg_mem' := fun hx => hK_neg _ hx
        inv_mem' := fun {x} hx => by
          by_cases hx0 : x = 0
          · rw [hx0, _root_.inv_zero]; exact hK_zero
          · exact hK_inv x hx hx0 }
    -- 2) w_n ∉ K 증명 (자기동형 σ_a + ℚ(ζ_ℓ) 노름 모순!)
    have hwn_not_K : w_n ∉ K := by
      intro hwn_mem
      obtain ⟨C, hC⟩ := hwn_mem
      -- 임의의 a : RadIdx n ℓ 에 대해 σ_a(evalK A) = ∑ ε, evalZeta ℓ (A ε) * ζ^{⟨a, ε⟩} * W' ε
      let σ : RadIdx n ℓ → (RadIdx n ℓ → Fin (ℓ - 1) → ℚ) → ℂ := fun a A =>
        ∑ ε : RadIdx n ℓ, evalZeta ℓ (A ε) * (radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val)) * W' ε
      have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
      -- σ_a 는 곱셈을 보존한다: evalK A₁ * evalK A₂ = evalK A₃ ⇒ σ_a A₁ * σ_a A₂ = σ_a A₃!
      have hσ_mul : ∀ (a : RadIdx n ℓ) (A₁ A₂ A₃ : RadIdx n ℓ → Fin (ℓ - 1) → ℚ),
          evalK A₁ * evalK A₂ = evalK A₃ → σ a A₁ * σ a A₂ = σ a A₃ := by
        intro a A₁ A₂ A₃ hmul_eq
        -- A₁ * A₂ 를 각 기저 W' δ 별로 모은 계수 B δ 를 계산하면 evalK B = evalK A₁ * evalK A₂ = evalK A₃!
        -- 각 항 (ε₁, ε₂) 에서 ζ^{⟨a, ε₁⟩} * ζ^{⟨a, ε₂⟩} = ζ^{⟨a, radAdd ε₁ ε₂⟩} (since ζ^ℓ = 1)!
        have hζ_add : ∀ ε₁ ε₂ : RadIdx n ℓ,
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε₁ i).val) *
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε₂ i).val) =
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) := fun ε₁ ε₂ => by
          rw [← pow_add, ← Finset.sum_add_distrib]
          have hmod_eq : ∀ i : Fin n,
              radZeta ℓ ^ ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val) =
              radZeta ℓ ^ ((a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) := fun i => by
            dsimp only [radAdd]
            have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
            have hrew : (a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val =
                ℓ * ((a i).val * (((ε₁ i).val + (ε₂ i).val) / ℓ)) +
                (a i).val * (((ε₁ i).val + (ε₂ i).val) % ℓ) := by
              calc (a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val
                  = (a i).val * ((ε₁ i).val + (ε₂ i).val) := (mul_add _ _ _).symm
                _ = (a i).val * (ℓ * (((ε₁ i).val + (ε₂ i).val) / ℓ) + ((ε₁ i).val + (ε₂ i).val) % ℓ) := by rw [hdiv]
                _ = _ := by ring
            rw [hrew, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          calc radZeta ℓ ^ ∑ i : Fin n, ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val)
              = ∏ i : Fin n, radZeta ℓ ^ ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val) :=
                (Finset.prod_pow_eq_pow_sum _ _ _).symm
            _ = ∏ i : Fin n, radZeta ℓ ^ ((a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) :=
                Finset.prod_congr rfl fun i _ => hmod_eq i
            _ = radZeta ℓ ^ ∑ i : Fin n, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val :=
                Finset.prod_pow_eq_pow_sum _ _ _
        -- 각 δ 에 대해 c_prod δ = ∑_{radAdd ε₁ ε₂ = δ} evalZeta (A₁ ε₁) * evalZeta (A₂ ε₂) * qprod(ε₁, ε₂)
        have hW_prod : ∀ ε₁ ε₂ : RadIdx n ℓ,
            W' ε₁ * W' ε₂ = ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) *
              W' (radAdd hℓ.pos ε₁ ε₂) := fun ε₁ ε₂ => by
          dsimp only [W', radAdd]
          rw [← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add]
          have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
          conv_lhs => rw [← hdiv, pow_add, pow_mul]
          have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
            have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
              have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
              rw [one_div_mul_cancel hℓne, Real.rpow_one]
            exact_mod_cast hr
          rw [hri_pow, Nat.cast_pow]
        -- 각 δ 에 대한 합 계수 coeff_δ ∈ ℚ(ζ_ℓ) 가 evalZeta (A₃ δ) 와 같다!
        have hcoeff_eq : ∀ δ : RadIdx n ℓ,
            ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
              ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) =
            evalZeta ℓ (A₃ δ) := by
          -- 모든 δ 에 대해 좌변은 ℚ(ζ_ℓ) 원소이며, W' δ 와 곱해 합하면 evalK A₁ * evalK A₂ = evalK A₃!
          have hrep : ∀ δ : RadIdx n ℓ, ∃ Bδ : Fin (ℓ - 1) → ℚ,
              evalZeta ℓ Bδ = ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) := fun δ => by
            have hsum_z : ∀ (s : Finset (RadIdx n ℓ)),
                ∃ B : Fin (ℓ - 1) → ℚ, evalZeta ℓ B =
                  ∑ ε₁ ∈ s, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨0, by dsimp [evalZeta]; simp⟩
              | insert x s hxs ihs =>
                obtain ⟨R12, hR12⟩ := evalZeta_mul hℓ (A₁ x) (A₂ (radSub hℓ.pos δ x))
                obtain ⟨Rs, hRs⟩ := ihs
                set qp : ℕ := ∏ i : Fin n, q' i ^ (((x i).val + (radSub hℓ.pos δ x i).val) / ℓ)
                refine ⟨fun j => (qp : ℚ) * R12 j + Rs j, ?_⟩
                rw [Finset.sum_insert hxs, ← hRs, hR12]
                dsimp only [evalZeta]
                have hleft : ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                    (∑ j : Fin (ℓ - 1), (R12 j : ℂ) * radZeta ℓ ^ j.val) * (qp : ℂ) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
                have hsplit : ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j + Rs j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                    ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j : ℚ) : ℂ) * radZeta ℓ ^ j.val +
                    ∑ j : Fin (ℓ - 1), (Rs j : ℂ) * radZeta ℓ ^ j.val := by
                  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
                rw [hsplit, hleft]
            exact hsum_z Finset.univ
          let B : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun δ => (hrep δ).choose
          have hB_spec : ∀ δ, evalZeta ℓ (B δ) = _ := fun δ => (hrep δ).choose_spec
          have hB_eq_A3 : evalK B = evalK A₃ := by
            rw [← hmul_eq]
            dsimp only [evalK]
            simp_rw [hB_spec]
            rw [Finset.sum_mul]
            calc ∑ δ : RadIdx n ℓ, (∑ ε₁ : RadIdx n ℓ,
                    evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ)) * W' δ
                = ∑ ε₁ : RadIdx n ℓ, ∑ δ : RadIdx n ℓ,
                    evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) * W' δ) := by
                  simp_rw [Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
              _ = ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
                    (evalZeta ℓ (A₁ ε₁) * W' ε₁) * (evalZeta ℓ (A₂ ε₂) * W' ε₂) := by
                  refine Finset.sum_congr rfl fun ε₁ _ => ?_
                  refine Finset.sum_equiv
                    { toFun := fun δ => radSub hℓ.pos δ ε₁
                      invFun := fun ε₂ => radAdd hℓ.pos ε₂ ε₁
                      left_inv := fun δ => radAdd_radSub hℓ.pos δ ε₁
                      right_inv := fun ε₂ => radSub_radAdd hℓ.pos ε₂ ε₁ }
                    (fun _ => by simp) (fun δ _ => ?_)
                  dsimp only [Equiv.coe_fn_mk]
                  have hadd_comm : radAdd hℓ.pos ε₁ (radSub hℓ.pos δ ε₁) = δ := by
                    funext i; apply Fin.ext; dsimp only [radAdd]; rw [add_comm]
                    exact congrArg (fun f : RadIdx n ℓ => (f i).val) (radAdd_radSub hℓ.pos δ ε₁)
                  have hW := hW_prod ε₁ (radSub hℓ.pos δ ε₁)
                  rw [hadd_comm] at hW
                  calc evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                          (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) * W' δ)
                      = evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) * (W' ε₁ * W' (radSub hℓ.pos δ ε₁)) := by
                        rw [← hW]
                    _ = _ := by ring
              _ = ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * W' ε₁ * ∑ ε₂ : RadIdx n ℓ, evalZeta ℓ (A₂ ε₂) * W' ε₂ := by
                  refine Finset.sum_congr rfl fun ε₁ _ => (Finset.mul_sum _ _ _).symm
          have hBA : B = A₃ := hevalK_inj B A₃ hB_eq_A3
          intro δ; rw [← hB_spec δ, hBA]
        -- 이제 σ a A₁ * σ a A₂ = σ a A₃!
        dsimp only [σ]
        rw [Finset.sum_mul]
        calc ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * radZeta ℓ ^ (∑ i, (a i).val * (ε₁ i).val) * W' ε₁ *
                ∑ ε₂ : RadIdx n ℓ, evalZeta ℓ (A₂ ε₂) * radZeta ℓ ^ (∑ i, (a i).val * (ε₂ i).val) * W' ε₂
            = ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
                evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) *
                radZeta ℓ ^ (∑ i, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) *
                W' (radAdd hℓ.pos ε₁ ε₂) := by
              refine Finset.sum_congr rfl fun ε₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε₂ _ => ?_
              have h1 := hζ_add ε₁ ε₂
              have h2 := hW_prod ε₁ ε₂
              calc _ = (evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂)) *
                       (radZeta ℓ ^ (∑ i, (a i).val * (ε₁ i).val) * radZeta ℓ ^ (∑ i, (a i).val * (ε₂ i).val)) *
                       (W' ε₁ * W' ε₂) := by ring
                _ = (evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂)) *
                    radZeta ℓ ^ (∑ i, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) *
                    (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) * W' (radAdd hℓ.pos ε₁ ε₂)) := by
                      rw [h1, h2]
                _ = _ := by ring
          _ = ∑ ε₁ : RadIdx n ℓ, ∑ δ : RadIdx n ℓ,
                evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) *
                radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              refine Finset.sum_congr rfl fun ε₁ _ => ?_
              refine (Finset.sum_equiv
                { toFun := fun δ => radSub hℓ.pos δ ε₁
                  invFun := fun ε₂ => radAdd hℓ.pos ε₂ ε₁
                  left_inv := fun δ => radAdd_radSub hℓ.pos δ ε₁
                  right_inv := fun ε₂ => radSub_radAdd hℓ.pos ε₂ ε₁ }
                (fun _ => by simp) (fun δ _ => ?_)).symm
              dsimp only [Equiv.coe_fn_mk]
              have hadd_comm : radAdd hℓ.pos ε₁ (radSub hℓ.pos δ ε₁) = δ := by
                funext i; apply Fin.ext; dsimp only [radAdd]; rw [add_comm]
                exact congrArg (fun f : RadIdx n ℓ => (f i).val) (radAdd_radSub hℓ.pos δ ε₁)
              rw [hadd_comm]
          _ = ∑ δ : RadIdx n ℓ,
                (∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                  ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ)) *
                radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
          _ = ∑ δ : RadIdx n ℓ, evalZeta ℓ (A₃ δ) * radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              refine Finset.sum_congr rfl fun δ _ => by rw [hcoeff_eq δ]
      -- 거듭제곱 보존: (σ a C)^ℓ = q_n = w_n^ℓ!
      have hσ_pow : ∀ (a : RadIdx n ℓ) (k : ℕ), ∃ A_k, evalK A_k = (evalK C) ^ k ∧ σ a A_k = (σ a C) ^ k := by
        intro a k
        induction k with
        | zero =>
          obtain ⟨C1, hC1⟩ := hK_one
          refine ⟨C1, by rw [pow_zero, hC1], ?_⟩
          -- C1 는 e0 에만 1을 가지므로 σ a C1 = 1!
          have h1 : σ a C1 * σ a C1 = σ a C1 := hσ_mul a C1 C1 C1 (by rw [hC1, mul_one])
          have hC1_e0 : ∀ ε, ε ≠ (fun _ => ⟨0, hℓ.pos⟩) → C1 ε = 0 := by
            let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
            have h1' : ∃ P1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ P1 = 1 := by
              refine ⟨fun j => if j.val = 0 then 1 else 0, ?_⟩
              dsimp only [evalZeta]
              rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
              · simp
              · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            obtain ⟨P1, hP1⟩ := h1'
            have heq : C1 = (fun ε => if ε = e0 then P1 else 0) := by
              apply hevalK_inj
              rw [hC1]; dsimp only [evalK]
              rw [Finset.sum_eq_single e0]
              · rw [if_pos rfl, hP1, one_mul]; dsimp only [W', e0]; simp
              · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
              · intro h; exact absurd (Finset.mem_univ e0) h
            intro ε hne; rw [heq]; dsimp only; rw [if_neg hne]
          dsimp only [σ]
          let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
          rw [Finset.sum_eq_single e0]
          · have hC1_eval : evalZeta ℓ (C1 e0) = 1 := by
              have h1' : evalK C1 = evalZeta ℓ (C1 e0) := by
                dsimp only [evalK]
                rw [Finset.sum_eq_single e0]
                · dsimp only [W', e0]; simp
                · intro ε _ hne; rw [hC1_e0 ε hne]; dsimp [evalZeta]; simp
                · intro h; exact absurd (Finset.mem_univ e0) h
              rw [← h1', hC1]
            rw [hC1_eval]; dsimp only [W', e0]; simp
          · intro ε _ hne; rw [hC1_e0 ε hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        | succ k ihk =>
          obtain ⟨Ak, hAk_eval, hAk_σ⟩ := ihk
          obtain ⟨Ak1, hAk1_eval⟩ := hK_mul (evalK Ak) (evalK C) ⟨Ak, rfl⟩ ⟨C, rfl⟩
          refine ⟨Ak1, by rw [hAk1_eval, hAk_eval, pow_succ], ?_⟩
          rw [pow_succ, ← hAk_σ]
          exact (hσ_mul a Ak C Ak1 hAk1_eval.symm).symm
      -- (σ a C)^ℓ = q_n ⇒ ∃ t_a < ℓ, σ a C = ζ^{t_a} * w_n!
      have hσ_root : ∀ a : RadIdx n ℓ, ∃ t : Fin ℓ, σ a C = radZeta ℓ ^ t.val * w_n := fun a => by
        obtain ⟨Aℓ, hAℓ_eval, hAℓ_σ⟩ := hσ_pow a ℓ
        rw [hC, hwn_pow] at hAℓ_eval
        -- Aℓ 는 e0 에만 q_n 을 가지므로 σ a Aℓ = q_n!
        let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
        have hPqn : ∃ Pq : Fin (ℓ - 1) → ℚ, evalZeta ℓ Pq = (q (Fin.last n) : ℂ) := by
          refine ⟨fun j => if j.val = 0 then (q (Fin.last n) : ℚ) else 0, ?_⟩
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
          · simp
          · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨Pq, hPq⟩ := hPqn
        have hAℓ_eq : Aℓ = fun ε => if ε = e0 then Pq else 0 := by
          apply hevalK_inj
          rw [hAℓ_eval]; dsimp only [evalK]
          rw [Finset.sum_eq_single e0]
          · rw [if_pos rfl, hPq]; dsimp only [W', e0]; simp
          · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        have hσAℓ : σ a Aℓ = (q (Fin.last n) : ℂ) := by
          dsimp only [σ]; rw [hAℓ_eq, Finset.sum_eq_single e0]
          · dsimp only; rw [if_pos rfl, hPq]; dsimp only [W', e0]; simp
          · intro ε _ hne; dsimp only; rw [if_neg hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        have hpow_eq : (σ a C / w_n) ^ ℓ = 1 := by
          rw [div_pow, ← hAℓ_σ, hσAℓ, hwn_pow]
          exact div_self (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)
        -- ∏_{t : Fin ℓ} (z - ζ^t) = z^ℓ - 1 = 0 ⇒ ∃ t, z = ζ^t!
        have hprod_roots : ∀ z : ℂ, z ^ ℓ = 1 → ∃ t : Fin ℓ, z = radZeta ℓ ^ t.val := fun z hz => by
          let fX : ℂ[X] := Polynomial.X ^ ℓ - 1
          have hroots : ∀ t : Fin ℓ, fX.IsRoot (radZeta ℓ ^ t.val) := fun t => by
            simp only [fX, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_one]
            rw [← pow_mul, mul_comm t.val ℓ, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
          have hcard : (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val)).card = ℓ := by
            rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
                  Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)),
                Finset.card_univ, Fintype.card_fin]
          have hmem : z ∈ Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val) := by
            by_contra hnot
            let S := insert z (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val))
            have hS_sub : S.val ⊆ fX.roots := by
              intro r hr
              have hfX_ne : fX ≠ 0 := by
                intro h0
                have := congrArg (fun p : ℂ[X] => p.coeff ℓ) h0
                simp only [fX, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
                  Polynomial.coeff_zero, ite_true, if_neg hℓ.ne_zero, sub_zero] at this
                exact one_ne_zero this
              rw [Polynomial.mem_roots hfX_ne]
              rcases Finset.mem_insert.mp (Finset.mem_def.mpr hr) with rfl | hmem'
              · simp [fX, hz]
              · rcases Finset.mem_image.mp hmem' with ⟨t, _, rfl⟩
                exact hroots t
            have hle_card : S.card ≤ fX.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hS_sub)
            have hroots_le : fX.roots.card ≤ fX.natDegree := Polynomial.card_roots' fX
            have hdeg_fX : fX.natDegree ≤ ℓ := by
              have h1 := Polynomial.natDegree_sub_le (Polynomial.X ^ ℓ : ℂ[X]) (1 : ℂ[X])
              simp at h1; exact h1
            have hS_card : S.card = ℓ + 1 := by rw [Finset.card_insert_of_notMem hnot, hcard]
            omega
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          exact ⟨t, ht.symm⟩
        obtain ⟨t, ht⟩ := hprod_roots (σ a C / w_n) hpow_eq
        have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
        exact ⟨t, (div_eq_iff hwn_ne).mp ht⟩
      -- 이제 C 가 오직 한 인덱스 ε0 에서만 0이 아님을 보이자!
      have huniq : ∀ ε₁ ε₂ : RadIdx n ℓ, C ε₁ ≠ 0 → C ε₂ ≠ 0 → ε₁ = ε₂ := by
        intro ε₁ ε₂ h1 h2
        by_contra hne
        obtain ⟨i₀, hi₀⟩ : ∃ i, ε₁ i ≠ ε₂ i := Function.ne_iff.mp hne
        let a : RadIdx n ℓ := fun i => if i = i₀ then ⟨1, hℓ.one_lt⟩ else ⟨0, hℓ.pos⟩
        obtain ⟨t, ht⟩ := hσ_root a
        rw [← hC] at ht
        have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R := fun k => by
          have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
          have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
            have hdiv := Nat.div_add_mod k ℓ
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          rw [hmod]
          by_cases hlt : k % ℓ < ℓ - 1
          · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_⟩
            dsimp only [evalZeta]
            rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
            · simp
            · intro j _ hne'; have : j.val ≠ k % ℓ := fun h => hne' (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have heq : k % ℓ = ℓ - 1 := by omega
            rw [heq]; refine ⟨fun _ => -1, ?_⟩
            dsimp only [evalZeta]
            have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
              rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
            have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
              (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
            have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
                (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
              have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
              rwa [Nat.sub_add_cancel hℓ.pos] at h
            rw [hsplit] at hsum0
            have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
              rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [hfin]; exact eq_neg_of_add_eq_zero_right hsum0
        have hterm_eq : ∀ ε : RadIdx n ℓ,
            evalZeta ℓ (C ε) * radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) =
            radZeta ℓ ^ t.val * evalZeta ℓ (C ε) := by
          have hL : ∀ ε, ∃ Lε, evalZeta ℓ Lε = evalZeta ℓ (C ε) * radZeta ℓ ^ (∑ i, (a i).val * (ε i).val) := fun ε => by
            obtain ⟨Ra, hRa⟩ := hpow_rep (∑ i, (a i).val * (ε i).val)
            obtain ⟨R, hR⟩ := evalZeta_mul hℓ (C ε) Ra
            exact ⟨R, by rw [hRa, hR]⟩
          have hR : ∀ ε, ∃ Rε, evalZeta ℓ Rε = radZeta ℓ ^ t.val * evalZeta ℓ (C ε) := fun ε => by
            obtain ⟨Rt, hRt⟩ := hpow_rep t.val
            obtain ⟨R, hR⟩ := evalZeta_mul hℓ Rt (C ε)
            exact ⟨R, by rw [hRt, hR]⟩
          let CL : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε => (hL ε).choose
          let CR : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε => (hR ε).choose
          have hCL_eq_CR : CL = CR := by
            apply hevalK_inj
            dsimp only [evalK]
            have h1' : ∑ ε : RadIdx n ℓ, evalZeta ℓ (CL ε) * W' ε = σ a C := by
              dsimp only [σ]; refine Finset.sum_congr rfl fun ε _ => by rw [(hL ε).choose_spec]
            have h2' : ∑ ε : RadIdx n ℓ, evalZeta ℓ (CR ε) * W' ε = radZeta ℓ ^ t.val * evalK C := by
              dsimp only [evalK]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε _ => by rw [(hR ε).choose_spec, mul_assoc]
            rw [h1', h2', ht]
          intro ε
          have heq_ε : (hL ε).choose = (hR ε).choose := congrFun hCL_eq_CR ε
          rw [← (hL ε).choose_spec, ← (hR ε).choose_spec, heq_ε]
        have hdot : ∀ ε : RadIdx n ℓ, ∑ i : Fin n, (a i).val * (ε i).val = (ε i₀).val := fun ε => by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [a]; simp
          · intro i _ hne'; dsimp only [a]; simp [hne']
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hz1 : radZeta ℓ ^ (ε₁ i₀).val = radZeta ℓ ^ t.val := by
          have hc1_ne : evalZeta ℓ (C ε₁) ≠ 0 := fun h => h1 ((evalZeta_eq_zero_iff hℓ _).mp h)
          have h := hterm_eq ε₁; rw [hdot ε₁, mul_comm (radZeta ℓ ^ t.val)] at h
          exact mul_left_cancel₀ hc1_ne h
        have hz2 : radZeta ℓ ^ (ε₂ i₀).val = radZeta ℓ ^ t.val := by
          have hc2_ne : evalZeta ℓ (C ε₂) ≠ 0 := fun h => h2 ((evalZeta_eq_zero_iff hℓ _).mp h)
          have h := hterm_eq ε₂; rw [hdot ε₂, mul_comm (radZeta ℓ ^ t.val)] at h
          exact mul_left_cancel₀ hc2_ne h
        exact hi₀ (Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr (ε₁ i₀).isLt)
          (Finset.mem_range.mpr (ε₂ i₀).isLt) (hz1.trans hz2.symm)))
      -- C ≠ 0 이므로 유일한 ε0 에서 w_n = evalZeta (C ε0) * W' ε0!
      have hex_nz : ∃ ε0, C ε0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : evalK C = 0 := by
          dsimp only [evalK]; refine Finset.sum_eq_zero fun ε _ => by rw [hall ε]; dsimp [evalZeta]; simp
        rw [hC] at h0
        have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
        exact hwn_ne h0
      obtain ⟨ε0, hε0_ne⟩ := hex_nz
      have hw_single : w_n = evalZeta ℓ (C ε0) * W' ε0 := by
        rw [← hC]; dsimp only [evalK]
        rw [Finset.sum_eq_single ε0]
        · intro ε _ hne
          have h0 : C ε = 0 := by by_contra hc; exact hne (huniq ε ε0 hc hε0_ne)
          rw [h0]; dsimp [evalZeta]; simp
        · intro h; exact absurd (Finset.mem_univ ε0) h
      set Qprod : ℕ := ∏ i : Fin n, q' i ^ (ε0 i).val
      have hQprod_pos : 0 < Qprod := Finset.prod_pos fun i _ => pow_pos (hprime' i).pos _
      have hW_pow : (W' ε0) ^ ℓ = (Qprod : ℂ) := by
        dsimp only [W', Qprod]
        rw [← Finset.prod_pow, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm _ ℓ, pow_mul]
        have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
          have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
            have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
            rw [one_div_mul_cancel hℓne, Real.rpow_one]
          exact_mod_cast hr
        rw [hri_pow, Nat.cast_pow]
      set r_rat : ℚ := (q (Fin.last n) : ℚ) / (Qprod : ℚ)
      have hzeta_pow_r : (evalZeta ℓ (C ε0)) ^ ℓ = (r_rat : ℂ) := by
        have h1 : (q (Fin.last n) : ℂ) = (evalZeta ℓ (C ε0)) ^ ℓ * (Qprod : ℂ) := by
          rw [← hwn_pow, hw_single, mul_pow, hW_pow]
        have hQne : (Qprod : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQprod_pos.ne'
        dsimp only [r_rat]; push_cast
        exact (eq_div_iff hQne).mpr h1.symm
      obtain ⟨u, hu⟩ := rat_norm_zeta_pow_eq hℓ hzeta_pow_r
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow hℓ.ne_zero] at hu
        have hr_ne : r_rat ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)
          (Nat.cast_ne_zero.mpr hQprod_pos.ne')
        exact pow_ne_zero _ hr_ne hu.symm
      haveI : Fact (q (Fin.last n)).Prime := ⟨hqn_prime⟩
      have hv_lhs : padicValRat (q (Fin.last n)) (u ^ ℓ) = (ℓ : ℤ) * padicValRat (q (Fin.last n)) u :=
        padicValRat.pow u
      have hqn_ndvd_Q : ¬ q (Fin.last n) ∣ Qprod := fun hdvd => by
        have hmem_dvd : ∀ (s : Finset (Fin n)), q (Fin.last n) ∣ (∏ i ∈ s, q' i ^ (ε0 i).val) →
            ∃ i ∈ s, q (Fin.last n) ∣ q' i ^ (ε0 i).val := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h1; exact absurd h1 hqn_prime.not_dvd_one
          | insert x s hxs ihs =>
            intro h1; rw [Finset.prod_insert hxs] at h1
            rcases hqn_prime.dvd_mul.mp h1 with hx | hs
            · exact ⟨x, Finset.mem_insert_self x s, hx⟩
            · obtain ⟨i, hi, hid⟩ := ihs hs
              exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
        obtain ⟨i, _, hi⟩ := hmem_dvd Finset.univ hdvd
        have hdiv_qi : q (Fin.last n) ∣ q' i := hqn_prime.dvd_of_dvd_pow hi
        have heq := (Nat.prime_dvd_prime_iff_eq hqn_prime (hprime' i)).mp hdiv_qi
        exact hqn_ne i heq.symm
      have hv_r : padicValRat (q (Fin.last n)) r_rat = 1 := by
        dsimp only [r_rat]
        rw [padicValRat.div (Nat.cast_ne_zero.mpr hqn_prime.ne_zero) (Nat.cast_ne_zero.mpr hQprod_pos.ne'),
            padicValRat.of_nat, padicValRat.of_nat]
        have h1 : padicValNat (q (Fin.last n)) (q (Fin.last n)) = 1 := by
          rw [← Nat.factorization_def _ hqn_prime, Nat.Prime.factorization_self hqn_prime]
        have h2 : padicValNat (q (Fin.last n)) Qprod = 0 := padicValNat.eq_zero_of_not_dvd hqn_ndvd_Q
        rw [h1, h2]; norm_num
      have hv_rhs : padicValRat (q (Fin.last n)) (r_rat ^ (ℓ - 1)) = ((ℓ - 1 : ℕ) : ℤ) := by
        rw [padicValRat.pow r_rat, hv_r, mul_one]
      have hval_eq : (ℓ : ℤ) * padicValRat (q (Fin.last n)) u = ((ℓ - 1 : ℕ) : ℤ) := by
        rw [← hv_lhs, hu, hv_rhs]
      have hdvd_ℓ : (ℓ : ℤ) ∣ ((ℓ - 1 : ℕ) : ℤ) := ⟨padicValRat (q (Fin.last n)) u, hval_eq.symm⟩
      have hdvd_nat : ℓ ∣ (ℓ - 1) := by exact_mod_cast hdvd_ℓ
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) hdvd_nat
      have hℓ2 := hℓ.two_le; omega
    -- 3) Capelli (소수 ℓ): w_n ∉ K 이므로 X^ℓ - q_n 은 K[X] 위에서 기약 ⇒ 1, w_n, ..., w_n^(ℓ-1) 은 K-선형독립!
    have hlin_indep_wn : ∀ (a : Fin ℓ → K), (∑ k : Fin ℓ, (a k : ℂ) * w_n ^ k.val) = 0 → ∀ k, a k = 0 := by
      intro a ha_sum
      let g : K[X] := ∑ k : Fin ℓ, Polynomial.C (a k) * Polynomial.X ^ k.val
      -- 만약 g ≠ 0 이면 gcd(g, X^ℓ - q_n) 의 차수 1 ≤ d < ℓ ⇒ w_n ∈ K 모순!
      have hg0 : g = 0 := by
        by_contra hg_ne
        let qK : K := ⟨(q (Fin.last n) : ℂ), hK_rat (q (Fin.last n) : ℚ)⟩
        let f_pol : K[X] := Polynomial.X ^ ℓ - Polynomial.C qK
        let d_pol : K[X] := EuclideanDomain.gcd g f_pol
        have hd_monic_ne : d_pol ≠ 0 := by
          intro h0
          have := EuclideanDomain.gcd_eq_zero_iff.mp h0
          exact hg_ne this.1
        -- d_pol 은 w_n 을 근으로 가진다 (g(w_n) = 0, f_pol(w_n) = 0)!
        have hd_root : Polynomial.eval₂ K.subtype w_n d_pol = 0 := by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab g f_pol
          have he := congrArg (Polynomial.eval₂ K.subtype w_n) hbez
          have hg_ev : Polynomial.eval₂ K.subtype w_n g = 0 := by
            dsimp only [g]
            rw [show Polynomial.eval₂ K.subtype w_n (∑ k : Fin ℓ, Polynomial.C (a k) * Polynomial.X ^ k.val) =
                ∑ k : Fin ℓ, Polynomial.eval₂ K.subtype w_n (Polynomial.C (a k) * Polynomial.X ^ k.val) from
              map_sum (Polynomial.eval₂RingHom K.subtype w_n) _ _]
            have : ∑ k : Fin ℓ, Polynomial.eval₂ K.subtype w_n (Polynomial.C (a k) * Polynomial.X ^ k.val) =
                ∑ k : Fin ℓ, (a k : ℂ) * w_n ^ k.val :=
              Finset.sum_congr rfl fun k _ => by simp
            rw [this]; exact ha_sum
          have hf_ev : Polynomial.eval₂ K.subtype w_n f_pol = 0 := by
            simp [f_pol, qK, hwn_pow]
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hg_ev, hf_ev, zero_mul, zero_mul, add_zero] at he
          exact he
        -- 1 ≤ d_pol.natDegree < ℓ!
        have hd_deg_lt : d_pol.natDegree < ℓ := by
          have hg_deg : g.natDegree < ℓ := by
            have hle : ∀ k ≥ ℓ, g.coeff k = 0 := fun k hk => by
              dsimp only [g]; rw [finset_sum_coeff']
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : k ≠ j.val := by have := j.isLt; omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            by_contra hge
            exact hg_ne (Polynomial.leadingCoeff_eq_zero.mp (hle g.natDegree (by omega)))
          exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left g f_pol) hg_ne) hg_deg
        have hd_deg_pos : 1 ≤ d_pol.natDegree := by
          by_contra h0
          have hd0 : d_pol.natDegree = 0 := by omega
          have heq := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [heq, Polynomial.eval₂_C] at hd_root
          have hc0 : d_pol.coeff 0 = 0 := Subtype.ext hd_root
          rw [hc0, map_zero] at heq
          exact hd_monic_ne heq
        -- d_pol ∣ (X^ℓ - q_n) in K[X] ⇒ ℂ[X]에서 d_pol.map K.subtype ∣ ∏_{t : Fin ℓ} (X - ζ^t w_n)!
        -- 따라서 상수항 / 최고차항 = ± ζ^s * w_n^k ∈ K (k = d_pol.natDegree)!
        let dC : ℂ[X] := d_pol.map K.subtype
        have hdC_dvd : dC ∣ (Polynomial.X ^ ℓ - Polynomial.C (q (Fin.last n) : ℂ)) := by
          have hdvd := EuclideanDomain.gcd_dvd_right g f_pol
          have hmap := Polynomial.map_dvd K.subtype hdvd
          simpa [dC, f_pol, qK] using hmap
        have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
        -- dC 의 모든 복소 근 r 은 r^ℓ = q_n ⇒ r = ζ^t * w_n!
        have hsplits : Polynomial.Splits dC := IsAlgClosed.splits dC
        have hdC_ne : dC ≠ 0 := by
          intro h0; exact hd_monic_ne (Polynomial.map_injective K.subtype Subtype.val_injective (by simp [dC, h0]))
        have hdC_deg : dC.natDegree = d_pol.natDegree := Polynomial.natDegree_map_eq_of_injective Subtype.val_injective d_pol
        have hroots_card : dC.roots.card = d_pol.natDegree := by
          rw [← hdC_deg]; exact hsplits.natDegree_eq_card_roots.symm
        have hfact : dC = Polynomial.C dC.leadingCoeff * (dC.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
          (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hroots_card, hdC_deg])).symm
        -- dC.coeff 0 / dC.leadingCoeff = (-1)^k * ∏_{r ∈ dC.roots} r
        have hprod_roots : dC.coeff 0 = dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * dC.roots.prod := by
          have hev := congrArg (Polynomial.eval 0) hfact
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_multiset_prod] at hev
          have hneg : (dC.roots.map fun a => Polynomial.eval 0 (Polynomial.X - Polynomial.C a)).prod =
              (-1 : ℂ) ^ d_pol.natDegree * dC.roots.prod := by
            have h1 : (dC.roots.map fun a => Polynomial.eval 0 (Polynomial.X - Polynomial.C a)) =
                dC.roots.map fun a => (-1 : ℂ) * a := by
              congr 1; funext a; simp
            rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hroots_card]
            simp
          rw [Multiset.map_map] at hev
          dsimp only [Function.comp_def] at hev
          rw [hneg] at hev; linear_combination hev
        -- 각 r ∈ dC.roots 는 r^ℓ = q_n ⇒ ∃ t, r = ζ^t * w_n ⇒ dC.roots.prod = ζ^S * w_n^k!
        have hroot_form : ∀ r ∈ dC.roots, ∃ t : ℕ, r = radZeta ℓ ^ t * w_n := fun r hr => by
          have hr_root : dC.IsRoot r := (Polynomial.mem_roots hdC_ne).mp hr
          rcases hdC_dvd with ⟨h, hh⟩
          have hf_r : r ^ ℓ = (q (Fin.last n) : ℂ) := by
            have := congrArg (Polynomial.eval r) hh
            simp [Polynomial.IsRoot.def.mp hr_root] at this
            exact sub_eq_zero.mp this
          have hdiv_pow : (r / w_n) ^ ℓ = 1 := by
            rw [div_pow, hf_r, hwn_pow]
            exact div_self (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)
          -- r / w_n = ζ^t
          have hmem : ∃ t : Fin ℓ, r / w_n = radZeta ℓ ^ t.val := by
            let fX : ℂ[X] := Polynomial.X ^ ℓ - 1
            have hcard_im : (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val)).card = ℓ := by
              rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
                    Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)),
                  Finset.card_univ, Fintype.card_fin]
            by_contra hnot
            push Not at hnot
            have hnot_mem : r / w_n ∉ Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩; exact hnot t ht.symm
            let S := insert (r / w_n) (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val))
            have hS_sub : S.val ⊆ fX.roots := by
              intro z hz
              have hfX_ne : fX ≠ 0 := by
                intro h0
                have := congrArg (fun p : ℂ[X] => p.coeff ℓ) h0
                simp only [fX, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
                  Polynomial.coeff_zero, ite_true, if_neg hℓ.ne_zero, sub_zero] at this
                exact one_ne_zero this
              rw [Polynomial.mem_roots hfX_ne]
              rcases Finset.mem_insert.mp (Finset.mem_def.mpr hz) with rfl | hmem'
              · simp [fX, hdiv_pow]
              · rcases Finset.mem_image.mp hmem' with ⟨t, _, rfl⟩
                simp only [fX, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_one]
                rw [← pow_mul, mul_comm t.val ℓ, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
            have hle_c : S.card ≤ fX.roots.card :=
              Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
            have hroots_le := Polynomial.card_roots' fX
            have hdeg_fX : fX.natDegree ≤ ℓ := by
              have h1 := Polynomial.natDegree_sub_le (Polynomial.X ^ ℓ : ℂ[X]) (1 : ℂ[X])
              simp at h1; exact h1
            have hS_card : S.card = ℓ + 1 := by rw [Finset.card_insert_of_notMem hnot_mem, hcard_im]
            omega
          obtain ⟨t, ht⟩ := hmem
          have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
          exact ⟨t.val, (div_eq_iff hwn_ne).mp ht⟩
        have hmult_prod : ∀ (s : Multiset ℂ), (∀ r ∈ s, ∃ t : ℕ, r = radZeta ℓ ^ t * w_n) →
            ∃ S : ℕ, s.prod = radZeta ℓ ^ S * w_n ^ s.card := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | cons r s ihs =>
            intro hr
            obtain ⟨t, ht⟩ := hr r (Multiset.mem_cons_self r s)
            obtain ⟨S, hS⟩ := ihs fun z hz => hr z (Multiset.mem_cons_of_mem hz)
            refine ⟨t + S, ?_⟩
            rw [Multiset.prod_cons, Multiset.card_cons, ht, hS, pow_add, pow_succ']; ring
        obtain ⟨S_exp, hS_prod⟩ := hmult_prod dC.roots hroot_form
        rw [hroots_card] at hS_prod
        -- 이제 w_n ^ d_pol.natDegree ∈ K!
        have hwk_in_K : w_n ^ d_pol.natDegree ∈ K := by
          have hc0_K : dC.coeff 0 ∈ K := by
            dsimp only [dC]; rw [Polynomial.coeff_map]; exact (d_pol.coeff 0).property
          have hlc_K : dC.leadingCoeff ∈ K := by
            dsimp only [dC]; rw [Polynomial.leadingCoeff, hdC_deg, Polynomial.coeff_map]
            exact (d_pol.coeff d_pol.natDegree).property
          have hlc_ne : dC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdC_ne
          have hζ_K : radZeta ℓ ^ S_exp ∈ K := K.pow_mem hK_zeta S_exp
          have hneg1_K : (-1 : ℂ) ^ d_pol.natDegree ∈ K := K.pow_mem (K.neg_mem K.one_mem) _
          have hden_K : dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp ∈ K :=
            K.mul_mem (K.mul_mem hlc_K hneg1_K) hζ_K
          have hden_ne : dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp ≠ 0 :=
            mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero _ (by norm_num)))
              (pow_ne_zero _ (hζ.ne_zero hℓ.ne_zero))
          have hwk_eq : w_n ^ d_pol.natDegree =
              dC.coeff 0 / (dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp) :=
            (eq_div_iff hden_ne).mpr (by rw [hprod_roots, hS_prod]; ring)
          rw [hwk_eq]; exact K.div_mem hc0_K hden_K
        -- Bézout: gcd(d_pol.natDegree, ℓ) = 1 ⇒ u * k + v * ℓ = 1 ⇒ w_n ∈ K!
        have hcop_k : Nat.Coprime d_pol.natDegree ℓ :=
          (hℓ.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega).symm
        have hbez := Nat.gcd_eq_gcd_ab d_pol.natDegree ℓ
        rw [hcop_k.gcd_eq_one] at hbez
        set u_z : ℤ := d_pol.natDegree.gcdA ℓ
        set v_z : ℤ := d_pol.natDegree.gcdB ℓ
        have hwn_eq : w_n = (w_n ^ d_pol.natDegree) ^ u_z * (w_n ^ ℓ) ^ v_z := by
          have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
          rw [← zpow_natCast w_n d_pol.natDegree, ← zpow_natCast w_n ℓ, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ hwn_ne]
          have hexp : (d_pol.natDegree : ℤ) * u_z + (ℓ : ℤ) * v_z = 1 := hbez.symm
          rw [hexp, zpow_one]
        have hwn_in_K : w_n ∈ K := by
          rw [hwn_eq]
          refine K.mul_mem (K.zpow_mem hwk_in_K u_z) ?_
          rw [hwn_pow]
          exact K.zpow_mem (hK_rat (q (Fin.last n) : ℚ)) v_z
        exact hwn_not_K hwn_in_K
      intro k
      have hc := congrArg (fun p : K[X] => p.coeff k.val) hg0
      dsimp only [g] at hc
      rw [finset_sum_coeff', Polynomial.coeff_zero, Finset.sum_eq_single k] at hc
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
      · intro j _ hjk
        have hne' : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
      · intro h; exact absurd (Finset.mem_univ k) h
    -- 4) hsum 을 마지막 좌표 k = ε (Fin.last n) 별로 분리해 hlin_indep_wn + ih 적용!
    let coeffK : Fin ℓ → K := fun k =>
      ⟨evalK (fun ε' => P (Fin.snoc ε' k)), ⟨fun ε' => P (Fin.snoc ε' k), rfl⟩⟩
    have hsum_split : ∑ k : Fin ℓ, (coeffK k : ℂ) * w_n ^ k.val = 0 := by
      rw [← hsum]
      symm
      rw [sum_radIdx_succ (fun ε => evalZeta ℓ (P ε) *
        ∏ i : Fin (n + 1), (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [coeffK, evalK]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [Fin.prod_univ_castSucc, Fin.snoc_last]
      have hprod' : ∏ x : Fin n, (((q x.castSucc : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^
          ((Fin.snoc (α := fun _ => Fin ℓ) ε' k x.castSucc).val) = W' ε' := by
        dsimp only [W', q']
        refine Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [hprod']; dsimp only [w_n]; ring
    have hall_zero := hlin_indep_wn coeffK hsum_split
    intro ε
    have hε_eq : ε = Fin.snoc (fun i => ε i.castSucc) (ε (Fin.last n)) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    have hK0 : evalK (fun ε' => P (Fin.snoc ε' (ε (Fin.last n)))) = 0 :=
      congrArg Subtype.val (hall_zero (ε (Fin.last n)))
    have hP0 := ih hinj' hprime' (fun ε' => P (Fin.snoc ε' (ε (Fin.last n)))) hK0 (fun i => ε i.castSucc)
    rwa [← hε_eq] at hP0

/-- **정리 28A.8 (`besicovitch_prime_root_det_ne_zero`, 핵심 비소멸 정리)**:
임의의 소수 `ℓ ≥ 2`, 서로 다른 소수 `q : Fin n → ℕ`, 0이 아닌 정수 벡터 `c : RadIdx n ℓ → ℤ`에 대해:
**`(radMat hℓ.pos q c).det ≠ 0`** (따라서 `1 ≤ |(radMat hℓ.pos q c).det|`)! -/
theorem besicovitch_prime_root_det_ne_zero {n ℓ : ℕ} (hℓ : ℓ.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {c : RadIdx n ℓ → ℤ} (hc : ∃ ε, c ε ≠ 0) :
    (radMat hℓ.pos q c).det ≠ 0 := by
  intro hdet0
  have hprod0 : (∏ a : RadIdx n ℓ, radEigenval q c a) = 0 := by
    rw [← radMat_det_eq_prod_complex hℓ.pos (fun i => (hprime i).pos) c, hdet0, Int.cast_zero]
  obtain ⟨a, _, ha0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  -- 각 ε 에 대해 c ε * ζ^{⟨a, ε⟩} 는 evalZeta ℓ (P ε) 로 표현되며, c ε ≠ 0 ⇒ P ε ≠ 0!
  have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R ∧ R ≠ 0 := fun k => by
    have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
      have hdiv := Nat.div_add_mod k ℓ
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hmod]
    by_cases hlt : k % ℓ < ℓ - 1
    · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_, ?_⟩
      · dsimp only [evalZeta]
        rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
        · simp
        · intro j _ hne; have : j.val ≠ k % ℓ := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro h0
        have := congrFun h0 ⟨k % ℓ, hlt⟩; simp at this
    · have heq : k % ℓ = ℓ - 1 := by omega
      rw [heq]; refine ⟨fun _ => -1, ?_, ?_⟩
      · dsimp only [evalZeta]
        have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
          rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
        have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
          (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
        have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
            (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
          have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
          rwa [Nat.sub_add_cancel hℓ.pos] at h
        rw [hsplit] at hsum0
        have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
            -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hfin]; exact eq_neg_of_add_eq_zero_right hsum0
      · intro h0
        have := congrFun h0 ⟨0, by have := hℓ.two_le; omega⟩; norm_num at this
  let P : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε j =>
    (c ε : ℚ) * (hpow_rep (∑ i : Fin n, (a i).val * (ε i).val)).choose j
  have hsum_P : (∑ ε : RadIdx n ℓ, evalZeta ℓ (P ε) *
      ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val) = 0 := by
    rw [← ha0]; dsimp only [radEigenval]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hez : evalZeta ℓ (P ε) = (c ε : ℂ) * radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) := by
      rw [(hpow_rep (∑ i : Fin n, (a i).val * (ε i).val)).choose_spec.1]
      dsimp only [evalZeta, P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hez]
    have hprod_split : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val) =
        radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) *
        ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val := by
      simp_rw [mul_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_split]; ring
  have hP0 := besicovitch_zeta_linear_indep hℓ hinj hprime P hsum_P
  obtain ⟨ε₀, hε₀⟩ := hc
  have hR_ne := (hpow_rep (∑ i : Fin n, (a i).val * (ε₀ i).val)).choose_spec.2
  have h0 := hP0 ε₀
  apply hR_ne; funext j
  have hj := congrFun h0 j
  dsimp only [P] at hj
  exact (mul_eq_zero.mp hj).resolve_left (Int.cast_ne_zero.mpr hε₀)

end AbcResearch
