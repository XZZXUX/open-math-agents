import OMAReductions.R_mo_303516_R3_H2_R1

/-!
MO 303516, from the explicit linear-forms estimate to the height of
a primitive difference. Apache-2.0.
The explicit linear-forms estimate is from Miyamoto-Renya/ABC-RESEARCH,
https://github.com/Miyamoto-Renya/ABC-RESEARCH (Apache-2.0). We use
the port to Lean 4.33.1 and separate the two prime regimes. Source
notes and change record are in the full proof project at
https://github.com/XZZXUX/open-math-agents/tree/760de54ac53da71765d6819c3d6e90b3cf158e86/research/mo-303516/AbcResearch
-/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p


variable {p : ℕ} {P S : Finset ℕ}
theorem prime_one (hp : Nat.Prime p) : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt

theorem Primes.sub (h : Primes S) (hs : P ⊆ S) : Primes P := fun p he => h p (hs he)

theorem all_prime (N : ℕ) : Primes (Nat.primesLE N) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2

theorem exp_nat_lower (n : ℕ) : (27/10:ℝ)^n ≤ exp n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _


end Sun303516.Analytic
end

-- SunProof.HeightReal
section

noncomputable section
namespace Sun303516.Height
open Real Finset Analytic

def guard (L : ℝ) := 33*L + L^2/50
def d (L : ℝ) := 7 + L/150
def α (L : ℝ) := 2 + L/1000
def β (L u : ℝ) := 9 + L/150 + u/L/40
def rate (L u : ℝ) := (54+24*L)*(7/10) + d L + L*α L + (5+L)*β L u

variable {L u y : ℝ}

theorem log_small {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : x ≤ (27/10:ℝ)^n) :
    log x ≤ n := (log_le_iff_le_exp hx).mpr (hn.trans (exp_nat_lower n))

theorem log_slope {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x/a - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  linarith

theorem log_base (hl : 28 ≤ L) : log L ≤ 5 + L/150 := by
  have h := log_small (x:=150) (n:=6) (by norm_num) (by norm_num)
  norm_num at h
  linarith [log_slope (by linarith : 0 < L) (by norm_num : (0:ℝ)<150)]

theorem log_index (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : log y ≤ d L := by
  have h : 0 < L := by linarith
  have hy' : y ≤ 1950 * (L/150) := by linarith
  have ha := log_small (x:=1950) (n:=8) (by norm_num) (by norm_num)
  norm_num at ha
  refine (log_le_log hy hy').trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  unfold d
  linarith [log_le_sub_one_of_pos (by positivity : 0 < L/150)]

theorem d_exp (hl : 28 ≤ L) : d L ≤ exp (α L) := by
  have h : 0 < d L := by unfold d; linarith
  have ha := log_small (x:=7) (n:=2) (by norm_num) (by norm_num)
  norm_num at ha
  apply (log_le_iff_le_exp h).mp
  have hh := log_slope h (by norm_num : (0:ℝ) < 7)
  unfold α d at *
  linarith

theorem index_exp (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : y ≤ exp (d L) :=
  (log_le_iff_le_exp hy).mp (log_index hl hy hq)

theorem guard_pos (hl : 28 ≤ L) : 0 < guard L := by
  unfold guard
  nlinarith

theorem log_height (hl : 28 ≤ L) (hu : guard L ≤ u) : log (2*u) ≤ β L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have h0 := log_small (x:=80) (n:=5) (by norm_num) (by norm_num)
  norm_num at h0
  have ha : 2*u = 80 * (u/L/40) * L := by field_simp; ring
  rw [ha,log_mul (by positivity) hp.ne',log_mul (by norm_num) (by positivity)]
  unfold β
  linarith [log_le_sub_one_of_pos (by positivity : 0 < u/L/40),log_base hl]

theorem β_mul (hl : 28 ≤ L) (u : ℝ) :
    L * β L u = 9*L + L^2/150 + u/40 := by
  have hp : 0 < L := by linarith
  unfold β
  field_simp

theorem weight1 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    u + L*α L + 2*d L + 8 ≤ 11/10*u := by
  unfold guard at hu
  unfold α d
  nlinarith

theorem weight2 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    11/10*u + L * (β L u + (5 + L/150)) ≤ 2*u := by
  rw [mul_add L,β_mul hl]
  unfold guard at hu
  nlinarith

theorem weight_star (hl : 28 ≤ L) (hu : guard L ≤ u)
    {m w : ℝ} (hm : 0 ≤ m) (hm' : m ≤ L)
    (hw : 0 ≤ w) (hw' : w ≤ u+L*α L+2*d L+8) :
    w + m * log (m*w+2) ≤ 2*u := by
  have h1 := hw'.trans (weight1 hl hu)
  have hp : 0 < L := by linarith
  have hq : 1 ≤ u := by unfold guard at hu; nlinarith
  have hq' : 0 < u := by linarith
  have hp' : 0 ≤ log (m*w+2) := log_nonneg (by nlinarith)
  have hq'' : m*w+2 ≤ 2*u*L := by
    nlinarith only [mul_le_mul hm' h1 hw hp.le,mul_le_mul hl hq (by norm_num) hp.le]
  have h2 : log (m*w+2) ≤ β L u + (5 + L/150) := by
    apply (log_le_log (by positivity) hq'').trans
    rw [log_mul (by positivity) hp.ne']
    exact add_le_add (log_height hl hu) (log_base hl)
  exact (add_le_add h1 (mul_le_mul hm' h2 hp' hp.le)).trans (weight2 hl hu)

theorem rate_pos (hl : 28 ≤ L) (hu : guard L ≤ u) : 0 ≤ rate L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  unfold rate d α β
  positivity

theorem rate_close (hl : 28 ≤ L) (hu : guard L ≤ u) :
    4 + d L + α L + rate L u < u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have he : u/L ≤ u/28 := div_le_div_of_nonneg_left hq.le (by norm_num) hl
  rw [rate,add_mul 5 L,β_mul hl]
  unfold β α d
  unfold guard at hu
  nlinarith

end Sun303516.Height
end
end

-- SunProof.HeightCap
section

noncomputable section
namespace Sun303516.Height
open Real Finset Analytic

variable {L u p b Ω : ℝ} {n : ℕ}

theorem exp_budget (hl : 28 ≤ L) (hn : (n:ℝ) ≤ L) {q : Fin n → ℕ}
    (hq : ∀ i, Nat.Prime (q i)) (hle : ∀ i, (q i:ℝ) ≤ 12*L) :
    0 ≤ (∏ i, log (q i:ℝ)) ∧ (∏ i, log (q i:ℝ)) ≤ exp (L * α L) := by
  have h0 (i : Fin n) : 0 ≤ log (q i:ℝ) := log_nonneg (prime_one (hq i)).le
  have hL : 0 < L := by linarith
  refine ⟨prod_nonneg (fun i _ => h0 i),?_⟩
  calc
    _ ≤ ∏ _ : Fin n, exp (α L) := prod_le_prod (fun i _ => h0 i) fun i _ =>
      (log_index hl (by exact_mod_cast (hq i).pos : (0:ℝ) < q i) (by linarith [hle i])).trans (d_exp hl)
    _ = exp (n * α L) := by rw [prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn (by unfold α; positivity))

theorem cap_weights (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    0 ≤ w + n*log ((n:ℝ)*w+2) ∧ w + n*log ((n:ℝ)*w+2) ≤ 2*u := by
  intro w
  have hL : 0 < L := by linarith
  have hu' := (guard_pos hl).trans_le hu
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hw : 0 ≤ w := by
    unfold w
    linarith only [log_nonneg (by linarith : 1 ≤ 2*b+2),log_nonneg (by linarith : 1 ≤ Ω+2),
      log_nonneg (by linarith : 1 ≤ p+2),log_nonneg (by linarith : 1 ≤ (n:ℝ)+2)]
  have he : (4:ℝ) ≤ exp 2 := by
    have hh := exp_nat_lower 2
    norm_num at hh
    linarith
  have hb1 : log (2*b+2) ≤ u+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp u := one_le_exp_iff.mpr hu'.le
    nlinarith only [hx,hb',he,mul_le_mul_of_nonneg_left he (exp_pos u).le]
  have hΩ1 : log (Ω+2) ≤ L*α L+2 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [exp_add]
    have hx : 1 ≤ exp (L*α L) := one_le_exp_iff.mpr (by unfold α; positivity)
    nlinarith only [hx,hΩ',mul_le_mul_of_nonneg_left he (exp_pos (L*α L)).le]
  have hp1 := log_index hl (by positivity : 0 < p+2) (by linarith)
  have hn1 := log_index hl (by positivity : 0 < (n:ℝ)+2) (by linarith)
  have hlog := log_nonneg (by nlinarith : 1 ≤ (n:ℝ)*w+2)
  refine ⟨by positivity,weight_star hl hu hn0 hn hw ?_⟩
  unfold w
  linarith

theorem power_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L))
    {W : ℝ} (hw : 0 ≤ W) (hw' : W ≤ 2*u) :
    (2:ℝ)^(54+24*n) * p * Ω * W^(5+n) ≤ exp (rate L u) := by
  have hu' := (guard_pos hl).trans_le hu
  have hL : 0 < L := by linarith
  have h1 : (2:ℝ)^(54+24*n) ≤ exp ((54+24*L)*(7/10)) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    exact mul_le_mul (by linarith) (by linarith [log_two_lt_d9]) (log_nonneg (by norm_num)) (by positivity)
  have h2 : p ≤ exp (d L) := by
    rcases hp.eq_or_lt with he|he
    · rw [← he]; positivity
    exact index_exp hl he (by linarith)
  have h3 : W^(5+n) ≤ exp ((5+L)*β L u) := by
    apply (pow_le_pow_left₀ hw hw' (5+n)).trans
    rw [← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    have hh : 1 ≤ 2*u := by unfold guard at hu; nlinarith
    exact mul_le_mul (by linarith) (log_height hl hu) (log_nonneg hh) (by positivity)
  rw [rate,exp_add,exp_add,exp_add]
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 hp (by positivity)) hΩ' hΩ (by positivity))
    h3 (by positivity) (by positivity)

theorem full_cap (hl : 28 ≤ L) (hu : guard L ≤ u) (hn : (n:ℝ) ≤ L)
    (hp : 0 ≤ p) (hp' : p ≤ 12*L) (hb : 0 ≤ b) (hb' : b ≤ exp u)
    (hΩ : 0 ≤ Ω) (hΩ' : Ω ≤ exp (L*α L)) :
    let w := log (2*b+2)+log (Ω+2)+log (p+2)+log ((n:ℝ)+2)+4
    (2:ℝ)^(54+24*n) * p * Ω * (w + n*log ((n:ℝ)*w+2))^(5+n) ≤ exp (rate L u) := by
  obtain ⟨h1,h2⟩ := cap_weights hl hu hn hp hp' hb hb' hΩ hΩ'
  exact power_cap hl hu hn hp hp' hΩ hΩ' h1 h2

theorem total_contra (hl : 28 ≤ L) (hu : guard L ≤ u) :
    2*(log 12 + 12*L * (exp (rate L u) * d L)) < exp u := by
  have hL : 0 < L := by linarith
  have hQ : 12*L ≤ exp (d L) := index_exp hl (by positivity) (by linarith)
  have hd : 0 < d L := by unfold d; positivity
  have he : 1 ≤ exp (rate L u) := one_le_exp_iff.mpr (rate_pos hl hu)
  have h1 : 1 ≤ exp (α L) := one_le_exp_iff.mpr (by unfold α; positivity)
  have h2 : 1 ≤ exp (d L) := one_le_exp_iff.mpr hd.le
  have hp := mul_le_mul hQ (mul_le_mul_of_nonneg_left (d_exp hl) (exp_pos (rate L u)).le)
    (by positivity) (exp_pos (d L)).le
  have h3 : 1 ≤ exp (d L) * (exp (rate L u) * exp (α L)) :=
    one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le he h1)
  have h4 : 24 ≤ exp 4 := by
    have hx := exp_nat_lower 4
    norm_num at hx
    linarith
  apply lt_of_le_of_lt _ (exp_lt_exp.mpr (rate_close hl hu))
  rw [show 4 + d L + α L + rate L u = 4 + (d L + (rate L u + α L)) by ring,
    exp_add,exp_add (d L),exp_add (rate L u)]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12),hp,h3,
    mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ exp (d L) * (exp (rate L u) * exp (α L)))]

end Sun303516.Height
end
end

-- SunProof.HeightFactors
section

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
end
end

-- SunProof.HeightSum
section

noncomputable section
namespace Sun303516.Height
open Finset Real Analytic

variable {x y C p N : ℕ} {L u : ℝ}

theorem erase_ok (hxy : x-y = C) (hc : 0 < C) (hq : x.Coprime y)
    (hp : p ∈ C.primeFactors) : p ∉ x.primeFactors ∧ p ∉ y.primeFactors := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he : C+y = x := by omega
  have hh : C.Coprime y := by rw [← Nat.coprime_add_self_left,he]; exact hq
  have he' := hp.coprime_iff_not_dvd.mp (hh.of_dvd_left hd)
  constructor
  · intro hh
    have hd' := Nat.dvd_of_mem_primeFactors hh
    rw [← he] at hd'
    exact he' ((Nat.dvd_add_iff_right hd).mpr hd')
  · exact fun hh => he' (Nat.dvd_of_mem_primeFactors hh)

theorem three_primes (hn : 5 ≤ N) : 3 ≤ (Nat.primesLE N).card := by
  have he : Nat.primesLE 5 ⊆ Nat.primesLE N := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hn,(Nat.mem_primesLE.mp hp).2⟩
  exact le_trans (by decide +kernel : 3 ≤ (Nat.primesLE 5).card) (card_le_card he)

theorem prime_card (hc : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) :
    (C.primeFactors.card:ℝ) ≤ 12*L ∨ C.primeFactors = ∅ := by
  rcases C.primeFactors.eq_empty_or_nonempty with he|he
  · exact .inr he
  left
  let m := C.primeFactors.max' he
  have hs : C.primeFactors ⊆ Icc 1 m := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,le_max' _ _ hp⟩
  have he' : C.primeFactors.card ≤ m := by simpa [Nat.card_Icc] using card_le_card hs
  exact le_trans (by exact_mod_cast he' : (C.primeFactors.card:ℝ) ≤ m) (hc m (max'_mem ..))

theorem sum_upper (hc : 0 < C) (hl : 28 ≤ L) (_hu : guard L ≤ u)
    (hp : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L)
    (he : ∀ p ∈ C.primeFactors, (C.factorization p:ℝ) ≤ exp (rate L u)) :
    log (C:ℝ) ≤ 12*L*(exp (rate L u)*d L) := by
  have h1 : (C.primeFactors.card:ℝ) ≤ 12*L := by
    rcases prime_card hp with h|h
    · exact h
    rw [h]; simp; linarith
  have h2 : 0 < d L := by unfold d; linarith
  rw [factor_sum hc]
  calc
    _ ≤ ∑ _ ∈ C.primeFactors, exp (rate L u)*d L := by
      refine sum_le_sum fun p hh => ?_
      have hp' := prime_one (Nat.prime_of_mem_primeFactors hh)
      exact mul_le_mul (he p hh) (log_index hl (by linarith) (by linarith [hp p hh]))
        (log_nonneg hp'.le) (exp_pos _).le
    _ = (C.primeFactors.card:ℝ) * (exp (rate L u)*d L) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem primitive_difference (est : Estimate) (hl : 28 ≤ L) (hN : 5 ≤ N)
    (hS : ((Nat.primesLE N).card:ℝ) ≤ L) (hN' : (N:ℝ) ≤ 12*L)
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < C) (hxy : x-y = C) (hq : x.Coprime y)
    (hx' : x ≤ 12*C) (hy' : y ≤ 12*C)
    (hxs : x.primeFactors ⊆ Nat.primesLE N) (hys : y.primeFactors ⊆ Nat.primesLE N)
    (hcs : ∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) :
    bound C < guard L := by
  by_contra! hu
  have he (p) (hp : p ∈ C.primeFactors) : (C.factorization p:ℝ) ≤ exp (rate L (bound C)) := by
    have hh := erase_ok hxy hc hq hp
    let S := (Nat.primesLE N).erase p
    have hs : S ⊆ Nat.primesLE N := erase_subset _ _
    have ht : 2 ≤ S.card := by
      by_cases h : p ∈ Nat.primesLE N
      · unfold S; rw [card_erase_of_mem h]
        have := three_primes hN
        omega
      · unfold S; rw [erase_eq_of_notMem h]
        exact le_trans (by decide) (three_primes hN)
    apply factor_bound est hl hu hc (Nat.prime_of_mem_primeFactors hp) (hcs p hp)
      hx hy hxy hx' hy' ((all_prime N).sub hs) _ (notMem_erase _ _) ht
      ((Nat.cast_le.mpr (card_le_card hs)).trans hS)
    · exact fun q hh' => mem_erase.mpr ⟨fun eq => hh.1 (eq ▸ hh'),hxs hh'⟩
    · exact fun q hh' => mem_erase.mpr ⟨fun eq => hh.2 (eq ▸ hh'),hys hh'⟩
    · intro q hh'
      exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp (hs hh')).1).trans hN'
  have hh := sum_upper hc hl hu hcs he
  have hm := total_contra hl hu
  rw [exp_bound hc,log_mul (by norm_num) (by positivity)] at hm
  linarith

end Sun303516.Height
end
end

open Sun303516.Height

theorem OMA.solution : OMA.R_mo_303516_R3_H2_R1.H3 := by
  intro baker L N a b C hl hn hl' hn' ha hb hc hxy hq ha' hb' hxs hys hcs
  refine primitive_difference ?_ hl hn hl' hn' ha hb hc hxy hq ha' hb' hxs hys hcs
  intro L u n p B q a b hl hu hn hn' hp hp' hi hq hq' hno hB hB' ha hb he
  have hv := baker hn hp hi hq hno hB ha hb he
  obtain ⟨h1,h2⟩ := exp_budget hl hn' hq hq'
  exact hv.trans (full_cap hl hu hn' (Nat.cast_nonneg p) hp' (Nat.cast_nonneg B) hB' h1 h2)
