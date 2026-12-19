import OMAReductions.R_mo_303516_R3_H3_R1

/-!
MO 303516. A cyclic-prime sieve and two separation bounds. Apache-2.0.

The damped product controls the loss from deleting the last three
quarters of a logarithmic interval. Restricting the sieve weight to the
remaining quarter improves the product bound first to 90, then to 85.
The corresponding shifts are 344-smooth, so only 67 odd prime columns
are needed. The rows for these columns are the explicit premise.
A second, smaller 23-column certificate is proved here in full.

For either certificate, reduction modulo three proves full rank.
Cramer's rule and divisibility of the determinant by a large power of
two exclude every nonzero short relation, not just the tested rows.
-/


-- SunProof.FourierBasic
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate

def phase (t : ℝ) : ℂ := Complex.exp ((↑(2*π*t) : ℂ)*Complex.I)
def F (A : Finset ℕ) (t : ℝ) : ℂ := ∑ n ∈ A, (phase t)^n

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem cast_sq (x : ℂ) : (↑(‖x‖^2) : ℂ) = x*conj x := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem phase_conj (t : ℝ) : phase t * conj (phase t) = 1 := by
  rw [← cast_sq,norm_phase]; norm_num

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  calc
    _ = phase (s-t) * (phase t * conj (phase t)) := by rw [phase_conj,mul_one]
    _ = _ := by rw [← mul_assoc,← phase_add,sub_add_cancel]

theorem phase_nat (s : ℝ) (n : ℕ) : phase ((n:ℝ)*s) = phase s ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

theorem phase_natCast (n : ℕ) : phase n = 1 := by
  have h : phase 1 = 1 := by
    unfold phase
    rw [mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,Complex.exp_two_pi_mul_I]
  simpa [h] using phase_nat 1 n

theorem phase_period (s : ℝ) (n : ℕ) : phase (s + n) = phase s := by
  rw [phase_add,phase_natCast,mul_one]

theorem phase_period_F (A : Finset ℕ) (s : ℝ) (n : ℕ) : F A (s + n) = F A s := by
  simp only [F,phase_period]

theorem phase_one_iff (s : ℝ) : phase s = 1 ↔ ∃ n : ℤ, s = n := by
  rw [phase,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,he⟩
    refine ⟨n,?_⟩
    have hπ : (2:ℂ)*π*Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ hπ ((by push_cast; ring : (s:ℂ)*(2*π*Complex.I) =
      (↑(2*π*s) : ℂ)*Complex.I).trans he)
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩

def geom (N : ℕ) (z : ℂ) := ∑ n ∈ range N, z^n

theorem norm_geom_one (N : ℕ) : ‖geom N 1‖ = (N:ℝ) := by simp [geom]

theorem norm_geom_neg (N : ℕ) (x y : ℝ) :
    ‖geom N (phase (x-y))‖ = ‖geom N (phase (y-x))‖ := by
  rw [← Complex.norm_conj (geom N (phase (y-x)))]
  unfold geom
  simp only [map_sum,map_pow,phase_sub,map_mul,starRingEnd_apply,star_star]
  simp only [← starRingEnd_apply, mul_comm (conj (phase y))]

theorem norm_geom_le (N : ℕ) (x : ℝ) (h : phase x ≠ 1) :
    ‖geom N (phase x)‖ ≤ 2 / ‖phase x-1‖ := by
  unfold geom
  rw [geom_sum_eq h,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (by rw [norm_pow,norm_phase,norm_one]; norm_num)

theorem chord_sq (t : ℝ) : ‖phase t-1‖ ^ 2 = 4 * sin (π*t)^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub, Complex.normSq_eq_norm_sq,norm_phase,
      Complex.normSq_one, map_one,mul_one]
  have he : (phase t).re = cos (2*(π*t)) := by
    rw [phase,Complex.exp_mul_I,Complex.add_re,Complex.mul_I_re,Complex.cos_ofReal_re,
      Complex.sin_ofReal_im,mul_assoc]
    ring
  rw [he, cos_two_mul]
  linarith [sin_sq_add_cos_sq (π*t)]

theorem chord_lo (t : ℝ) (ht : 0 ≤ t) (hh : t ≤ 1/2) : 4*t ≤ ‖phase t-1‖ := by
  have hπ := Real.pi_pos
  have hs := Real.mul_le_sin (x:=π*t) (by positivity) (by nlinarith)
  have he : 2/π * (π*t) = 2*t := by field_simp
  rw [he] at hs
  nlinarith only [ht,hs,chord_sq t,norm_nonneg (phase t-1)]

theorem chord_pos (t : ℝ) (ht : 0 ≤ t) (he : t ≤ 1) :
    4 * min t (1-t) ≤ ‖phase t - 1‖ := by
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]
    exact chord_lo t ht (by linarith)
  · rw [min_eq_right h]
    have hs : sin (π*(1-t)) = sin (π*t) := by rw [mul_sub,mul_one,sin_pi_sub]
    have hq := chord_sq (1-t)
    rw [hs,← chord_sq] at hq
    rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
    exact chord_lo _ (by linarith) (by linarith)

theorem chord_abs (t : ℝ) (he : |t| ≤ 1) :
    4*min |t| (1-|t|) ≤ ‖phase t-1‖ := by
  have hq := chord_sq |t|
  have hs : sin (π*|t|)^2 = sin (π*t)^2 := by
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,mul_neg,Real.sin_neg,neg_sq]
  rw [hs,← chord_sq] at hq
  rw [← (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq]
  exact chord_pos _ (abs_nonneg _) he

theorem complex_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖^2 ≤ (∑ i ∈ s, ‖a i‖^2) * (∑ i ∈ s, ‖b i‖^2) := by
  have hi := norm_sum_le s (fun i => a i * b i)
  simp only [norm_mul] at hi
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖))

theorem complex_card {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖a i‖^2 := by
  simpa using complex_cauchy s (fun _ => 1) a

end Sun303516.Analytic
end
end

-- SunProof.Harmonic
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def D (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p:ℝ) / (p-1:ℝ)
def moment (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p / (p-1:ℝ)
def smooth (S : Finset ℕ) (N : ℕ) :=
  (Icc 1 N).filter (fun n => n.primeFactors ⊆ S)

def W (S : Finset ℕ) (N : ℕ) (t : ℝ) := ∑ n ∈ smooth S N, (t-log n)/(n:ℝ)

variable {P S : Finset ℕ} {p q N M : ℕ} {t : ℝ}

theorem prime_one (hp : Nat.Prime p) : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt

theorem Primes.sub (h : Primes S) (hs : P ⊆ S) : Primes P := fun p he => h p (hs he)

theorem D_pos (h : Primes S) : 0 < D S := by
  apply Finset.prod_pos
  intro p hp
  have := prime_one (h p hp)
  exact div_pos (by linarith) (by linarith)

theorem D_one (h : Primes S) : 1 ≤ D S := by
  apply Finset.one_le_prod
  intro p hp
  have := prime_one (h p hp)
  exact (one_le_div (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith)

theorem D_mono (h : Primes S) (hs : P ⊆ S) : D P ≤ D S := by
  have hd := D_one (h.sub (sdiff_subset : S \ P ⊆ S))
  have hpos := D_pos (h.sub hs)
  have hh : D (S \ P) * D P = D S := Finset.prod_sdiff hs
  simpa only [one_mul,hh] using mul_le_mul_of_nonneg_right hd hpos.le

theorem moment_nonneg (h : Primes S) : 0 ≤ moment S := by
  apply Finset.sum_nonneg
  intro p hp
  have := prime_one (h p hp)
  exact div_nonneg (Real.log_nonneg this.le) (by linarith)

theorem mem_smooth {n : ℕ} : n ∈ smooth S N ↔ 1 ≤ n ∧ n ≤ N ∧ n.primeFactors ⊆ S := by
  simp [smooth, and_assoc]

theorem W_split (hp : Nat.Prime p) (hn : p ∉ S) (N : ℕ) (t : ℝ) :
    W (insert p S) N t = W S N t + W (insert p S) (N/p) (t-log p) / p := by
  have hd : ∀ n ∈ smooth (insert p S) N, (p ∉ n.primeFactors ↔ n.primeFactors ⊆ S) := by
    intro n h
    obtain ⟨_,_,hinc⟩ := mem_smooth.mp h
    exact ⟨fun h' q hq => (mem_insert.mp (hinc hq)).resolve_left (by
      rintro rfl; contradiction), fun h' h'' => hn (h' h'')⟩
  have hT : (smooth (insert p S) N).filter (fun n => ¬ p ∣ n) = smooth S N := by
    ext n
    rw [mem_filter]
    constructor
    · rintro ⟨hh,hp'⟩
      exact mem_smooth.mpr ⟨(mem_smooth.mp hh).1,(mem_smooth.mp hh).2.1,
        (hd n hh).mp (fun e => hp' (Nat.dvd_of_mem_primeFactors e))⟩
    · intro h
      obtain ⟨h1,h2,h3⟩ := mem_smooth.mp h
      exact ⟨mem_smooth.mpr ⟨h1,h2,fun a ha => mem_insert_of_mem (h3 ha)⟩,
        fun he => hn (h3 (Nat.mem_primeFactors.mpr ⟨hp,he,by omega⟩))⟩
  unfold W
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => p ∣ n), hT, add_comm]
  congr 1
  rw [Finset.sum_div]
  symm
  apply Finset.sum_bij (fun n _ => p*n)
  · intro n hn'
    obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hn'
    refine mem_filter.mpr ⟨mem_smooth.mpr ⟨Nat.mul_pos hp.pos h1,
      by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp h2, ?_⟩,dvd_mul_right _ _⟩
    rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self ..)) h3
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he
  · intro b hb
    obtain ⟨hm,hb⟩ := mem_filter.mp hb
    obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hm
    obtain ⟨a,rfl⟩ := hb
    have ha := Nat.pos_of_mul_pos_left h1
    refine ⟨a,mem_smooth.mpr ⟨ha,(Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm]),?_⟩,rfl⟩
    rw [Nat.primeFactors_mul hp.ne_zero ha.ne'] at h3
    exact (union_subset_iff.mp h3).2
  · intro a ha
    have ha' := (mem_smooth.mp ha).1
    have hp' := hp.pos
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    ring

theorem W_zero (S : Finset ℕ) (t : ℝ) : W S 0 t = 0 := by simp [W,smooth]

theorem W_empty (hN : 0 < N) (t : ℝ) : W ∅ N t = t := by
  have h1 : smooth ∅ N = {1} := by
    ext n
    rw [mem_smooth, mem_singleton]
    constructor
    · rintro ⟨hn,_,h⟩
      by_contra ne
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
      exact notMem_empty p (h (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    · rintro rfl
      simp; omega
  simp [W,h1]

theorem W_lower (hp : Primes S) (hN : t ≤ log ((N:ℝ)+1)) :
    D S * (t - moment S) ≤ W S N t := by
  induction N using Nat.strong_induction_on generalizing S t with
  | h N ih =>
    by_cases he : N = 0
    · subst N
      simp at hN
      rw [W_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (D_pos hp).le (sub_nonpos.mpr (hN.trans (moment_nonneg hp)))
    induction S using Finset.induction_on with
    | empty => simp [W_empty (Nat.pos_of_ne_zero he), D, moment]
    | @insert p S hn ihS =>
      have pr := hp p (mem_insert_self ..)
      have h1 := pr.one_lt
      have hp1 := prime_one pr
      have hP := hp.sub (subset_insert p S)
      have hlt : N/p < N := Nat.div_lt_self (by omega) h1
      have hmul : N+1 ≤ (N/p+1)*p := by
        have h := Nat.mod_add_div N p
        have h' := Nat.mod_lt N pr.pos
        rw [add_mul,one_mul,mul_comm]
        omega
      have haux : t-log p ≤ log ((↑(N/p):ℝ)+1) := by
        have h' : (N:ℝ)+1 ≤ ((↑(N/p):ℝ)+1)*p := by exact_mod_cast hmul
        have l := hN.trans (log_le_log (by positivity) h')
        rw [log_mul (by positivity) (by linarith)] at l
        linarith
      have hstep := ih (N/p) hlt hp haux
      rw [W_split pr hn]
      apply le_trans _ (add_le_add (ihS hP) (div_le_div_of_nonneg_right hstep (by linarith)))
      unfold D moment
      rw [prod_insert hn,sum_insert hn]
      have hp0 : (p:ℝ) ≠ 0 := by linarith
      have hm : (p:ℝ) - 1 ≠ 0 := by linarith
      apply le_of_eq
      field_simp
      ring

theorem smooth_mono (h : M ≤ N) : smooth S M ⊆ smooth S N := by
  intro i hi
  obtain ⟨h1,h2,h3⟩ := mem_smooth.mp hi
  exact mem_smooth.mpr ⟨h1,h2.trans h,h3⟩

theorem W_mono (hN : log N ≤ t) (h : M ≤ N) {u : ℝ} (hu : u ≤ t) :
    W S M u ≤ W S N t := by
  apply le_trans (b := W S M t)
  · exact sum_le_sum fun n _ => div_le_div_of_nonneg_right (by linarith) (by positivity)
  · refine sum_le_sum_of_subset_of_nonneg (smooth_mono h) ?_
    intro i hi _
    obtain ⟨h1,h2,_⟩ := mem_smooth.mp hi
    have hl : log i ≤ log N := log_le_log (by positivity) (by exact_mod_cast h2)
    exact div_nonneg (by linarith) (by positivity)

theorem W_ratio_insert (hp : Nat.Prime p) (hn : p ∉ S) (ht : log N ≤ t) :
    W (insert p S) N t ≤ (p:ℝ) / (p-1:ℝ) * W S N t := by
  have hi := W_mono (S:=insert p S) ht (Nat.div_le_self N p)
    (sub_le_self t (log_nonneg (prime_one hp).le))
  have he := W_split hp hn N t
  have h1 := prime_one hp
  have hpos : 0 < (p:ℝ) := by linarith
  have he' : (p:ℝ)*(W (insert p S) N t - W S N t) = W (insert p S) (N/p) (t-log p) := by
    conv_lhs => rw [he,add_sub_cancel_left]
    field_simp
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  linarith

theorem W_ratio {P S : Finset ℕ} (h : Primes S) (hs : P ⊆ S) (ht : log N ≤ t) :
    W S N t * D P ≤ W P N t * D S := by
  by_cases he : S = P
  · subst S; exact le_rfl
  have hex : ∃ p ∈ S, p ∉ P := by
    by_contra! hle
    exact he (Finset.Subset.antisymm (fun p h' => hle p h') hs)
  obtain ⟨p,hp,hp'⟩ := hex
  have hh : P ⊆ S.erase p := by
    intro a ha
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hs ha⟩
  have ih := W_ratio (h.sub (erase_subset p S)) hh ht
  suffices step : ∀ U : Finset ℕ, P ⊆ U → p ∉ U → Primes (insert p U) →
      W U N t * D P ≤ W P N t * D U →
      W (insert p U) N t * D P ≤ W P N t * D (insert p U) by
    simpa only [insert_erase hp] using step (S.erase p) hh (notMem_erase _ _)
      (by rwa [insert_erase hp]) ih
  intro S hPS hn h ih
  ·
    have hp := h p (mem_insert_self ..)
    have hh := h.sub (subset_insert p S)
    have h1 := prime_one hp
    have hp0 : 0 ≤ (p:ℝ)/(p-1:ℝ) := div_nonneg (by linarith) (by linarith)
    have hD : D (insert p S) = p/(p-1:ℝ) * D S := Finset.prod_insert hn
    apply le_trans (mul_le_mul_of_nonneg_right (W_ratio_insert hp hn ht)
      (D_pos (hh.sub hPS)).le)
    rw [mul_assoc, hD, mul_left_comm (W P N t)]
    exact mul_le_mul_of_nonneg_left ih hp0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hp

theorem smooth_all (h : N ≤ M) : smooth (Nat.primesLE M) N = Icc 1 N := by
  apply Finset.filter_true_of_mem
  intro n hn p hp
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h1 (Nat.dvd_of_mem_primeFactors hp)).trans
    (h2.trans h),Nat.prime_of_mem_primeFactors hp⟩

theorem discrete_upper (N : ℕ) (t : ℝ) (hn : 0 < N) (ht : log N ≤ t) :
    ∑ n ∈ Icc 1 N, (t-log n)/(n:ℝ) ≤ t + t^2/2 - (t-log N)^2/2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hlo : log n ≤ log (n+1:ℕ) := log_le_log hn' (by simp)
    have haux := ih (by omega) (hlo.trans ht)
    have hlog : 1 / (↑(n+1:ℕ):ℝ) ≤ log (n+1:ℕ) - log n := by
      rw [← log_div hq.ne' hn'.ne']
      apply le_trans _ (one_sub_inv_le_log_of_pos (div_pos hq hn'))
      rw [inv_div]
      push_cast
      field_simp
      linarith
    rw [sum_Icc_succ_top (by omega)]
    have hh := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr ht)
    rw [← mul_div_assoc,mul_one] at hh
    nlinarith only [haux,hh,sq_nonneg (log (n+1:ℕ)-log n)]

theorem discrete_lower (N : ℕ) (t : ℝ) (ht : log N ≤ t) :
    t^2/2 - (t-log (N+1:ℕ))^2/2 ≤ ∑ n ∈ Icc 1 N, (t-log n)/(n:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ht' : log n ≤ t := by
      by_cases he : n = 0
      · subst n; simpa using ht
      · exact (log_le_log (by positivity : 0 < (n:ℝ)) (by simp : (n:ℝ) ≤ (↑(n+1:ℕ):ℝ))).trans ht
    have haux := ih ht'
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hr : 0 < (↑(n+1+1:ℕ):ℝ) := by positivity
    have hd : log (n+1+1:ℕ) - log (n+1:ℕ) ≤ 1 / (↑(n+1:ℕ):ℝ) := by
      rw [← log_div hr.ne' hq.ne']
      apply le_trans (log_le_sub_one_of_pos (div_pos hr hq)) _
      push_cast
      field_simp
      linarith
    rw [sum_Icc_succ_top (by omega)]
    have hh := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht)
    rw [← mul_div_assoc,mul_one] at hh
    nlinarith only [haux,hh,sq_nonneg (log (n+1+1:ℕ) - log (n+1:ℕ))]

theorem W_all_lower (h : N ≤ M) :
    (log N)^2/2 ≤ W (Nat.primesLE M) N (log N) := by
  rw [W,smooth_all h]
  by_cases he : N = 0
  · simp [he]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have hlog : log n ≤ log (n+1:ℕ) := by
    by_cases hz : n=0
    · simp [hz]
    exact log_le_log (by positivity) (by simp)
  have hh := discrete_lower n (log (n+1:ℕ)) hlog
  rw [sum_Icc_succ_top (by omega)]
  simpa using hh

end Sun303516.Analytic
end
end

-- SunProof.Mertens
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {S : Finset ℕ} {N p : ℕ}

theorem all_prime (N : ℕ) : Primes (Nat.primesLE N) :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2

theorem D_moment (h : Primes S) : D S ≤ 2 * (moment S + 1) := by
  let t := 2 * (moment S + 1)
  have hm := moment_nonneg h
  have ht : 0 < t := by unfold t; linarith
  let n := ⌊exp t⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff (exp_pos t).le).mpr (by
    rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr ht.le)
  have hl : log n ≤ t := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < n)).mpr
    (Nat.floor_le (exp_pos t).le)
  have hhi : t ≤ log ((n:ℝ)+1) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  have haux : W S n t ≤ ∑ i ∈ Icc 1 n, (t-log i)/(i:ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) ?_
    intro i hi _
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    have hlog : log i ≤ log n := log_le_log (by positivity) (by exact_mod_cast h2)
    exact div_nonneg (by linarith) (by positivity)
  have hfull := ((W_lower h hhi).trans haux).trans (discrete_upper n t hn hl)
  have hsq := sq_nonneg (t-log n)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < moment S+2)
  dsimp only [t] at hfull hsq
  nlinarith only [hfull,hsq]

theorem factorial_floor {p N : ℕ} (hp : Nat.Prime p) :
    N/p ≤ N.factorial.factorization p := by
  have hd := Nat.factorial_dvd_factorial (Nat.mul_div_le N p)
  have hh := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr hd
  have hh' := hh p
  rw [Nat.factorization_factorial_mul hp] at hh'
  omega

theorem factorial_log (N : ℕ) :
    log N.factorial = ∑ p ∈ Nat.primesLE N, (N.factorial.factorization p : ℝ)*log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (by simp)
  rw [Nat.support_factorization]
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primesLE.mpr ⟨h.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp),h⟩

theorem prime_log_sum (hN : 0 < N) :
    ∑ p ∈ Nat.primesLE N, log p/(p:ℝ) ≤ log N + log 4 := by
  have hpos : (0:ℝ) < N := by positivity
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add, mul_sum]
  have hlog : log N.factorial ≤ N*log N := by
    have ht : (N.factorial:ℝ) ≤ (N:ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    have hf := Nat.factorial_pos N
    simpa only [Real.log_pow] using log_le_log (by positivity) ht
  have hθ : (∑ p ∈ Nat.primesLE N, log p) ≤ N * log 4 := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log,mul_comm]
    exact Chebyshev.theta_le_log4_mul_x hpos.le
  apply le_trans _ (add_le_add hlog hθ)
  rw [factorial_log,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hp1 := prime_one hpr
  have hp0 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) ≤ ((N.factorial.factorization p : ℝ)+1)*p := by
    have hf := factorial_floor (N:=N) hpr
    have := Nat.lt_div_mul_add (a:=N) hpr.pos
    exact_mod_cast (show N ≤ (N.factorial.factorization p+1)*p by
      rw [add_mul,one_mul]
      exact this.le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right p hf) p))
  rw [← mul_div_assoc,div_le_iff₀ hp0]
  nlinarith only [mul_le_mul_of_nonneg_right hn (log_nonneg hp1.le)]

theorem log_root (x : ℝ) (hx : 0 < x) : log x ≤ (4/5) * √x := by
  have hr := sqrt_pos_of_pos hx
  have hz := Real.log_le_sub_one_of_pos (show 0 < √x/(5/2) by positivity)
  have hk : log (5/2) ≤ 1 := (log_le_iff_le_exp (by norm_num : (0:ℝ)<5/2)).mpr
    (by linarith [Real.exp_one_gt_d9])
  rw [log_div hr.ne' (by norm_num),Real.log_sqrt hx.le] at hz
  linarith

theorem log_tail_step {x : ℝ} (hx : 2 ≤ x) :
    log x / (x*(x-1)) ≤ 2 * (1/√(x-1)-1/√x) := by
  have h : 0 < x := by linarith
  have ht : 0 < x-1 := by linarith
  have hu := sqrt_pos_of_pos h
  have hv := sqrt_pos_of_pos ht
  have hsq := sq_sqrt h.le
  have hsq' := sq_sqrt ht.le
  have hr : √x ≤ (3/2) * √(x-1) := by nlinarith
  have hm : log x * (√x + √(x-1)) ≤ 2 * (√x*√(x-1)) := by
    have hl := mul_le_mul_of_nonneg_right (log_root x h) (add_pos hu hv).le
    nlinarith only [hl, mul_le_mul_of_nonneg_left hr hu.le]
  have he : √x - √(x-1) = 1/(√x+√(x-1)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  rw [one_div,one_div,inv_sub_inv hv.ne' hu.ne',he]
  rw [show x*(x-1) = (√x * √(x-1))^2 by rw [mul_pow,hsq,hsq']]
  have ho := le_div_iff₀ (show 0 < √x + √(x-1) by positivity) |>.mpr hm
  apply le_trans (div_le_div_of_nonneg_right ho (by positivity))
  apply le_of_eq
  field_simp

theorem log_tail (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) ≤ 2*(1-1/√(N:ℝ)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · simp [he]
    rw [sum_Icc_succ_top (by omega)]
    have hh := log_tail_step (x:=↑(n+1:ℕ)) (by exact_mod_cast (by omega : 2 ≤ n+1))
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh ⊢
    linarith only [ih (by omega),hh]

theorem moment_all (hN : 0 < N) : moment (Nat.primesLE N) ≤ log N + 4 := by
  have ht : (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) ≤
      ∑ n ∈ Icc 2 N, log n / ((n:ℝ)*(n-1:ℝ)) := by
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨h,hp⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨hp.two_le,h⟩
    · intro n hn _
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have he : moment (Nat.primesLE N) = (∑ p ∈ Nat.primesLE N, log p/(p:ℝ)) +
      (∑ p ∈ Nat.primesLE N, log p / ((p:ℝ)*(p-1:ℝ))) := by
    rw [moment, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := prime_one (all_prime N p hp)
    have h1 : (p:ℝ) ≠ 0 := by linarith
    have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hr : 0 ≤ 1 / √(N:ℝ) := by positivity
  rw [he]
  linarith only [ht,log_tail hN,prime_log_sum hN,h4,hr]

theorem product_all (hN : 0 < N) : D (Nat.primesLE N) ≤ 2*(log N + 5) := by
  linarith [D_moment (all_prime N), moment_all hN]

end Sun303516.Analytic

end
end

-- SunProof.Weights
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {N z : ℕ} {P S U Q : Finset ℕ}

theorem reciprocal_smooth (h : Primes S) (N : ℕ) :
    ∑ n ∈ smooth S N, 1/(n:ℝ) ≤ D S := by
  by_cases hn : N = 0
  · simpa [hn,smooth] using (D_pos h).le
  let a := ∑ n ∈ smooth S N, 1/(n:ℝ)
  let b := ∑ n ∈ smooth S N, log n/(n:ℝ)
  have hmain (t : ℝ) (ht : log N ≤ t) : t * (a - D S) ≤ b := by
    have hw := W_ratio (P:=∅) h (empty_subset S) ht
    rw [W_empty (Nat.pos_of_ne_zero hn), show D ∅ = 1 by simp [D],mul_one] at hw
    have hE : W S N t = t*a-b := by
      unfold W a b
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [hE] at hw
    linarith
  change a ≤ D S
  by_contra! he
  have he' := sub_pos.mpr he
  have hh := hmain (max (log N) ((b+1)/(a-D S))) (le_max_left ..)
  have ha := (div_le_iff₀ he').mp (le_max_right (log N) ((b+1)/(a-D S)))
  linarith

theorem log_harmonic (N : ℕ) : log (N+1:ℕ) ≤ ∑ n ∈ Icc 1 N, 1/(n:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hr : 0 < (↑(n+1+1:ℕ):ℝ) := by positivity
    have hd : log (n+1+1:ℕ) - log (n+1:ℕ) ≤ 1 / (↑(n+1:ℕ):ℝ) := by
      rw [← log_div hr.ne' hq.ne']
      apply le_trans (log_le_sub_one_of_pos (div_pos hr hq)) _
      push_cast
      field_simp
      linarith
    exact (sub_le_iff_le_add'.mp hd).trans (add_le_add_left ih _)

abbrev Pair := (_ : ℕ) × ℕ
def pairs (S : Finset ℕ) (z : ℕ) : Finset Pair :=
  (smooth S z).sigma (fun b => Icc 1 (z/b))

theorem mem_pairs {a : Pair} :
    a ∈ pairs S z ↔ 0 < a.1 ∧ 0 < a.2 ∧ a.2*a.1 ≤ z ∧ a.1.primeFactors ⊆ S := by
  rw [pairs,mem_sigma,mem_smooth,mem_Icc]
  constructor
  · rintro ⟨⟨h1,_,h3⟩,h2,h4⟩
    exact ⟨h1,h2,(Nat.le_div_iff_mul_le h1).mp h4,h3⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,(Nat.le_mul_of_pos_left _ h2).trans h3,h4⟩,h2,(Nat.le_div_iff_mul_le h1).mpr h3⟩

def pairWt (a : Pair) : ℝ := 1/(↑a.2*(a.1:ℝ))

theorem W_pairs (S : Finset ℕ) (z : ℕ) :
    W S z (log z) ≤ ∑ a ∈ pairs S z, pairWt a := by
  rw [W,pairs,sum_sigma]
  apply sum_le_sum
  intro b hb
  obtain ⟨h1,h2,_⟩ := mem_smooth.mp hb
  have hbp : (0:ℝ) < b := by positivity
  have hz : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hle : (z:ℝ) / b ≤ ↑(z/b+1:ℕ) := by
    rw [div_le_iff₀ hbp]
    exact_mod_cast (show z ≤ (z/b+1)*b by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add (a:=z) h1).le)
  have hlog := (log_le_log (div_pos hz hbp) hle).trans (log_harmonic (z/b))
  rw [log_div hz.ne' hbp.ne'] at hlog
  apply le_trans (div_le_div_of_nonneg_right hlog hbp.le)
  rw [Finset.sum_div]
  exact le_of_eq (sum_congr rfl (fun i _ => by simp only [pairWt]; ring))

def base (U : Finset ℕ) := ∏ p ∈ U, p
def supports (z : ℕ) := (Nat.primesLE z).powerset.filter (fun U => base U ≤ z)

theorem Primes.base_pos (h : Primes U) : 0 < base U :=
  Finset.prod_pos fun p hp => (h p hp).pos

theorem support_iff : U ∈ supports z ↔ Primes U ∧ base U ≤ z := by
  rw [supports, mem_filter,mem_powerset]
  exact ⟨fun hh => ⟨(all_prime z).sub hh.1,hh.2⟩,fun ⟨h,hb⟩ =>
    ⟨fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd h.base_pos (Finset.dvd_prod_of_mem (fun t => t) hp)).trans hb,h p hp⟩,hb⟩⟩

def radPair (a : Pair) := (a.2*a.1).primeFactors

theorem pair_support (S : Finset ℕ) (z : ℕ) : ∀ a ∈ pairs S z, radPair a ∈ supports z := by
  intro a ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  rw [support_iff]
  exact ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
    (Nat.le_of_dvd (Nat.mul_pos h2 h1) (Nat.prod_primeFactors_dvd _)).trans h3⟩

theorem pair_subsupport (S U : Finset ℕ) (z : ℕ) :
    ∀ a ∈ (pairs S z).filter (fun a => radPair a = U), a.1.primeFactors ∈ (U ∩ S).powerset := by
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,_,h3⟩ := mem_pairs.mp ha
  rw [mem_powerset,subset_inter_iff,← h,radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  exact ⟨subset_union_right, h3⟩

def liftPair (U Q : Finset ℕ) (a : Pair) : ℕ × ℕ :=
  (a.2/base (U \ Q), a.1/base Q)

def depairs (S U Q : Finset ℕ) (z : ℕ) :=
  ((pairs S z).filter (fun a => radPair a = U)).filter (fun a => a.1.primeFactors = Q)

theorem quotient_smooth {a b : ℕ} (ha : 0 < a) (hz : a ≤ z) (hd : b ∣ a)
    (hs : a.primeFactors ⊆ S) : a/b ∈ smooth S z := by
  have hb := Nat.pos_of_dvd_of_pos hd ha
  exact mem_smooth.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hb,(Nat.div_le_self _ _).trans hz,
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) ha.ne').trans hs⟩

theorem liftPair_spec {a : Pair} (ha : a ∈ depairs S U Q z) :
    liftPair U Q a ∈ smooth U z ×ˢ smooth Q z ∧
    base (U \ Q)*(liftPair U Q a).1 = a.2 ∧ base Q*(liftPair U Q a).2 = a.1 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp ha
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  subst U Q
  rw [radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  have hsub : (a.2.primeFactors ∪ a.1.primeFactors) \ a.1.primeFactors ⊆ a.2.primeFactors := by
    intro t ht
    exact (mem_union.mp (mem_sdiff.mp ht).1).resolve_right (mem_sdiff.mp ht).2
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub).trans
    (Nat.prod_primeFactors_dvd a.2)
  have he := Nat.prod_primeFactors_dvd a.1
  exact ⟨mem_product.mpr ⟨quotient_smooth h2 ((Nat.le_mul_of_pos_right _ h1).trans h3) hd
    subset_union_left, quotient_smooth h1 ((Nat.le_mul_of_pos_left _ h2).trans h3) he (Subset.refl _)⟩,
    Nat.mul_div_cancel' hd,Nat.mul_div_cancel' he⟩

theorem group_bound (h : Primes U) (hq : Q ⊆ U) (S : Finset ℕ) (z : ℕ) :
    (∑ a ∈ depairs S U Q z, pairWt a) ≤ D U * D Q / (base U:ℝ) := by
  let f : ℕ × ℕ → ℝ := fun v => (1/(v.1:ℝ)) * (1/(v.2:ℝ)) / (base U:ℝ)
  have hv : Set.InjOn (liftPair U Q) (depairs S U Q z) := by
    intro a ha b hb he
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    obtain ⟨_,hb1,hb2⟩ := liftPair_spec hb
    rw [he] at ha1 ha2
    exact Sigma.ext (ha2.symm.trans hb2) (heq_of_eq (ha1.symm.trans hb1))
  have hw (a : Pair) (ha : a ∈ depairs S U Q z) : pairWt a = f (liftPair U Q a) := by
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    have he : a.2*a.1 = (liftPair U Q a).1 * (liftPair U Q a).2 * base U := by
      calc
        _ = (base (U \ Q)*(liftPair U Q a).1) * (base Q*(liftPair U Q a).2) :=
          congrArg₂ Nat.mul ha1.symm ha2.symm
        _ = _ := by rw [mul_mul_mul_comm,show base (U \ Q) * base Q = base U from prod_sdiff hq,mul_comm]
    rw [pairWt,← Nat.cast_mul,he]
    dsimp only [f]
    push_cast
    ring
  have hsub : (depairs S U Q z).image (liftPair U Q) ⊆ smooth U z ×ˢ smooth Q z := by
    intro x h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact (liftPair_spec ha).1
  calc
    _ = ∑ v ∈ (depairs S U Q z).image (liftPair U Q), f v := by
      rw [sum_image hv]; exact sum_congr rfl hw
    _ ≤ ∑ v ∈ smooth U z ×ˢ smooth Q z, f v := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp only [f]; positivity)
    _ = (∑ i ∈ smooth U z, 1/(i:ℝ)) * (∑ i ∈ smooth Q z, 1/(i:ℝ)) / (base U:ℝ) := by
      rw [sum_product,sum_mul,sum_div]
      exact sum_congr rfl fun i _ => by rw [mul_sum,sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (reciprocal_smooth h z)
        (reciprocal_smooth (h.sub hq) z) (sum_nonneg fun _ _ => by positivity) (D_pos h).le)
        (by positivity)

def factor (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then 2/((p:ℝ)-2) else 1/((p:ℝ)-1)
def weight (S U : Finset ℕ) := ∏ p ∈ U, factor S p
def G (S : Finset ℕ) (z : ℕ) := ∑ U ∈ supports z, weight S U

theorem factor_pos (h : 2 ∉ S) {p : ℕ} (hp : Nat.Prime p) : 0 < factor S p := by
  unfold factor
  split
  next he =>
    have hgt : (2:ℝ) < p := by
      have := hp.two_le
      exact_mod_cast (show 2 < p from lt_of_le_of_ne this (fun e => h (e.symm ▸ he)))
    exact div_pos (by norm_num) (by linarith)
  next =>
    have := prime_one hp
    exact div_pos (by norm_num) (by linarith)

theorem weight_bound (h : Primes U) (h2 : 2 ∉ S) :
    ∑ Q ∈ (U ∩ S).powerset, D U * D Q / (base U:ℝ) ≤ weight S U := by
  have hsum : (∑ Q ∈ (U ∩ S).powerset, D Q) = ∏ p ∈ U,
        (if p ∈ S then 1+(p:ℝ)/(p-1:ℝ) else 1) := by
    rw [← Finset.prod_filter,show U.filter (· ∈ S) = U ∩ S by ext; simp,Finset.prod_one_add]
    rfl
  rw [← sum_div,← mul_sum,hsum,weight,D,base,Nat.cast_prod,← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  have hn (p : ℕ) (hp : p ∈ U) : 0 < (p:ℝ)-1 := sub_pos.mpr (prime_one (h p hp))
  apply prod_le_prod
  · intro p hp
    have := hn p hp
    split <;> positivity
  · intro p hp
    have hlo := prime_one (h p hp)
    have hpos : (0:ℝ) < p := by linarith
    have h1 := hn p hp
    unfold factor
    split
    next hs =>
      have hn' : p ≠ 2 := fun he => h2 (he ▸ hs)
      have hg : (2:ℝ) < p := by
        have := (h p hp).two_le
        exact_mod_cast (show 2 < p by omega)
      have h3 : 0 < (p:ℝ)-2 := by linarith
      field_simp
      nlinarith
    · field_simp
      exact le_rfl

theorem W_le_G (h2 : 2 ∉ S) (z : ℕ) : W S z (log z) ≤ G S z := by
  apply le_trans (W_pairs S z)
  rw [G,← sum_fiberwise_of_maps_to (g:=radPair) (pair_support S z)]
  apply sum_le_sum
  intro U hU
  have h := (support_iff.mp hU).1
  rw [← sum_fiberwise_of_maps_to (g:=fun a : Pair => a.1.primeFactors) (pair_subsupport S U z)]
  apply le_trans _ (weight_bound h h2)
  apply sum_le_sum
  intro Q hQ
  exact group_bound h ((mem_powerset.mp hQ).trans inter_subset_left) S z

theorem G_lower (hs : S ⊆ Nat.primesLE N) (h2 : 2 ∉ S) (hz : z ≤ N) (hN : 0 < N) :
    (log z)^2 * D S ≤ 4 * (log N + 5) * G S z := by
  have hp := all_prime N
  have hD := D_pos (hp.sub hs)
  have hD' := D_pos hp
  have h0 := W_all_lower hz
  have h1 := W_ratio (N:=z) hp hs le_rfl
  have hw := W_le_G h2 z
  have h' := (mul_le_mul_of_nonneg_right h0 hD.le).trans (h1.trans
    (mul_le_mul_of_nonneg_right hw hD'.le))
  have hg : 0 ≤ G S z := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) h') hD'
  linarith only [h',mul_le_mul_of_nonneg_left (product_all hN) hg]

end Sun303516.Analytic

end
end

-- SunProof.LocalSieve
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate

variable {A S : Finset ℕ} {p n : ℕ}

def unitsPrime (p : ℕ) := (range p).erase 0

theorem frac_mod (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/p = (↑(n%p):ℝ)/p + (↑(n/p):ℝ) := by
  have hh : (n:ℝ) = ↑(n%p) + p * (↑(n/p):ℝ) := by exact_mod_cast (Nat.mod_add_div n p).symm
  have hp' : 0 < (p:ℝ) := by positivity
  field_simp
  linarith

theorem phase_frac_ne (hp : 0 < p) (h : ¬ p ∣ n) : phase ((n:ℝ)/p) ≠ 1 := by
  rw [frac_mod n p hp,phase_period,ne_eq,phase_one_iff]
  have hm : 0 < n%p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  have hp' : 0 < (p:ℝ) := by positivity
  rintro ⟨u,he⟩
  have he1 : (0:ℝ) < u := by rw [← he]; positivity
  have he2 : (u:ℝ) < 1 := by
    rw [← he,div_lt_one hp']; exact_mod_cast Nat.mod_lt n hp
  have : (0:ℤ) < u := by exact_mod_cast he1
  have : u < (1:ℤ) := by exact_mod_cast he2
  omega

theorem frac_zero (hp : 0 < p) (h : ¬ p ∣ n) :
    ∑ b ∈ range p, phase ((n:ℝ)*b/p) = 0 := by
  have hp' : 0 < (p:ℝ) := by positivity
  have he (b : ℕ) : phase ((n:ℝ)*b/p) = phase ((n:ℝ)/p)^b := by
    rw [← phase_nat]; congr 1; ring
  simp_rw [he]
  rw [geom_sum_eq (phase_frac_ne hp h),← phase_nat, mul_div_cancel₀ _ hp'.ne',
    phase_natCast,sub_self,zero_div]

theorem F_avoid (t : ℝ) (hp : 0 < p) (r : ℕ)
    (ha : ∀ n ∈ A, r ≤ n ∧ ¬ p ∣ n-r) :
    ∑ b ∈ range p, F A (t+(b:ℝ)/p) * conj (phase ((r:ℝ)*b/p)) = 0 := by
  simp only [F,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hne,hnd⟩ := ha n hn
  have he (b : ℕ) :
      phase (t+(b:ℝ)/p)^n * conj (phase ((r:ℝ)*b/p)) =
      phase t ^n * phase ((↑(n-r):ℝ)*b/p) := by
    rw [← phase_nat,← phase_sub,← phase_nat,← phase_add,Nat.cast_sub hne]
    congr 1
    ring
  simp_rw [he]
  rw [← mul_sum,frac_zero hp hnd,mul_zero]

theorem F_avoid_zero (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, ¬ p ∣ n) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p)) = - F A t := by
  have he := F_avoid (A:=A) t hp 0 (fun n hn => ⟨Nat.zero_le _,by simpa using ha n hn⟩)
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_zero,zero_mul,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem F_avoid_one (t : ℝ) (hp : 0 < p) (ha : ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    (∑ b ∈ unitsPrime p, F A (t+(b:ℝ)/p) * conj (phase ((b:ℝ)/p))) = - F A t := by
  have he := F_avoid t hp 1 ha
  rw [← sum_erase_add _ _ (mem_range.mpr hp)] at he
  simp only [Nat.cast_one,one_mul,Nat.cast_zero,zero_div,phase_zero,map_one,mul_one,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

theorem mass (hp : Nat.Prime p) :
    (∑ b ∈ unitsPrime p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*((p:ℝ)-2) := by
  have he := frac_zero hp.pos (show ¬ p ∣ 1 from hp.not_dvd_one)
  simp only [Nat.cast_one,one_mul] at he
  have hre := congrArg Complex.re he
  rw [Complex.re_sum,Complex.zero_re] at hre
  have ha (b : ℕ) : ‖1+conj (phase ((b:ℝ)/p))‖^2 = 2+2*(phase ((b:ℝ)/p)).re := by
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,
      Complex.normSq_eq_norm_sq,Complex.norm_conj,norm_phase,one_mul]
    simp only [starRingEnd_apply,star_star]
    ring
  have hb : (∑ b ∈ range p, ‖1+conj (phase ((b:ℝ)/p))‖^2) = 2*(p:ℝ) := by
    simp_rw [ha]
    rw [sum_add_distrib,← mul_sum,hre,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [← sum_erase_add _ _ (mem_range.mpr hp.pos),ha] at hb
  simp only [Nat.cast_zero,zero_div,phase_zero,Complex.one_re] at hb
  unfold unitsPrime
  linarith

theorem local_sieve (t : ℝ) (hp : Nat.Prime p) (h2 : 2 ∉ S)
    (ha : ∀ n ∈ A, ¬ p ∣ n)
    (hb : p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1) :
    factor S p * ‖F A t‖^2 ≤ ∑ b ∈ unitsPrime p, ‖F A (t+(b:ℝ)/p)‖^2 := by
  have hz := F_avoid_zero t hp.pos ha
  rw [factor]
  split_ifs with hs
  · have hp2 : (2:ℝ) < p := by
      exact_mod_cast (lt_of_le_of_ne hp.two_le (by rintro rfl; contradiction))
    have h := complex_cauchy (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
      (fun b => 1+conj (phase ((b:ℝ)/p)))
    simp only [mass hp,mul_add,mul_one,sum_add_distrib,hz,F_avoid_one t hp.pos (hb hs)] at h
    rw [← neg_add,← two_mul,norm_neg,norm_mul,Complex.norm_ofNat] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    linarith
  · have h := complex_card (unitsPrime p) (fun b => F A (t+(b:ℝ)/p))
    rw [hz,norm_neg,unitsPrime,card_erase_of_mem (mem_range.mpr hp.pos),card_range,
      Nat.cast_sub hp.one_le,Nat.cast_one] at h
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (sub_pos.mpr (prime_one hp)),mul_comm]
    exact h

end Sun303516.Analytic
end
end

-- SunProof.GlobalSieve
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {A S U : Finset ℕ} {p d z a b : ℕ}

def reduced (d : ℕ) := (range d).filter (fun a => a.Coprime d)

theorem reduced_iff : a ∈ reduced d ↔ a < d ∧ a.Coprime d := by
  simp [reduced]

theorem reduced_one : reduced 1 = {0} := by
  ext a
  simp [reduced_iff]

def liftFrac (p d : ℕ) (u : ℕ × ℕ) := (u.1*p + u.2*d)%(p*d)

theorem units_iff : b ∈ unitsPrime p ↔ b ≠ 0 ∧ b < p := by
  simp [unitsPrime]

theorem liftFrac_mem (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    {u : ℕ × ℕ} (hu : u ∈ reduced d ×ˢ unitsPrime p) :
    liftFrac p d u ∈ reduced (p*d) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ha,hca⟩ := reduced_iff.mp ha
  obtain ⟨hb0,hb⟩ := units_iff.mp hb
  have hcb : u.2.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb)).symm
  have h : (u.1*p+u.2*d).Coprime (p*d) := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [add_comm,Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hcb,hpd.symm⟩
    · rw [Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hca,hpd⟩
  rw [← Nat.mod_add_div (u.1*p+u.2*d) (p*d),Nat.coprime_add_mul_left_left] at h
  exact reduced_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos hp.pos hd),h⟩

theorem liftFrac_inj (hpd : p.Coprime d) :
    Set.InjOn (liftFrac p d) ↑(reduced d ×ˢ unitsPrime p) := by
  intro u hu v hv he
  have heq : u.1*p + u.2*d ≡ v.1*p + v.2*d [MOD p*d] := he
  have hd := heq.of_dvd (dvd_mul_left d p)
  have hp := heq.of_dvd (dvd_mul_right p d)
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hd
  rw [add_comm (u.1*p),add_comm (v.1*p)] at hp
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hp
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hc,hf⟩ := mem_product.mp hv
  exact Prod.ext
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.1) (b:=v.1) hpd.symm hd).eq_of_lt_of_lt
      (reduced_iff.mp ha).1 (reduced_iff.mp hc).1)
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.2) (b:=v.2) hpd hp).eq_of_lt_of_lt
      (units_iff.mp hb).2 (units_iff.mp hf).2)

theorem liftFrac_F (hp : 0 < p) (hd : 0 < d) (A : Finset ℕ) (u : ℕ × ℕ) :
    F A ((u.1:ℝ)/d+(u.2:ℝ)/p) = F A ((↑(liftFrac p d u):ℝ)/(↑(p*d):ℝ)) := by
  have he : (u.1:ℝ)/d+(u.2:ℝ)/p = (↑(u.1*p+u.2*d):ℝ)/(↑(p*d):ℝ) := by
    push_cast; field_simp
  rw [he,frac_mod _ _ (Nat.mul_pos hp hd),phase_period_F]
  rfl

def misses (A S : Finset ℕ) (p : ℕ) :=
  (∀ n ∈ A, ¬ p ∣ n) ∧ (p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1)

theorem local_step (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    (h2 : 2 ∉ S) (h : misses A S p) :
    factor S p * (∑ a ∈ reduced d, ‖F A ((a:ℝ)/d)‖^2) ≤
    ∑ a ∈ reduced (p*d), ‖F A ((a:ℝ)/(↑(p*d):ℝ))‖^2 := by
  have hsub : ((reduced d ×ˢ unitsPrime p).image (liftFrac p d)) ⊆ reduced (p*d) :=
    image_subset_iff.mpr fun _ hu => liftFrac_mem hp hd hpd hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  rw [sum_image (liftFrac_inj hpd),mul_sum,sum_product]
  refine sum_le_sum fun a ha => ?_
  exact (local_sieve ((a:ℝ)/d) hp h2 h.1 h.2).trans (sum_le_sum fun b hb => by
    rw [← liftFrac_F hp.pos hd])

theorem many_steps (h : Primes U) (h2 : 2 ∉ S) (hm : ∀ p ∈ U, misses A S p) :
    weight S U * (A.card:ℝ)^2 ≤ ∑ a ∈ reduced (base U), ‖F A ((a:ℝ)/(base U:ℝ))‖^2 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [weight,base,reduced_one,F,phase_zero]
  | @insert p U he ih =>
    have hp := h p (mem_insert_self p U)
    have hu : Primes U := h.sub (subset_insert _ _)
    have hpd : p.Coprime (base U) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (hu q hq)).mpr (by rintro rfl; contradiction))
    have hs := ih hu (fun q hq => hm q (mem_insert_of_mem hq))
    rw [show weight S (insert p U) = factor S p * weight S U by rw [weight,prod_insert he,weight],
        show base (insert p U) = p * base U by rw [base,prod_insert he,base],mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (factor_pos h2 hp).le).trans
      (local_step hp hu.base_pos hpd h2 (hm p (mem_insert_self p U)))

abbrev Index := (_ : Finset ℕ) × ℕ
def indices (z : ℕ) : Finset Index := (supports z).sigma fun U => reduced (base U)
def freq (i : Index) : ℝ := (i.2:ℝ) / (base i.1:ℝ)

theorem index_iff {i : Index} :
    i ∈ indices z ↔ (Primes i.1 ∧ base i.1 ≤ z) ∧ i.2 < base i.1 ∧ i.2.Coprime (base i.1) := by
  rw [indices,mem_sigma,support_iff,reduced_iff]

theorem sieve_lower (h2 : 2 ∉ S) (hm : ∀ p ∈ Nat.primesLE z, misses A S p) :
    G S z * (A.card:ℝ)^2 ≤ ∑ i ∈ indices z, ‖F A (freq i)‖^2 := by
  rw [G,sum_mul,indices,sum_sigma]
  refine sum_le_sum fun U hu => many_steps (support_iff.mp hu).1 h2 ?_
  exact fun p hp => hm p (mem_powerset.mp (mem_filter.mp hu).1 hp)

end Sun303516.Analytic
end
end

-- SunProof.Spacing
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

theorem recip_sq_sum (N : ℕ) :
    (∑ i ∈ Icc 1 N, 1/(i:ℝ)^2) ≤ 2-2/((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    have h := Nat.cast_nonneg (α:=ℝ) n
    have hl : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1) - 2/(n+1+1:ℝ) := by
      field_simp
      nlinarith
    linarith

variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {L : ℕ}

theorem spacing_sum (hL : 0 < L) (y : ι → ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * y i)
    (hi : ∀ i ∈ I, y i ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |y i - y j|) :
    (∑ i ∈ I, 1 / (y i)^2) ≤ 2*(L:ℝ)^2 := by
  let f (i : ι) := ⌊(L:ℝ)*y i⌋₊
  have hpos : (0:ℝ) < L := by positivity
  have yl (i : ι) (h : i ∈ I) : 0 ≤ (L:ℝ)*y i := le_trans zero_le_one (lo i h)
  have hinj : Set.InjOn f I := by
    intro i hi j hj heq
    by_contra hne
    have hge := dist i hi j hj hne
    rw [← abs_of_pos hpos,← abs_mul,mul_sub] at hge
    have ha : (f i:ℝ) ≤ (L:ℝ) * y i := Nat.floor_le (yl i hi)
    have hb : (L:ℝ) * y i < (f i:ℝ) + 1 := Nat.lt_floor_add_one _
    have hc : (f j:ℝ) ≤ (L:ℝ) * y j := Nat.floor_le (yl j hj)
    have hd : (L:ℝ) * y j < (f j:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [heq] at ha hb
    exact (not_lt_of_ge hge) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsub : I.image f ⊆ Icc 1 L := by
    intro a ha
    obtain ⟨i,h,rfl⟩ := mem_image.mp ha
    have hlo : (1:ℝ) ≤ (L:ℝ)*y i := lo i h
    have hu : (f i:ℝ) ≤ (L:ℝ) := (Nat.floor_le (yl i h)).trans
      (by simpa using mul_le_mul_of_nonneg_left (hi i h) hpos.le)
    exact mem_Icc.mpr ⟨(Nat.le_floor_iff (yl i h)).mpr (by simpa using hlo),by exact_mod_cast hu⟩
  calc
    _ ≤ (L:ℝ)^2 * ∑ i ∈ I, 1/(f i:ℝ)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro i h
      have hlo := (mem_Icc.mp (hsub (mem_image_of_mem f h))).1
      have hfi : 0 < (f i:ℝ) := by positivity
      have ht : (f i:ℝ) ≤ L*y i := Nat.floor_le (yl i h)
      have hy : 0 < y i := pos_of_mul_pos_right (hfi.trans_le ht) hpos.le
      have hh := pow_le_pow_left₀ hfi.le ht 2
      rw [mul_pow] at hh
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact hh
    _ = (L:ℝ)^2 * ∑ n ∈ I.image f, 1/(n:ℝ)^2 := by rw [sum_image hinj]
    _ ≤ (L:ℝ)^2 * 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      exact (recip_sq_sum L).trans (sub_le_self _ (by positivity))
    _ = _ := mul_comm _ _

theorem spacing_both (hL : 0 < L) (x : ι → ℝ) (c : ℝ)
    (lo : ∀ i ∈ I, 1 ≤ (L:ℝ) * |x i-c|)
    (hi : ∀ i ∈ I, |x i-c| ≤ 1)
    (dist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ (L:ℝ) * |x i-x j|) :
    (∑ i ∈ I, 1/|x i-c|^2) ≤ 4*(L:ℝ)^2 := by
  rw [← sum_filter_add_sum_filter_not _ (fun i => c ≤ x i)]
  rw [show 4*(L:ℝ)^2 = 2*(L:ℝ)^2 + 2*(L:ℝ)^2 by ring]
  refine add_le_add (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
    (spacing_sum hL (fun i => |x i-c|) (fun i h => lo i (mem_filter.mp h).1)
      (fun i h => hi i (mem_filter.mp h).1) ?_)
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h2),sub_sub_sub_cancel_right]
    exact dist i hi j hj hne
  · intro i hi j hj hne
    obtain ⟨hi,h1⟩ := mem_filter.mp hi
    obtain ⟨hj,h2⟩ := mem_filter.mp hj
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h1)),abs_of_neg (sub_neg.mpr (lt_of_not_ge h2)),
      neg_sub_neg,sub_sub_sub_cancel_right]
    exact dist j hj i hi hne.symm

end Sun303516.Analytic
end
end

-- SunProof.SieveRow
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {z : ℕ} {x : ι → ℝ}

structure Spaced (I : Finset ι) (x : ι → ℝ) (z : ℕ) : Prop where
  zpos : 0 < z
  card_le : I.card ≤ z^2
  lo : ∀ i ∈ I, 0 ≤ x i
  hi : ∀ i ∈ I, x i ≤ 1 - 1/(z:ℝ)
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 1 ≤ ((z^2:ℕ):ℝ) * |x i - x j|

def kernelAbs (M H : ℕ) (s t : ℝ) :=
  ‖geom M (phase (s-t))‖ * ‖geom H (phase (t-s))‖

theorem kernelAbs_symm (M H : ℕ) (s t : ℝ) : kernelAbs M H s t = kernelAbs M H t s := by
  rw [kernelAbs,kernelAbs,norm_geom_neg M s t,norm_geom_neg H t s]

theorem kernelAbs_diag (M H : ℕ) (s : ℝ) :
    kernelAbs M H s s = (M:ℝ)*H := by simp [kernelAbs, phase_zero,norm_geom_one]

theorem kernelAbs_off (M H : ℕ) (s t : ℝ) (hz : 0 < z)
    (he : 0 < |s-t|) (hb : |s-t| ≤ 1 - 1/(z:ℝ)) :
    kernelAbs M H s t ≤ (1/|s-t|^2 + (z:ℝ)^2)/4 := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
  have hp : 0 < 1/(z:ℝ) := by positivity
  let d := min |s-t| (1-|s-t|)
  have hd : 0 < d := lt_min he (by linarith)
  have hl : 4*d ≤ ‖phase (s-t)-1‖ := chord_abs _ (by linarith)
  have hn : phase (s-t) ≠ 1 := by
    intro hh
    rw [hh,sub_self,norm_zero] at hl
    linarith
  have hrec : 1/d^2 ≤ 1/|s-t|^2 + (z:ℝ)^2 := by
    rcases le_total |s-t| (1-|s-t|) with h|h
    · rw [show d = |s-t| from min_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · have hv : 1/(z:ℝ) ≤ d := by rw [show d = 1-|s-t| from min_eq_right h]; linarith
      apply le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hv 2))
      rw [one_div, ← inv_pow, one_div, inv_inv]
      exact le_add_of_nonneg_left (by positivity)
  rw [kernelAbs,norm_geom_neg H t s]
  have hn' (J : ℕ) : ‖geom J (phase (s-t))‖ ≤ 2 / (4*d) :=
    (norm_geom_le J _ hn).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hl)
  calc
    _ ≤ 2/(4*d)*(2/(4*d)) := mul_le_mul (hn' M) (hn' H) (norm_nonneg _) (by positivity)
    _ = (1/d^2)/4 := by field_simp; ring
    _ ≤ _ := by gcongr

omit [DecidableEq ι] in
theorem Spaced.diff (h : Spaced I x z) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    |x i-x j| ≤ 1 - 1/(z:ℝ) := by
  rw [abs_le]
  constructor <;> linarith [h.lo i hi,h.lo j hj,h.hi i hi,h.hi j hj]

theorem Spaced.row (h : Spaced I x z) (N : ℕ) {i : ι} (hi : i ∈ I) :
    (∑ j ∈ I, kernelAbs (N+z^2) (z^2) (x i) (x j)) ≤
    ((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ)) := by
  have hz := h.zpos
  have hv (j) (hj : j ∈ I.erase i) : 1 ≤ ((z^2:ℕ):ℝ) * |x j - x i| :=
    h.sep j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1
  have hu (j) (hj : j ∈ I.erase i) := h.diff (mem_erase.mp hj).2 hi
  have hw (j) (hj : j ∈ I.erase i) : 0 < |x j - x i| := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro he
    have hv' := hv j hj
    rw [← he,mul_zero] at hv'
    norm_num at hv'
  have ha := spacing_both (I:=I.erase i) (L:=z^2) (by positivity) x (x i) hv
      (fun j hj => (hu j hj).trans (sub_le_self _ (by positivity)))
      (fun j hj k hk => h.sep j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
  have hc : ((I.erase i).card:ℝ) ≤ (z:ℝ)^2 := by
    exact_mod_cast (card_le_card (erase_subset i I)).trans h.card_le
  rw [← sum_erase_add _ _ hi,kernelAbs_diag]
  refine le_trans (add_le_add_left (sum_le_sum (s:=I.erase i)
    (fun j hj => (kernelAbs_symm _ _ _ _).le.trans
      (kernelAbs_off _ _ _ _ hz (hw j hj) (hu j hj)))) _) ?_
  rw [← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  push_cast at ha ⊢
  nlinarith only [ha,mul_le_mul_of_nonneg_right hc (sq_nonneg (z:ℝ)),sq_nonneg ((z:ℝ)^2)]

end Sun303516.Analytic
end
end

-- SunProof.LargeSieve
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
open scoped ComplexConjugate
variable {ι : Type*} {I : Finset ι} {z N : ℕ} {x : ι → ℝ}

def wave (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :=
  ∑ i ∈ I, w i * (phase (x i))^k * conj (phase (x i))^r

theorem wave_expand (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (k r : ℕ) :
    (↑(‖wave I x w k r‖^2) : ℂ) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * phase (x i-x j)^k * phase (x j-x i)^r := by
  rw [cast_sq,wave,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,starRingEnd_apply,star_star,phase_sub,mul_pow]
  ring

theorem wave_sum (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (↑(∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) : ℂ) =
    ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
      geom M (phase (x i-x j)) * geom H (phase (x j-x i)) := by
  simp only [Complex.ofReal_sum,wave_expand]
  have ht (r : ℕ) :
      (∑ k ∈ range M, ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) *
        phase (x i-x j)^k * phase (x j-x i)^r) =
      ∑ i ∈ I, ∑ j ∈ I, w i * conj (w j) * geom M (phase (x i-x j)) *
        phase (x j-x i)^r := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [geom,mul_sum,sum_mul]
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  rfl

theorem wave_bound (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2) ≤
    ∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j) := by
  rw [← abs_of_nonneg (show 0 ≤ ∑ r ∈ range H, ∑ k ∈ range M, ‖wave I x w k r‖^2 by positivity),
    ← Real.norm_eq_abs,← Complex.norm_real,wave_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
    (sum_le_sum fun j hj => ?_))
  simp only [norm_mul,Complex.norm_conj,kernelAbs,mul_assoc,le_refl]

theorem wave_diag (I : Finset ι) (x : ι → ℝ) (w : ι → ℂ) (M H : ℕ) :
    (∑ i ∈ I, ∑ j ∈ I, ‖w i‖ * ‖w j‖ * kernelAbs M H (x i) (x j)) ≤
    ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
  have hswap : (∑ i ∈ I, ∑ j ∈ I, ‖w j‖^2 * kernelAbs M H (x i) (x j)) =
      ∑ i ∈ I, ‖w i‖^2 * (∑ j ∈ I, kernelAbs M H (x i) (x j)) := by
    rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [kernelAbs_symm]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, (‖w i‖^2 * kernelAbs M H (x i) (x j) +
          ‖w j‖^2 * kernelAbs M H (x i) (x j))/2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hk : 0 ≤ kernelAbs M H (x i) (x j) := by unfold kernelAbs; positivity
      nlinarith only [mul_nonneg (sq_nonneg (‖w i‖-‖w j‖)) hk]
    _ = _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [hswap]
      simp only [mul_sum]
      ring

theorem Spaced.wave_upper [DecidableEq ι] (h : Spaced I x z) (w : ι → ℂ) (N : ℕ) :
    (∑ r ∈ range (z^2), ∑ k ∈ range (N+z^2), ‖wave I x w k r‖^2) ≤
    (∑ i ∈ I, ‖w i‖^2) * (((z^2:ℕ):ℝ) * (N+3*((z^2:ℕ):ℝ))) := by
  apply (wave_bound ..).trans
  apply (wave_diag ..).trans
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h.row N hi) (sq_nonneg _)

def wt (A : Finset ℕ) (x : ι → ℝ) (i : ι) := conj (F A (x i))

theorem wave_total (I : Finset ι) (x : ι → ℝ) (A : Finset ℕ) (r : ℕ) :
    (∑ n ∈ A, wave I x (wt A x) (n+r) r) =
    (↑(∑ i ∈ I, ‖F A (x i)‖^2) : ℂ) := by
  simp only [wave,wt,Complex.ofReal_sum,cast_sq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv => rhs; lhs; unfold F
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [pow_add,mul_assoc, mul_assoc,← mul_pow,phase_conj,one_pow,mul_one,mul_comm]

theorem wave_lower (I : Finset ι) (x : ι → ℝ) {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {H r : ℕ} (hr : r ∈ range H) :
    (∑ i ∈ I, ‖F A (x i)‖^2)^2 ≤
    (A.card:ℝ) * ∑ k ∈ range (N+H), ‖wave I x (wt A x) k r‖^2 := by
  have hs := complex_card A (fun n => wave I x (wt A x) (n+r) r)
  rw [wave_total,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : A.image (fun n => n+r) ⊆ range (N+H) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (mem_Icc.mp (hA hm)).2 (mem_range.mp hr))
  have hq := sum_le_sum_of_subset_of_nonneg (f:=fun k => ‖wave I x (wt A x) k r‖^2)
    hsub (fun k _ _ => sq_nonneg _)
  rw [sum_image (fun n hn m hm he => Nat.add_right_cancel he)] at hq
  exact hq

theorem Spaced.large_sieve [DecidableEq ι] (h : Spaced I x z) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (∑ i ∈ I, ‖F A (x i)‖^2) ≤ (A.card:ℝ) * ((N:ℝ)+3*(z:ℝ)^2) := by
  let T := ∑ i ∈ I, ‖F A (x i)‖^2
  rcases le_or_gt T 0 with hzero|hp
  · exact hzero.trans (by positivity)
  have hz := h.zpos
  have h1 := sum_le_sum (s:=range (z^2)) fun r hr => wave_lower I x hA hr
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (h.wave_upper (wt A x) N) (by positivity))
  simp only [wt,Complex.norm_conj,Nat.cast_pow] at h2
  apply le_of_mul_le_mul_left _ (show 0 < (z:ℝ)^2 * T by positivity)
  change (z:ℝ)^2 * T * T ≤ _
  calc
    _ = (z:ℝ)^2 * T^2 := by ring
    _ ≤ (A.card:ℝ) * (T * ((z:ℝ)^2 * (N+3*(z:ℝ)^2))) := h2
    _ = _ := by ring

end Sun303516.Analytic
end
end

-- SunProof.Count
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {z N : ℕ} {A S : Finset ℕ} {i j : Index}

theorem same_base (hi : i ∈ indices z) (hj : j ∈ indices z)
    (hd : base i.1 = base j.1) (he : i.2 = j.2) : i = j := by
  have hh : i.1 = j.1 := by
    rw [← Nat.primeFactors_prod (index_iff.mp hi).1.1,
        ← Nat.primeFactors_prod (index_iff.mp hj).1.1]
    exact congrArg Nat.primeFactors hd
  exact Sigma.ext hh (heq_of_eq he)

theorem cross_ne (hi : i ∈ indices z) (hj : j ∈ indices z) (h : i ≠ j) :
    i.2*base j.1 ≠ j.2*base i.1 := by
  intro he
  have hd1 : base i.1 ∣ base j.1 := (index_iff.mp hi).2.2.symm.dvd_of_dvd_mul_left
    (he.symm ▸ dvd_mul_left _ j.2 : base i.1 ∣ i.2*base j.1)
  have hd2 : base j.1 ∣ base i.1 := (index_iff.mp hj).2.2.symm.dvd_of_dvd_mul_left
    (he ▸ dvd_mul_left _ i.2 : base j.1 ∣ j.2*base i.1)
  have hd := Nat.dvd_antisymm hd1 hd2
  rw [hd] at he
  exact h (same_base hi hj hd (Nat.eq_of_mul_eq_mul_right (index_iff.mp hj).1.1.base_pos he))

theorem sep_lt (hi : i ∈ indices z) (hj : j ∈ indices z)
    (h : i.2*base j.1 < j.2*base i.1) :
    1 ≤ ((z^2:ℕ):ℝ) * |freq i-freq j| := by
  obtain ⟨⟨hpi,hdi⟩,_⟩ := index_iff.mp hi
  obtain ⟨⟨hpj,hdj⟩,_⟩ := index_iff.mp hj
  have hi' := hpi.base_pos
  have hj' := hpj.base_pos
  have h' : (i.2:ℝ)*base j.1 + 1 ≤ (j.2:ℝ)*base i.1 := by
    exact_mod_cast Nat.succ_le_of_lt h
  have hd : (base i.1:ℝ)*base j.1 ≤ ((z^2:ℕ):ℝ) := by
    exact_mod_cast (show base i.1*base j.1 ≤ z^2 by rw [sq]; exact Nat.mul_le_mul hdi hdj)
  calc
    _ ≤ (base i.1:ℝ)*base j.1 * (freq j-freq i) := by
      unfold freq
      field_simp
      linarith
    _ ≤ _ := mul_le_mul hd (by rw [abs_sub_comm]; exact le_abs_self _)
      (by unfold freq; rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
      (by positivity)

theorem frac_spacing (hz : 0 < z) : Spaced (indices z) freq z := by
  constructor
  · exact hz
  · have hc : (indices z).card ≤ (Icc 1 z ×ˢ range z).card := by
      apply card_le_card_of_injOn (fun i => (base i.1,i.2))
      · intro i hi
        obtain ⟨⟨hp,hd⟩,ha,_⟩ := index_iff.mp hi
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.base_pos,hd⟩,mem_range.mpr (ha.trans_le hd)⟩
      · intro i hi j hj he
        exact same_base hi hj (Prod.mk.inj he).1 (Prod.mk.inj he).2
    simpa [card_product,Nat.card_Icc,sq] using hc
  · intro i hi
    unfold freq
    positivity
  · intro i hi
    obtain ⟨⟨hp,hd⟩,ha,_⟩ := index_iff.mp hi
    have hd' : (0:ℝ) < base i.1 := by exact_mod_cast hp.base_pos
    have h : 1/(z:ℝ) ≤ 1/(base i.1:ℝ) :=
      one_div_le_one_div_of_le hd' (by exact_mod_cast hd)
    have ha' : (i.2:ℝ)+1 ≤ base i.1 := by exact_mod_cast ha
    rw [freq]
    apply le_trans _ (sub_le_sub_left h 1)
    field_simp
    linarith
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne (cross_ne hi hj hne) with h|h
    · exact sep_lt hi hj h
    · rw [abs_sub_comm]
      exact sep_lt hj hi h

theorem sifted (hz : 0 < z) (hA : A ⊆ Icc 1 N) (h2 : 2 ∉ S)
    (hm : ∀ p ∈ Nat.primesLE z, misses A S p) :
    (A.card:ℝ) * G S z ≤ (N:ℝ)+3*(z:ℝ)^2 := by
  have h := (sieve_lower h2 hm).trans ((frac_spacing hz).large_sieve hA)
  by_cases h0 : A.card = 0
  · rw [h0,Nat.cast_zero,zero_mul]; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast Nat.pos_of_ne_zero h0)
  convert h using 1
  ring

structure CyclicSet (S : Finset ℕ) : Prop where
  primes : Primes S
  odd : 2 ∉ S
  avoids : ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1

theorem CyclicSet.sub (h : CyclicSet S) (ha : A ⊆ S) : CyclicSet A :=
  ⟨h.primes.sub ha,fun e => h.odd (ha e),fun p hp q hq => h.avoids p (ha hp) q (ha hq)⟩

theorem CyclicSet.sift (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N) (hz : 0 < z) :
    ((S.filter (fun n => z < n)).card:ℝ) * G S z ≤ (N:ℝ)+3*(z:ℝ)^2 := by
  apply sifted hz _ h.odd
  · intro p hp
    obtain ⟨hple,hpr⟩ := Nat.mem_primesLE.mp hp
    constructor
    · intro n hn
      obtain ⟨hn,hle⟩ := mem_filter.mp hn
      intro hd
      have he : p = n := ((h.primes n hn).eq_one_or_self_of_dvd _ hd).resolve_left hpr.ne_one
      omega
    · intro hps n hn
      have hn' := (mem_filter.mp hn).1
      exact ⟨(h.primes n hn').one_le,h.avoids p hps n hn'⟩
  · intro n hn
    have he := Nat.mem_primesLE.mp (hs (mem_filter.mp hn).1)
    exact mem_Icc.mpr ⟨he.2.one_le,he.1⟩

end Sun303516.Analytic
end
end

-- SunProof.ExpCount
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S : Finset ℕ} {N z : ℕ} {t : ℝ}

theorem exp_nat_lower (n : ℕ) : (27/10:ℝ)^n ≤ exp n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

theorem exp_nat_upper (n : ℕ) : exp n ≤ (11/4:ℝ)^n := by
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _

theorem CyclicSet.D_le (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N) (hN : 0 < N) :
    D S ≤ log N + 5 := by
  by_cases he : N < 2
  · have he' : S = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact (not_le.mpr he) ((h.primes p hp).two_le.trans (Nat.mem_primesLE.mp (hs hp)).1)
    rw [he',show N = 1 by omega]
    norm_num [D]
  have hsub : insert 2 S ⊆ Nat.primesLE N :=
    insert_subset (Nat.mem_primesLE.mpr ⟨le_of_not_gt he,Nat.prime_two⟩) hs
  have hd := (D_mono (all_prime N) hsub).trans (product_all hN)
  rw [show D (insert 2 S) = 2*D S by rw [D,prod_insert h.odd,D]; norm_num] at hd
  linarith

theorem CyclicSet.core_count (h : CyclicSet S) (hs : S ⊆ Nat.primesLE N)
    (hz : 0 < z) (hzN : z ≤ N) :
    ((S.filter (fun n => z < n)).card:ℝ) * D S * (log z)^2 ≤
    4 * (log N + 5) * ((N:ℝ)+3*(z:ℝ)^2) := by
  have hN := hz.trans_le hzN
  have hl : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  calc
    _ = ((S.filter (fun n => z < n)).card:ℝ) * ((log z)^2 * D S) := by ring
    _ ≤ ((S.filter (fun n => z < n)).card:ℝ) * (4*(log N + 5)*G S z) := by
      exact mul_le_mul_of_nonneg_left (G_lower hs h.odd hzN hN) (by positivity)
    _ = 4*(log N+5)*(((S.filter (fun n => z < n)).card:ℝ)*G S z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.sift hs hz) (by positivity)

def cutoff (t : ℝ) := ⌊exp t⌋₊

theorem cutoff_pos (ht : 0 ≤ t) : 0 < cutoff t :=
  (Nat.le_floor_iff (exp_pos t).le).mpr (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr ht)

theorem bounded_iff (h : Primes S) : S ⊆ Nat.primesLE (cutoff t) ↔ ∀ p ∈ S, log p ≤ t := by
  constructor
  · intro hs p hp
    exact (Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mpr
      ((Nat.le_floor_iff (exp_pos t).le).mp (Nat.mem_primesLE.mp (hs hp)).1)
  · intro hs p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (exp_pos t).le).mpr
      ((Real.log_le_iff_le_exp (by exact_mod_cast (h p hp).pos : (0:ℝ) < p)).mp (hs p hp)),h p hp⟩

theorem log_cutoff (ht : 0 ≤ t) : log (cutoff t) ≤ t := by
  have hn := cutoff_pos ht
  exact (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < cutoff t)).mpr (Nat.floor_le (exp_pos t).le)

theorem half_lb (ht : 20 ≤ t) : 10000 ≤ exp (t/2) := by
  apply le_trans _ (exp_le_exp.mpr (show (↑(10:ℕ):ℝ) ≤ t/2 by norm_num; linarith))
  exact le_trans (by norm_num) (exp_nat_lower 10)

theorem half_bound (ht : 20 ≤ t) : (t-5)^2 ≤ exp (t/2) := by
  have hh : (10000:ℝ) ≤ exp 10 := by
    convert half_lb (t:=20) (by norm_num) using 2; norm_num
  have hh' : (100:ℝ) ≤ exp 5 := by
    have he : exp 10 = exp 5 * exp 5 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos 5]
  have hq := mul_le_mul hh' (Real.add_one_le_exp (t/4-5)) (by linarith) (exp_pos 5).le
  rw [← exp_add,show 5 + (t/4-5) = t/4 by ring] at hq
  have hq' : t-5 ≤ exp (t/4) := by linarith
  apply (pow_le_pow_left₀ (by linarith) hq' 2).trans
  rw [sq,← exp_add,show t/4+t/4=t/2 by ring]

theorem choose_z (ht : 20 ≤ t) : ∃ z : ℕ, 0 < z ∧ z ≤ cutoff t ∧
    (t-5)/2 ≤ log z ∧ (z:ℝ) ≤ exp (t/2)/10 := by
  let z := cutoff ((t-5)/2) + 1
  have hl : exp ((t-5)/2) ≤ (z:ℝ) := by
    unfold z cutoff
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hh : 11 ≤ exp (5/2) := by
    have h5 : (121:ℝ) ≤ exp (↑(5:ℕ)) := (by norm_num : (121:ℝ) ≤ (27/10:ℝ)^5).trans (exp_nat_lower 5)
    have he : exp (↑(5:ℕ)) = exp (5/2) * exp (5/2) := by rw [← exp_add]; norm_num
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [he] at h5
    rw [sq (exp _)]
    norm_num; exact h5
  have hu : (z:ℝ) ≤ exp (t/2)/10 := by
    have he : exp ((t-5)/2)*11 ≤ exp (t/2) := by
      refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
      rw [← exp_add, show (t-5)/2+5/2=t/2 by ring]
    have hc : (z:ℝ) ≤ exp ((t-5)/2)+1 := by
      unfold z cutoff
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (exp_pos _).le) _
    linarith [half_lb ht]
  have hpos : 0 < z := Nat.succ_pos _
  refine ⟨z,hpos,(Nat.le_floor_iff (exp_pos t).le).mpr ?_,?_,hu⟩
  · linarith [exp_le_exp.mpr (show t/2 ≤ t by linarith),exp_pos t]
  · rw [← exp_le_exp,exp_log (by positivity)]; exact hl

theorem CyclicSet.count_bound (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ)*D S*(t-5)^2 ≤ 17*(t+5)*exp t := by
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨z,hz,hzN,hz1,hz2⟩ := choose_z ht
  have hn := cutoff_pos ht0
  have he : (cutoff t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hE : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hl := log_cutoff ht0
  have hd := D_pos h.primes
  have hs' := (bounded_iff h.primes).mpr hs
  have hD := (h.D_le hs' hn).trans (add_le_add_left hl 5)
  let B := S.filter fun n => z < n
  let C := S.filter fun n => ¬ z < n
  have hb : ((B.card:ℝ)*D S*((t-5)/2)^2) ≤ 4*(t+5)*(103/100*exp t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hz1 2)
      (by positivity)) ?_
    have hc := h.core_count hs' hz hzN
    refine hc.trans (mul_le_mul (by linarith) ?_ (by positivity) (by positivity))
    nlinarith only [he, hE, pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) hz2 2]
  have hC : C.card ≤ z := by
    have hsub : C ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(h.primes p hp).one_le,le_of_not_gt hq⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hc : (C.card:ℝ)*D S*(t-5)^2 ≤ (t+5)*exp t/10 := by
    have hc' : (C.card:ℝ) ≤ exp (t/2)/10 :=
      le_trans (by exact_mod_cast hC : (C.card:ℝ) ≤ z) hz2
    calc
      _ ≤ (exp (t/2)/10)*(t+5)*exp (t/2) :=
        mul_le_mul (mul_le_mul hc' hD hd.le (by positivity)) (half_bound ht)
          (sq_nonneg _) (by positivity)
      _ = (t+5)*(exp (t/2)*exp (t/2))/10 := by ring
      _ = _ := by rw [hE]
  have hsplit : S.card = B.card + C.card := (card_filter_add_card_filter_not (fun n => z < n)).symm
  rw [hsplit,Nat.cast_add]
  linarith only [hb,hc,show 0 ≤ (t+5)*exp t by positivity]

theorem CyclicSet.count_neg_exp (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    (S.card:ℝ) * D S * exp (-t) ≤ 17*(t+5)/(t-5)^2 := by
  have h5 : 0 < t-5 := by linarith
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by positivity)]
  exact h.count_bound ht hs

end Sun303516.Analytic
end
end

-- SunProof.Abel
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {S : Finset ℕ} {L T t : ℝ}

def budget (t : ℝ) := 25 + 17 * (log (t-5) - log 15 + 10/15 - 10/(t-5))

def damped (S : Finset ℕ) (t : ℝ) := D S - (S.card:ℝ) * D S * exp (-t)

theorem budget_deriv (ht : 20 ≤ t) : HasDerivAt budget (17*(t+5)/(t-5)^2) t := by
  have ht5 : t-5 ≠ 0 := by linarith
  have hh : HasDerivAt (fun u : ℝ => u-5) 1 t := (hasDerivAt_id' _).sub_const _
  have h1 := (hh.log ht5).sub_const (log 15)
  have h2 := (hasDerivAt_const t (10:ℝ)).div hh ht5
  convert (((h1.add_const (10/15)).sub h2).const_mul (17:ℝ)).const_add (25:ℝ) using 1
  all_goals first | rfl | (field_simp; ring)

theorem damped_deriv (S : Finset ℕ) (t : ℝ) :
    HasDerivAt (damped S) ((S.card:ℝ)*D S*exp (-t)) t := by
  have hh : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' _).neg
  convert ((hh.exp.const_mul ((S.card:ℝ)*D S)).const_sub (D S)) using 1
  all_goals first | rfl | simp

theorem CyclicSet.interpolate (h : CyclicSet S) (hL : 20 ≤ L) (hT : L ≤ T)
    (hs : ∀ p ∈ S, log p ≤ L) (hb : damped S L ≤ budget L) :
    damped S T ≤ budget T := by
  let f := fun u => budget u - damped S u
  let g := fun u => 17*(u+5)/(u-5)^2 - (S.card:ℝ)*D S*exp (-u)
  have hd (u : ℝ) (hu : u ∈ Set.Ici L) : HasDerivAt f (g u) u :=
    (budget_deriv (hL.trans hu)).sub (damped_deriv S u)
  have hm : MonotoneOn f (Set.Ici L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici L)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hlu : L ≤ u := interior_subset hu
      exact sub_nonneg.mpr (h.count_neg_exp (hL.trans hlu) (fun p hp => (hs p hp).trans hlu))
  have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  exact sub_nonneg.mp ((sub_nonneg.mpr hb).trans ht)

theorem no_up_jump (h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    damped (insert p S) (log p) ≤ damped S (log p) := by
  have he : D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S := by rw [D,prod_insert hn,D]
  have hpp := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hd := D_pos h
  rw [damped,damped,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,exp_neg,exp_log hp0]
  field_simp
  nlinarith only [show 0 ≤ (S.card:ℝ)*D S by positivity]

theorem CyclicSet.at_twenty (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 20) :
    damped S 20 ≤ budget 20 := by
  have hn : 0 ≤ (20:ℝ) := by norm_num
  have h1 := h.D_le ((bounded_iff h.primes).mpr hs) (cutoff_pos hn)
  have h2 := log_cutoff hn
  have h3 : budget 20 = 25 := by norm_num [budget]
  rw [h3,damped]
  have hd := D_pos h.primes
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem CyclicSet.damped_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : damped S t ≤ budget t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    have hu : ∀ p ∈ (∅:Finset ℕ), log p ≤ 20 := by simp
    exact h.interpolate le_rfl ht hu (h.at_twenty hu)
  | insert p S hm ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hm p he)
    have h0 := h.primes p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hb : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1.primes q hq).pos) (by exact_mod_cast (hm q hq).le)
    have hmax : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hb q he
    rcases le_total (log p) 20 with hp|hp
    · have hv := fun q hq => (hmax q hq).trans hp
      exact h.interpolate le_rfl ht hv (h.at_twenty hv)
    · exact h.interpolate hp (hs p (mem_insert_self ..)) hmax
        ((no_up_jump h1.primes h0 hn).trans (ih h1 hp hb))

theorem CyclicSet.product_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : D S ≤ 37 + 17 * log (t/15) := by
  have hn : 0 < t-5 := by linarith
  have hd := h.damped_le ht hs
  have hc := h.count_neg_exp ht hs
  have hlog : log (t-5) ≤ log t := log_le_log hn (by linarith)
  have hr : 17*(t+5)/(t-5)^2 ≤ 17*(10/(t-5)) := by
    field_simp
    linarith
  rw [log_div (by linarith : t ≠ 0) (by norm_num)]
  unfold damped budget at hd
  linarith

end Sun303516.Analytic

end
end

-- SunProof.Tail
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {P S : Finset ℕ} {T : ℝ}

theorem D_step (_h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    D (insert p S) - D S = D (insert p S) / p := by
  have hp' := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < p-1 := by linarith
  rw [show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D]]
  field_simp
  ring

theorem D_tail (h : Primes S) (hs : P ⊆ S) :
    D S - D P ≤ D S * ∑ p ∈ S \ P, 1/(p:ℝ) := by
  induction S using Finset.induction_on generalizing P with
  | empty =>
    have : P = ∅ := subset_empty.mp hs
    simp [this]
  | @insert p S hn ih =>
    have hp := h p (mem_insert_self ..)
    have ho := h.sub (subset_insert p S)
    have hd := D_mono h (subset_insert p S)
    by_cases he : p ∈ P
    · let Q := P.erase p
      have hq : Q ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs (mem_erase.mp hh).2)).resolve_left (mem_erase.mp hh).1
      have hx : P = insert p Q := (insert_erase he).symm
      have heq : insert p S \ P = S \ Q := by
        ext a
        by_cases ha : a = p
        · simp [ha,hn,he]
        · simp [ha,Q]
      have hf := mul_le_mul_of_nonneg_left (ih ho hq)
        (by have := prime_one hp; have : 0 < (p:ℝ)-1 := by linarith
            positivity : 0 ≤ (p:ℝ)/(p-1:ℝ))
      rw [heq,hx,show D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S by rw [D,prod_insert hn,D],
        show D (insert p Q) = (p:ℝ)/(p-1:ℝ)*D Q by rw [D,prod_insert (notMem_erase _ _),D]]
      linarith only [hf]
    · have hq : P ⊆ S := by
        intro q hh
        exact (mem_insert.mp (hs hh)).resolve_left fun eq => he (eq ▸ hh)
      have heq : insert p S \ P = insert p (S \ P) := by
        ext a
        by_cases ha : a = p <;> simp [ha,he]
      have hf := (ih ho hq).trans (mul_le_mul_of_nonneg_right hd (by positivity))
      rw [heq,sum_insert (by simp [hn]),mul_add,mul_one_div]
      linarith only [hf,D_step ho hp hn]

theorem D_filter (h : Primes S) (f : ℕ → Prop) [DecidablePred f] (hT : 0 ≤ T)
    (hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ T) :
    D S * (1 - (S.card:ℝ)*T) ≤ D (S.filter f) := by
  have ha : S \ S.filter f ⊆ S := sdiff_subset
  have hh : (∑ p ∈ S \ S.filter f, 1/(p:ℝ)) ≤ (S.card:ℝ)*T := by
    refine (sum_le_sum (fun p hp => hf p (ha hp) (by
      intro he; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨ha hp,he⟩)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card ha) hT
  have hd := (D_tail h (filter_subset f S)).trans (mul_le_mul_of_nonneg_left hh (D_pos h).le)
  linarith

theorem CyclicSet.with_tail (h : CyclicSet S) (ht : 20 ≤ T)
    (hk : (S.card:ℝ) ≤ exp (T-10)) : 999/1000 * D S ≤ 37+17*log (T/15) := by
  let f := fun p : ℕ => log p ≤ T
  have hb := (h.sub (filter_subset f S)).product_le ht (fun p hp => (mem_filter.mp hp).2)
  have hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ exp (-T) := by
    intro p hp hh
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le hp0).mp (le_of_not_ge hh))
  have hd := (D_filter h.primes f (exp_pos (-T)).le hf).trans hb
  have hh : (S.card:ℝ) * exp (-T) ≤ 1/1000 := by
    apply le_trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    rw [← exp_add,show T-10 + -T = -10 by ring,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hx := exp_nat_lower 10
    norm_num at hx
    linarith
  rw [mul_comm (999/1000:ℝ)]
  exact (mul_le_mul_of_nonneg_left (show (999:ℝ)/1000 ≤ 1 - S.card * exp (-T) by linarith) (D_pos h.primes).le).trans hd

theorem CyclicSet.large_tail (h : CyclicSet S) (hu : 140 ≤ D S) :
    exp (3*(D S)^2/10-10) < (S.card:ℝ) := by
  let t := 3*(D S)^2/10
  have ht : 20 ≤ t := by unfold t; nlinarith
  by_contra! hs
  have hh := h.with_tail ht hs
  have hp := D_pos h.primes
  have hq : log (t/15) = log 392 + 2*log (D S/140) := by
    rw [show t/15 = 392 * (D S/140)^2 by unfold t; ring,
      log_mul (by norm_num) (by positivity),log_pow]
    norm_num
  have hlog : log 392 ≤ 6 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have hx := Real.exp_one_gt_d9
    have he : (271/100:ℝ)^6 ≤ exp (↑(6:ℕ)) := by
      rw [← mul_one (↑(6:ℕ):ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    norm_num at he
    linarith
  rw [hq] at hh
  linarith [log_le_sub_one_of_pos (by positivity : 0 < D S/140)]

end Sun303516.Analytic
end
end

-- SunProof.Wheel
section

noncomputable section
namespace Sun303516.Height
open Finset Real Analytic

theorem wheel_test : ∀ a b : Fin 30,
    a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val % 5 ≠ 0 →
    b.val % 2 ≠ 0 → b.val % 3 ≠ 0 → b.val % 5 ≠ 0 →
    4*a.val/15 = 4*b.val/15 → a = b := by decide +kernel

theorem residues {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    (p%30)%2 ≠ 0 ∧ (p%30)%3 ≠ 0 ∧ (p%30)%5 ≠ 0 := by
  have hnd (d : ℕ) (hd : 1 < d) (he : d ≤ 5) (hd' : d ∣ 30) : (p%30)%d ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ hd']
    intro hh
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hh)
    omega
  exact ⟨hnd 2 (by decide) (by decide) (by decide),
    hnd 3 (by decide) (by decide) (by decide),hnd 5 (by decide) (by decide) (by decide)⟩

def code (p : ℕ) := if p ≤ 5 then p else 6+4*p/15

theorem code_formula (p : ℕ) : 4*p/15 = 4*(p%30)/15 + 8*(p/30) := by
  have he : 4*p = 4*(p%30) + 15*(8*(p/30)) := by omega
  rw [he,Nat.add_mul_div_left _ _ (by decide : 0 < 15)]

theorem code_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : code p = code q) : p = q := by
  unfold code at he
  split_ifs at he with h k k <;> try omega
  obtain ⟨hp2,hp3,hp5⟩ := residues hp (by omega)
  obtain ⟨hq2,hq3,hq5⟩ := residues hq (by omega)
  have hr : 4*(p%30)/15 = 4*(q%30)/15 := by
    have hm := congrArg (fun n : ℕ => n%8) (Nat.add_left_cancel he)
    rw [code_formula p,code_formula q,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 4*(p%30)/15 < 8),Nat.mod_eq_of_lt (by omega : 4*(q%30)/15 < 8)] at hm
    exact hm
  have hq' := wheel_test ⟨p%30,by omega⟩ ⟨q%30,by omega⟩ hp2 hp3 hp5 hq2 hq3 hq5 hr
  have hr' : p%30 = q%30 := congrArg Fin.val hq'
  omega

theorem primes_bound (N : ℕ) :
    ((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)/15+7 := by
  have h : (Nat.primesLE N).card ≤ (range (7+4*N/15)).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro p hp
      have := (Nat.mem_primesLE.mp hp).1
      apply mem_range.mpr
      unfold code
      split_ifs <;> omega
    · intro p hp q hq he
      exact code_inj (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2 he
  rw [card_range] at h
  have he : 15*(Nat.primesLE N).card ≤ 4*N+105 := by omega
  have hr : 15*((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)+105 := by exact_mod_cast he
  linarith

end Sun303516.Height
end
end

-- SunProof.Quarter
section

noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {S U : Finset ℕ} {t u T L : ℝ}

theorem CyclicSet.translate (h : CyclicSet S) (hL : 20 ≤ L) (hT : L ≤ T)
    (hs : ∀ p ∈ S, log p ≤ L) {A : ℝ} (hb : damped S L ≤ A) :
    damped S T ≤ A + (budget T - budget L) := by
  let f := fun u => budget u - damped S u
  let g := fun u => 17*(u+5)/(u-5)^2 - (S.card:ℝ)*D S*exp (-u)
  have hd (u : ℝ) (hu : u ∈ Set.Ici L) : HasDerivAt f (g u) u :=
    (budget_deriv (hL.trans hu)).sub (damped_deriv S u)
  have hm : MonotoneOn f (Set.Ici L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici L)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hlu : L ≤ u := interior_subset hu
      exact sub_nonneg.mpr (h.count_neg_exp (hL.trans hlu) (fun p hp => (hs p hp).trans hlu))
  have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  unfold f at ht
  linarith only [ht,hb]

theorem CyclicSet.delta (h : CyclicSet S) (hu : 20 ≤ u) (ht : u ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    damped S t ≤ D (S.filter fun p => log p ≤ u) + (budget t - budget u) := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    rw [filter_empty]
    exact h.translate hu ht (by simp) (by simp [damped])
  | insert p S hm ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hm p he)
    have h0 := h.primes p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hb : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1.primes q hq).pos) (by exact_mod_cast (hm q hq).le)
    have hmax : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hb q he
    by_cases hp : log p ≤ u
    · have hv := fun q hq => (hmax q hq).trans hp
      rw [filter_true_of_mem hv]
      apply h.translate hu ht hv
      unfold damped
      exact sub_le_self _ (by have := D_pos h.primes; positivity)
    · rw [filter_insert,if_neg hp]
      have hlt := le_of_not_ge hp
      have he := (no_up_jump h1.primes h0 hn).trans (ih h1 hlt hb)
      have hz := h.translate (hu.trans hlt) (hs p (mem_insert_self ..)) hmax he
      linarith only [hz]

theorem margin (ht : 160 ≤ t) : budget t - budget (t/4) ≤ 59/2 := by
  have ht1 : 0 < t-5 := by linarith
  have ht2 : 0 < t/4-5 := by linarith
  have hlog : log (t-5) - log (t/4-5) ≤ 3/2 := by
    rw [← log_div ht1.ne' ht2.ne']
    have he : 31/7 ≤ exp (3/2) := by
      apply le_of_sq_le_sq _ (exp_pos _).le
      rw [sq (exp _),← exp_add,show (3:ℝ)/2+3/2=(↑(3:ℕ):ℝ) by norm_num]
      exact le_trans (by norm_num) (exp_nat_lower 3)
    apply (Real.log_le_iff_le_exp (div_pos ht1 ht2)).mpr
    exact le_trans ((div_le_iff₀ ht2).mpr (by linarith)) he
  have hr : 10/(t/4-5) - 10/(t-5) ≤ 9/40 := by
    rw [sub_le_iff_le_add,div_le_iff₀ ht2]
    field_simp
    nlinarith [sq_nonneg (t-160)]
  unfold budget
  linarith only [hr,hlog]

theorem quarter_error (ht : 160 ≤ t) : 17*(t+5)/(t-5)^2 ≤ 1/4 := by
  have hn : 0 < t-5 := by linarith
  field_simp
  nlinarith [sq_nonneg (t-160)]

theorem CyclicSet.quarter (h : CyclicSet S) (ht : 160 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) (hd : 57 ≤ D S) :
    27 * D S ≤ 57 * D (S.filter fun p => log p ≤ t/4) := by
  have hx := h.delta (show 20 ≤ t/4 by linarith) (by linarith) hs
  have hc := (h.count_neg_exp (by linarith) hs).trans (quarter_error ht)
  unfold damped at hx
  linarith only [hx,hc,hd,margin ht]

theorem moment_small (h : Primes U) (hu : 0 ≤ u)
    (hs : ∀ p ∈ U, log p ≤ u) : moment U ≤ u+4 := by
  have hi := (bounded_iff h).mpr hs
  refine le_trans ?_ ((moment_all (cutoff_pos hu)).trans (add_le_add_left (log_cutoff hu) 4))
  unfold moment
  apply sum_le_sum_of_subset_of_nonneg hi
  intro p hp _
  have hp1 := prime_one (Nat.mem_primesLE.mp hp).2
  exact div_nonneg (log_nonneg hp1.le) (by linarith)

theorem W_sub (hs : U ⊆ S) (z : ℕ) : W U z (log z) ≤ W S z (log z) := by
  have sub : smooth U z ⊆ smooth S z := by
    intro a ha
    obtain ⟨h1,h2,h3⟩ := mem_smooth.mp ha
    exact mem_smooth.mpr ⟨h1,h2,h3.trans hs⟩
  unfold W
  apply sum_le_sum_of_subset_of_nonneg sub
  intro a ha _
  obtain ⟨h1,h2,_⟩ := mem_smooth.mp ha
  exact div_nonneg (sub_nonneg.mpr (log_le_log (by exact_mod_cast (show 0 < a by omega) : (0:ℝ) < a)
    (by exact_mod_cast h2))) (by positivity)

theorem CyclicSet.sieve_quarter (h : CyclicSet S) (ht : 160 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) (hd : 57 ≤ D S)
    {z : ℕ} (hz : 0 < z) (hz1 : (t-5)/2 ≤ log z) :
    D S * ((t-30)/4) ≤ (57/27)*G S z := by
  let U := S.filter fun p : ℕ => log p ≤ t/4
  have hu : U ⊆ S := filter_subset ..
  have hU := h.primes.sub hu
  have h1 : D S ≤ 57/27*D U := by
    unfold U; linarith only [h.quarter ht hs hd]
  have h2 : (t-30)/4 ≤ log z - moment U := by
    have hm := moment_small hU (show 0 ≤ t/4 by linarith) (fun p hp => (mem_filter.mp hp).2)
    linarith
  have h3 := W_lower hU (show log z ≤ log ((z:ℝ)+1) from
    log_le_log (by positivity) (by linarith))
  have h4 := (h3.trans (W_sub hu z)).trans (W_le_G h.odd z)
  calc
    _ ≤ (57/27 * D U) * (log z - moment U) :=
      mul_le_mul h1 h2 (by linarith) (by have := D_pos hU; positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (by norm_num)

theorem CyclicSet.count_sharp (h : CyclicSet S) (ht : 160 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) (hd : 57 ≤ D S) :
    (S.card:ℝ)*D S*exp (-t) ≤ 9/(t-30) := by
  have ht0 : 0 ≤ t := by linarith
  have ht' : 20 ≤ t := by linarith
  obtain ⟨z,hz,hzN,hz1,hz2⟩ := choose_z ht'
  have hn := cutoff_pos ht0
  have he : (cutoff t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hE : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hl := log_cutoff ht0
  have hpos := D_pos h.primes
  have hs' := (bounded_iff h.primes).mpr hs
  have hD := (h.D_le hs' hn).trans (add_le_add_left hl 5)
  let B := S.filter fun n => z < n
  let C := S.filter fun n => ¬ z < n
  have hb : (B.card:ℝ)*D S*(t-30) ≤ 89/10*exp t := by
    have hc : (B.card:ℝ)*G S z ≤ 103/100*exp t := by
      refine (h.sift hs' hz).trans ?_
      nlinarith only [he, hE, pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) hz2 2]
    have hx := mul_le_mul_of_nonneg_left (h.sieve_quarter ht hs hd hz hz1)
      (Nat.cast_nonneg (α:=ℝ) B.card)
    linarith only [hx,hc,exp_pos t]
  have hC : C.card ≤ z := by
    have hsub : C ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(h.primes p hp).one_le,le_of_not_gt hq⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hc : (C.card:ℝ)*D S*(t-30) ≤ exp t/10 := by
    have hc' : (C.card:ℝ) ≤ exp (t/2)/10 :=
      le_trans (by exact_mod_cast hC : (C.card:ℝ) ≤ z) hz2
    have hq : D S*(t-30) ≤ exp (t/2) := by
      apply le_trans _ (half_bound ht')
      nlinarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ t-30 by linarith),ht]
    rw [mul_assoc]
    refine (mul_le_mul hc' hq (by exact mul_nonneg hpos.le (by linarith))
      (by positivity)).trans ?_
    linarith only [hE]
  have hsplit : S.card = B.card + C.card := (card_filter_add_card_filter_not (fun n => z < n)).symm
  rw [hsplit,Nat.cast_add,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by linarith)]
  linarith only [hb,hc]

theorem CyclicSet.by_exclusion (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 40)
    (hp : Primes U) (hu : ∀ q ∈ U, q ≤ 100) (hd : ∀ q ∈ U, q ∉ S)
    (hlo : 10/3 ≤ D U) : D S ≤ 27 := by
  have he : (100:ℝ) ≤ exp 40 := by
    refine le_trans ?_ (exp_le_exp.mpr (by norm_num : (↑(5:ℕ):ℝ) ≤ 40))
    exact le_trans (by norm_num) (exp_nat_lower 5)
  have hu' : U ⊆ Nat.primesLE (cutoff 40) := by
    apply (bounded_iff hp).mpr
    intro q hq
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (hp q hq).pos : (0:ℝ) < q)).mpr
    exact le_trans (by exact_mod_cast (hu q hq) : (q:ℝ) ≤ 100) he
  have hsub := union_subset hu' ((bounded_iff h.primes).mpr hs)
  have hprod := (D_mono (all_prime _) hsub).trans
    (product_all (cutoff_pos (by norm_num : (0:ℝ) ≤ 40)))
  have hdis : Disjoint U S := disjoint_left.mpr hd
  rw [show D (U ∪ S) = D U * D S by rw [D,prod_union hdis,D,D]] at hprod
  linarith only [hprod,log_cutoff (by norm_num : (0:ℝ) ≤ 40),
    mul_le_mul_of_nonneg_right hlo (D_pos h.primes).le]

theorem reject_divisor (h : CyclicSet S) {p q : ℕ} (hp : p ∈ S) (he : p ∣ q-1) : q ∉ S :=
  fun hq => h.avoids p hp q hq he

set_option maxHeartbeats 1600000 in
theorem CyclicSet.small_start (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 40) :
    D S ≤ 27 := by
  by_cases h3 : 3 ∈ S <;> by_cases h5 : 5 ∈ S
  · apply h.by_exclusion (U:={2,7,11,13,19,31,37,41,43,61,67}) hs
    · unfold Primes; decide +kernel
    · decide +kernel
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h.odd
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h5 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h5 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
    · norm_num [D,prod_insert]
  · apply h.by_exclusion (U:={2,5,7,13,19}) hs
    · unfold Primes; decide +kernel
    · decide +kernel
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · exact h.odd
      · exact h5
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
      · exact reject_divisor h h3 (by decide)
    · norm_num [D,prod_insert]
  · apply h.by_exclusion (U:={2,3,11,31}) hs
    · unfold Primes; decide +kernel
    · decide +kernel
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl
      · exact h.odd
      · exact h3
      · exact reject_divisor h h5 (by decide)
      · exact reject_divisor h h5 (by decide)
    · norm_num [D,prod_insert]
  · apply h.by_exclusion (U:={2,3,5}) hs
    · unfold Primes; decide +kernel
    · decide +kernel
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact h.odd
      · exact h3
      · exact h5
    · norm_num [D,prod_insert]

def upperBudget (t : ℝ) := 57 + 9 * (log (t-30) - log 130)

theorem upper_deriv (ht : 160 ≤ t) : HasDerivAt upperBudget (9/(t-30)) t := by
  have ht5 : t-30 ≠ 0 := by linarith
  have hh : HasDerivAt (fun u : ℝ => u-30) 1 t := (hasDerivAt_id' _).sub_const _
  have h1 := (hh.log ht5).sub_const (log 130)
  convert ((h1.const_mul (9:ℝ)).const_add (57:ℝ)) using 1
  all_goals first | rfl | ring

theorem CyclicSet.advance (h : CyclicSet S) (hL : 160 ≤ L) (hT : L ≤ T)
    (hs : ∀ p ∈ S, log p ≤ L) (hb : damped S L ≤ upperBudget L) :
    damped S T ≤ upperBudget T := by
  by_cases hhigh : 57 ≤ D S
  · let f := fun u => upperBudget u - damped S u
    let g := fun u => 9/(u-30) - (S.card:ℝ)*D S*exp (-u)
    have hd (u : ℝ) (hu : u ∈ Set.Ici L) : HasDerivAt f (g u) u :=
      (upper_deriv (hL.trans hu)).sub (damped_deriv S u)
    have hm : MonotoneOn f (Set.Ici L) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici L)
      · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt
      · intro u hu
        have hlu : L ≤ u := interior_subset hu
        exact sub_nonneg.mpr (h.count_sharp (hL.trans hlu) (fun p hp => (hs p hp).trans hlu) hhigh)
    have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
    exact sub_nonneg.mp ((sub_nonneg.mpr hb).trans ht)
  · have hl : log 130 ≤ log (T-30) := log_le_log (by norm_num) (by linarith)
    unfold damped upperBudget
    have hpos := D_pos h.primes
    linarith only [hhigh,hl,show 0 ≤ (S.card:ℝ)*D S*exp (-T) by positivity]

theorem CyclicSet.at_start (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 160) :
    damped S 160 ≤ upperBudget 160 := by
  let U := S.filter fun p : ℕ => log p ≤ 40
  have hd : D U ≤ 27 :=
    (h.sub (filter_subset _ _)).small_start fun p hp => (mem_filter.mp hp).2
  have hx : damped S 160 ≤ D U + (budget 160 - budget 40) :=
    h.delta (by norm_num : (20:ℝ) ≤ 40) (by norm_num) hs
  have hm := margin (t:=160) le_rfl
  rw [show (160:ℝ)/4=40 by norm_num] at hm
  rw [show upperBudget 160 = 57 by norm_num [upperBudget]]
  linarith only [hm,hx,hd]

theorem CyclicSet.bound_damped (h : CyclicSet S) (ht : 160 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : damped S t ≤ upperBudget t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    have hu : ∀ p ∈ (∅:Finset ℕ), log p ≤ 160 := by simp
    exact h.advance le_rfl ht hu (h.at_start hu)
  | insert p S hm ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hm p he)
    have h0 := h.primes p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hb : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1.primes q hq).pos) (by exact_mod_cast (hm q hq).le)
    have hmax : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hb q he
    rcases le_total (log p) 160 with hp|hp
    · have hv := fun q hq => (hmax q hq).trans hp
      exact h.advance le_rfl ht hv (h.at_start hv)
    · exact h.advance hp (hs p (mem_insert_self ..)) hmax
        ((no_up_jump h1.primes h0 hn).trans (ih h1 hp hb))

theorem CyclicSet.product_sharp (h : CyclicSet S) (ht : 160 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : D S ≤ upperBudget t + 1/4 := by
  have hd := h.bound_damped ht hs
  have hc := (h.count_neg_exp (by linarith) hs).trans (quarter_error ht)
  unfold damped at hd
  linarith only [hd,hc]

theorem CyclicSet.sharp_tail (h : CyclicSet S) (ht : 160 ≤ T)
    (hk : (S.card:ℝ) ≤ exp (T-10)) : 999/1000 * D S ≤ upperBudget T + 1/4 := by
  let f := fun p : ℕ => log p ≤ T
  have hb := (h.sub (filter_subset f S)).product_sharp ht (fun p hp => (mem_filter.mp hp).2)
  have hf : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ exp (-T) := by
    intro p hp hh
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le hp0).mp (le_of_not_ge hh))
  have hd := (D_filter h.primes f (exp_pos (-T)).le hf).trans hb
  have hh : (S.card:ℝ) * exp (-T) ≤ 1/1000 := by
    apply le_trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    rw [← exp_add,show T-10 + -T = -10 by ring,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hx := exp_nat_lower 10
    norm_num at hx
    linarith
  rw [mul_comm (999/1000:ℝ)]
  exact (mul_le_mul_of_nonneg_left (show (999:ℝ)/1000 ≤ 1 - S.card * exp (-T) by linarith) (D_pos h.primes).le).trans hd

theorem CyclicSet.first_descent (h : CyclicSet S) (hk : (S.card:ℝ) ≤ exp (4000-10)) :
    D S < 90 := by
  have ht := h.sharp_tail (by norm_num : (160:ℝ) ≤ 4000) hk
  have hl : log ((4000:ℝ)-30) - log 130 ≤ 7/2 := by
    rw [← log_div (by norm_num) (by norm_num)]
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq (exp _),← exp_add,show (7:ℝ)/2+7/2=(↑(7:ℕ):ℝ) by norm_num]
    exact le_trans (by norm_num) (exp_nat_lower 7)
  unfold upperBudget at ht
  linarith only [ht,hl]

theorem CyclicSet.second_descent (h : CyclicSet S) (hk : (S.card:ℝ) ≤ exp (2500-10)) :
    D S < 85 := by
  have ht := h.sharp_tail (by norm_num : (160:ℝ) ≤ 2500) hk
  have hl : log ((2500:ℝ)-30) - log 130 ≤ (↑(3:ℕ):ℝ) := by
    rw [← log_div (by norm_num) (by norm_num)]
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    exact le_trans (by norm_num) (exp_nat_lower 3)
  norm_num at hl
  unfold upperBudget at ht
  linarith only [ht,hl]

end Sun303516.Analytic
end
end

-- SunProof.HeightFactors
section
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic

def guard (L : ℝ) := 33*L + L^2/50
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

end Sun303516.Height
end
end

-- SunProof.Window
section

namespace Sun303516
open Nat Finset

structure Chain (B w J x y : ℕ) : Prop where
  pos : 0 < y
  odd : Odd x
  cop : x.Coprime y
  high : 2^w ∣ y
  bounds : ∀ i ≤ J, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i

end Sun303516
end

-- SunProof.Triple
section
noncomputable section
namespace Sun303516
open Finset Real Analytic Sun303516.Height

variable {B w J m g x y : ℕ} {L : ℝ}

theorem height_card {C : ℕ} (hc : 0 < C) (hx : 0 < x) (hxy : x+y ≤ 12*C) :
    (x.primeFactors.card:ℝ) ≤ exp (Height.bound C) := by
  have hh : 2^x.primeFactors.card ≤ x := by
    have h1 : (∏ _p ∈ x.primeFactors, 2) ≤ ∏ p ∈ x.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    rw [prod_const] at h1
    exact h1.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))
  have he : (2:ℝ)^x.primeFactors.card ≤ 12*(C:ℝ) := by
    exact_mod_cast (show 2^x.primeFactors.card ≤ 12*C by omega)
  have ht := log_le_log (by positivity) he
  rw [exp_bound hc]
  rw [log_pow] at ht
  have hi : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [ht,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) x.primeFactors.card)]

end Sun303516
end
end

-- SunProof.Box
section

noncomputable section
namespace Sun303516
open Finset Real Analytic Sun303516.Height

def Boxed (P E x : ℕ) : Prop :=
  Odd x ∧ ∀ p ∈ x.primeFactors, p ≤ P ∧ x.factorization p ≤ 2^E

def Separated (P b E : ℕ) : Prop :=
  ∀ x y : ℕ, Boxed P E x → Boxed P E y → x ≡ y [MOD 2^(b+2)] → x = y

variable {B b P E m g x y C : ℕ} {L : ℝ}

theorem shift_box (h : Chain B 12 2 x y)
    (hc : 0 < C) (hd : x+y ≤ 12*C) (he : Height.bound C < Height.guard L)
    (hle : Height.guard L ≤ E*log 2) {i : ℕ} (hi : i ≤ 1) :
    Boxed (2*B) E (x+y/2^i) := by
  have hhi : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ 12)).trans h.high
  have ho : Odd (x+y/2^i) := by
    obtain ⟨a,ha⟩ := hhi
    rw [ha,pow_succ,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    exact h.odd.add_even (even_iff_two_dvd.mpr (dvd_mul_right _ _))
  refine ⟨ho,?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd' := Nat.dvd_of_mem_primeFactors hp
  have hle1 := h.bounds i (by omega) p hp' hd'
  have hl : x+y/2^i ≤ 12*C := by have := Nat.div_le_self y (2^i); omega
  have he' := (exponent_le hp' ho.pos hl)
  rw [← exp_bound hc] at he'
  have he'' := he'.trans (exp_le_exp.mpr (he.le.trans hle))
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)] at he''
  refine ⟨hle1.trans ?_,by exact_mod_cast he''⟩
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi)

end Sun303516
end
end

-- SunProof.High
section

noncomputable section
namespace Sun303516
open Finset Real Analytic Sun303516.Height

variable {m g x y : ℕ} {S : Finset ℕ}

theorem CyclicSmall (h : CyclicSet S) (hk : S.card < 655360+4) :
    D S < 23 := by
  have ht : 0 ≤ (16:ℝ) := by norm_num
  have hsmall : (S.card:ℝ) ≤ 655364 := by exact_mod_cast hk.le
  have he : 8000000 ≤ exp 16 := by
    have hh : (271/100:ℝ)^16 ≤ exp (↑(16:ℕ)) := by
      rw [← mul_one (↑(16:ℕ):ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    norm_num at hh
    linarith
  let f := fun p : ℕ => log p ≤ 16
  have ha : ∀ p ∈ S, ¬ f p → 1/(p:ℝ) ≤ 1/8000000 := by
    intro p hp hq
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
    exact one_div_le_one_div_of_le (by norm_num) (he.trans
      ((le_log_iff_exp_le hp0).mp (le_of_not_ge hq)))
  have hd := D_filter h.primes f (by norm_num : (0:ℝ) ≤ 1/8000000) ha
  have hw := h.sub (filter_subset f S)
  have hs : S.filter f ⊆ Nat.primesLE (cutoff 16) :=
    (bounded_iff hw.primes).mpr fun p hp => (mem_filter.mp hp).2
  have hu := (hw.D_le hs (cutoff_pos ht)).trans (add_le_add_left (log_cutoff ht) 5)
  linarith only [hd,hu,mul_le_mul_of_nonneg_right hsmall (D_pos h.primes).le]

end Sun303516
end
end

noncomputable section
namespace Sun303516.StepAudit
open Finset Real Analytic Sun303516.Height

structure Frame (x y : ℕ) : Prop where
  xo : Odd x
  py : 0 < y
  cyc : CyclicSet x.primeFactors
  twelve : 2^12 ∣ y
  many : 2^x.primeFactors.card ∣ 2*y
  chain : ∀ {B : ℕ}, 2*D x.primeFactors+2 ≤ B → Chain B 12 2 x y
  height : ∀ {B : ℕ} {L : ℝ}, 3 ≤ B → 28 ≤ L → 2*D x.primeFactors+2 ≤ B →
    ((Nat.primesLE (2*B)).card:ℝ) ≤ L → (4:ℝ)*B ≤ 12*L →
      ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧ Height.bound C < Height.guard L

variable {x y w b B E P : ℕ} {L : ℝ}
theorem Frame.high (h : Frame x y) (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) : 2^w ∣ y := by
  rcases hw with hw|hw
  · exact (Nat.pow_dvd_pow 2 hw).trans h.twelve
  · have hd := (Nat.pow_dvd_pow 2 hw).trans h.many
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    exact hd

theorem gap_contra (h : Frame x y) (hs : Separated P b E)
    (hz : Boxed P E (x+y)) (hz' : Boxed P E (x+y/2)) :
    x.primeFactors.card < b+4 := by
  by_contra! hk
  have hd := h.high (w:=b+3) (Or.inr hk)
  have hh := (Nat.pow_dvd_pow 2 (by omega : b+2 ≤ b+3)).trans hd
  have hh' : 2^(b+2) ∣ y/2 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,show b+3=b+2+1 by omega,pow_succ' 2 (b+2),Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have he : x+y ≡ x+y/2 [MOD 2^(b+2)] := Nat.ModEq.add_left x
    ((Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hh').symm)
  have hv := hs _ _ hz hz' he
  have hy := h.py
  omega

theorem Frame.limit (h : Frame x y)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L)
    (he : Height.guard L ≤ E*log 2) (hs : Separated (2*B) b E) :
    x.primeFactors.card < b+4 := by
  obtain ⟨C,hc,hd,hu⟩ := h.height hb hl hB hp hn
  have ch := h.chain hB
  apply gap_contra h hs
  · simpa using shift_box ch hc hd hu he (by decide : 0 ≤ 1)
  · simpa using shift_box ch hc hd hu he (by decide : 1 ≤ 1)

theorem Frame.product_lt (h : Frame x y) :
    D x.primeFactors < 140 := by
  by_contra! hu
  let r := D x.primeFactors
  change 140 ≤ r at hu
  let B := ⌊2*r⌋₊ + 3
  let L := 8*r/7
  have hl : 28 ≤ L := by unfold L; linarith
  have hb : 3 ≤ B := by unfold B; omega
  have hb' : 2*r+2 ≤ (B:ℝ) := by
    unfold B
    push_cast
    linarith [Nat.lt_floor_add_one (2*r)]
  have hbu : (B:ℝ) ≤ 2*r+3 := by
    unfold B
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*r)]
  have hn : 4*(B:ℝ) ≤ 12*L := by unfold L; linarith
  have hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L := by
    apply (primes_bound _).trans
    push_cast
    unfold L
    linarith
  obtain ⟨C,hc,hx,he⟩ := h.height hb hl hb' hp hn
  have hgd : Height.guard L ≤ 3*r^2/10-10 := by
    unfold Height.guard L
    nlinarith
  have hfar : exp (3*r^2/10-10) < (x.primeFactors.card:ℝ) := h.cyc.large_tail hu
  exact (not_le.mpr hfar) ((height_card hc h.xo.pos hx).trans (exp_le_exp.mpr (he.le.trans hgd)))

theorem Frame.at_cutoff (h : Frame x y)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L)
    {T : ℝ} (he : Height.guard L ≤ T-10) :
    (x.primeFactors.card:ℝ) ≤ exp (T-10) := by
  obtain ⟨C,hc,hd,hu⟩ := h.height hb hl hB hp hn
  exact (height_card hc h.xo.pos hd).trans (exp_le_exp.mpr (hu.le.trans he))

theorem Frame.narrow (h : Frame x y) : D x.primeFactors < 85 := by
  have hl := h.product_lt
  have hl' : D x.primeFactors < 90 := by
    have hp : (Nat.primesLE 564).card ≤ 103 := by decide +kernel
    exact h.cyc.first_descent (h.at_cutoff (B:=282) (by decide) (L:=103) (by norm_num)
      (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
      (T:=4000) (by norm_num [Height.guard]))
  have hp : (Nat.primesLE 364).card ≤ 72 := by decide +kernel
  exact h.cyc.second_descent (h.at_cutoff (B:=182) (by decide) (L:=72) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (T:=2500) (by norm_num [Height.guard]))

theorem Frame.wide (h : Frame x y) (hs : Separated 344 278528 3372) :
    x.primeFactors.card < 655360+4 := by
  have hr := h.narrow
  have hp : (Nat.primesLE 344).card ≤ 68 := by decide +kernel
  have hh := h.limit (B:=172) (by decide) (L:=68) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=3372) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs
  exact hh.trans_le (by decide)

theorem Frame.middle (h : Frame x y) (hs : Separated 344 278528 3372)
    (hs' : Separated 96 36864 1365) : x.primeFactors.card < 36864+4 := by
  have hr := CyclicSmall h.cyc (h.wide hs)
  have hp : (Nat.primesLE 96).card ≤ 28 := by decide +kernel
  exact h.limit (B:=48) (by decide) (L:=28) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=1365) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs'


end Sun303516.StepAudit
end


-- SunProof.Lattice
section

open Matrix Finset
open scoped Matrix BigOperators
namespace Sun303516

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def absHom : ℤ →* ℕ where
  toFun := Int.natAbs
  map_one' := rfl
  map_mul' := Int.natAbs_mul

theorem det_bound (A : Matrix ι ι ℤ) (f : ι → ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ f i) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i, f i := by
  rw [Matrix.det_apply']
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ∏ i, f i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
      change absHom (∏ i, A (σ i) i) ≤ _
      rw [map_prod, ← Equiv.prod_comp σ f]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

theorem kernel_det_dvd (A : Matrix ι ι ℤ) (z : ι → ℤ) (j : ι)
    (m : ℕ) (hc : m.Coprime (z j).natAbs)
    (h : ∀ i, (m:ℤ) ∣ (A *ᵥ z) i) : (m:ℤ) ∣ A.det := by
  have hi : (m:ℤ) ∣ (A.adjugate *ᵥ (A *ᵥ z)) j := by
    change (m:ℤ) ∣ ∑ i, A.adjugate j i * (A *ᵥ z) i
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
  have hb := Int.natAbs_dvd_natAbs.mpr hi
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hb
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_right hb

theorem short_kernel_exclusion (B : Matrix ι ι ℤ) (z : ι → ℤ) (j : ι)
    (m L E : ℕ) (hc : m.Coprime (z j).natAbs) (hdet : B.det ≠ 0)
    (hb : ∀ i, (m:ℤ) ∣ (B *ᵥ z) i)
    (hsize : ∀ i k, (B i k).natAbs ≤ L)
    (hbox : (Fintype.card ι).factorial * (E * L^(Fintype.card ι - 1)) < m)
    (v : ι → ℤ) (hv : (m:ℤ) ∣ v ⬝ᵥ z)
    (hsmall : ∀ i, (v i).natAbs ≤ E) : v = 0 := by
  have hzero : Bᵀ.cramer v = 0 := by
    funext i
    rw [Matrix.cramer_transpose_apply, Pi.zero_apply]
    have hrow : ∀ r, (m:ℤ) ∣ ((B.updateRow i v) *ᵥ z) r := by
      intro r
      change (m:ℤ) ∣ (B.updateRow i v) r ⬝ᵥ z
      by_cases hr : r=i
      · subst r
        rw [Matrix.updateRow_self]
        exact hv
      · rw [Matrix.updateRow_ne hr]
        exact hb r
    have hdvd := kernel_det_dvd _ z j m hc hrow
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast]
    let f : ι → ℕ := fun r => if r=i then E else L
    have he : ∀ r k, ((B.updateRow i v) r k).natAbs ≤ f r := by
      intro r k
      by_cases hr : r=i
      · subst r
        rw [Matrix.updateRow_self]
        simpa [f] using hsmall k
      · rw [Matrix.updateRow_ne hr]
        simpa [f,hr] using hsize r k
    have hf : ∏ r, f r = E * L^(Fintype.card ι - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hh : (∏ r ∈ univ.erase i, f r) = ∏ _r ∈ univ.erase i, L := by
        apply Finset.prod_congr rfl
        intro r hr
        simp [f, (Finset.mem_erase.mp hr).1]
      rw [hh, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [f]
    exact lt_of_le_of_lt (det_bound _ f he) (by rw [hf]; exact hbox)
  have hh := Matrix.mulVec_cramer Bᵀ v
  rw [hzero, Matrix.mulVec_zero, Matrix.det_transpose] at hh
  funext i
  have hi := congrFun hh.symm i
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet

end Sun303516

namespace Sun303516
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure LogMap (M m : ℕ) where
  f : ℕ → ℤ
  unit : f 1 ≡ 0 [ZMOD (m:ℤ)]
  mul : ∀ x y, Odd x → Odd y → f (x*y) ≡ f x + f y [ZMOD (m:ℤ)]
  compatible : ∀ x y, Odd x → Odd y → x ≡ y [MOD M] →
    f x ≡ f y [ZMOD (m:ℤ)]

variable {M m : ℕ}

theorem LogMap.powers (L : LogMap M m) (p : ℕ) (hp : Odd p) (a : ℕ) :
    L.f (p^a) ≡ (a:ℤ)*L.f p [ZMOD (m:ℤ)] := by
  induction a with
  | zero => simpa using L.unit
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (L.mul _ _ hp.pow hp).trans (ih.add (Int.ModEq.rfl))

omit [Fintype ι] in
theorem LogMap.products (L : LogMap M m) (p : ι → ℕ) (hp : ∀ i, Odd (p i))
    (a : ι → ℕ) (s : Finset ι) :
    Odd (∏ i ∈ s, p i ^ a i) ∧
    L.f (∏ i ∈ s, p i ^ a i) ≡ ∑ i ∈ s, (a i:ℤ)*L.f (p i) [ZMOD (m:ℤ)] := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact ⟨by simp, L.unit⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ho : Odd (p i ^ a i) := (hp i).pow
    exact ⟨ho.mul ih.1, (L.mul _ _ ho ih.1).trans
      ((L.powers _ (hp i) _).add ih.2)⟩

theorem smooth_separation (L : LogMap M m) (p : ι → ℕ) (hp : ∀ i, Odd (p i))
    (B : Matrix ι ι ℤ) (j : ι) (K E : ℕ)
    (hc : m.Coprime (L.f (p j)).natAbs) (hdet : B.det ≠ 0)
    (hb : ∀ i, (m:ℤ) ∣ (B *ᵥ (L.f ∘ p)) i)
    (hsize : ∀ i k, (B i k).natAbs ≤ K)
    (hbox : (Fintype.card ι).factorial * (E * K^(Fintype.card ι - 1)) < m)
    (a b : ι → ℕ) (ha : ∀ i, a i ≤ E) (hd : ∀ i, b i ≤ E)
    (he : (∏ i, p i ^ a i) ≡ (∏ i, p i ^ b i) [MOD M]) :
    a = b := by
  obtain ⟨hoa, hla⟩ := L.products _ hp a univ
  obtain ⟨hob, hlb⟩ := L.products _ hp b univ
  have hlogs := hlb.symm.trans ((L.compatible _ _ hoa hob he).symm.trans hla)
  let x : ι → ℤ := fun i => (a i:ℤ)
  let y : ι → ℤ := fun i => (b i:ℤ)
  have hv : (m:ℤ) ∣ (x-y) ⬝ᵥ (L.f ∘ p) := by
    rw [sub_dotProduct]
    exact Int.modEq_iff_dvd.mp hlogs
  have hvb : ∀ i, ((x-y) i).natAbs ≤ E := by
    intro i
    change ((a i:ℤ) - (b i:ℤ)).natAbs ≤ E
    have := ha i
    have := hd i
    omega
  have hz := short_kernel_exclusion B (L.f ∘ p) j m K E hc hdet hb hsize
    hbox (x-y) hv hvb
  have heq := sub_eq_zero.mp hz
  funext i
  have hh : (a i:ℤ) = (b i:ℤ) := congrFun heq i
  exact_mod_cast hh

end Sun303516
end

-- SunProof.Dyadic
section

namespace Sun303516.Dyadic
open Finset

def Q : ℕ → ℕ → ℕ
  | 0, u => (u^2-1)/8
  | k+1, u => Q k u + 2^(k+2)*(Q k u)^2

variable {u v m k b : ℕ}

theorem odd_square (h : Odd u) : ∃ a, u^2 = 1+8*a := by
  obtain ⟨t,rfl⟩ := h
  rcases Nat.even_or_odd t with he|ho
  · obtain ⟨s,rfl⟩ := he
    exact ⟨s*(2*s+1),by ring⟩
  · obtain ⟨s,rfl⟩ := ho
    exact ⟨(2*s+1)*(s+1),by ring⟩

theorem Q_spec (k : ℕ) (hu : Odd u) : u^(2^(k+1)) = 1 + 2^(k+3) * Q k u := by
  induction k with
  | zero =>
    obtain ⟨a,ha⟩ := odd_square hu
    change u^2 = 1 + 8*Q 0 u
    rw [Q,ha,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  | succ k ih =>
    rw [pow_succ 2 (k+1),pow_mul,ih,Q,show k+1+3=k+3+1 by omega,
      pow_succ 2 (k+3),pow_succ 2 (k+2)]
    ring

theorem Q_mul (k : ℕ) (hu : Odd u) (hv : Odd v) :
    Q k (u*v) = Q k u + Q k v + 2^(k+3)*Q k u*Q k v := by
  have hh := Q_spec k (hu.mul hv)
  rw [mul_pow,Q_spec k hu,Q_spec k hv] at hh
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(k+3))
  apply Nat.add_left_cancel (n:=1)
  rw [← hh]
  ring

theorem Q_odd (k : ℕ) : Odd (Q k 3) := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rw [Q]
    exact ih.add_even (even_iff_two_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : k+2 ≠ 0)) _))

theorem Q_one (k : ℕ) : Q k 1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Q,ih]

theorem Q_trans (hu : Odd u) (hv : Odd v)
    (hle : u ≤ v) (he : u ≡ v [MOD 4*m]) : Q 0 u ≡ Q 0 v [MOD m] := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he
  have h1 : 1 + 8*Q 0 v = v^2 := (Q_spec 0 hv).symm
  have h2 : 1 + 8*Q 0 u = u^2 := (Q_spec 0 hu).symm
  have hh : Q 0 v = Q 0 u + m*(u*t+2*m*t^2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    apply Nat.add_left_cancel (n:=1)
    rw [h1,ht]
    rw [mul_add 8 (Q 0 u),← add_assoc,h2]
    ring
  rw [hh,Nat.modEq_add_modulus_mul_iff]

theorem Q_compatible (k : ℕ) (hu : Odd u) (hv : Odd v)
    (he : u ≡ v [MOD 4*m]) : Q k u ≡ Q k v [MOD m] := by
  induction k with
  | zero =>
    rcases le_total u v with h|h
    · exact Q_trans hu hv h he
    · exact (Q_trans hv hu h he.symm).symm
  | succ k ih =>
    rw [Q,Q]
    exact ih.add ((ih.pow 2).mul_left _)

theorem Q_add (hk : b ≤ k+3) (hu : Odd u) (hv : Odd v) :
    Q k (u*v) ≡ Q k u + Q k v [MOD 2^b] := by
  rw [Q_mul k hu hv]
  have he : 2^b ∣ 2^(k+3)*Q k u*Q k v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hk) _) _
  exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr he)).trans (by rw [add_zero])

theorem cast_eq {a c : ℕ} (h : a ≡ c [MOD m]) :
    (a:ℤ) ≡ (c:ℤ) [ZMOD (m:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  exact Nat.modEq_iff_dvd.mp h

def logarithm (k b : ℕ) (hk : b ≤ k+3) : LogMap (2^(b+2)) (2^b) where
  f u := ↑(Q k u)
  unit := by rw [Q_one,Int.natCast_zero]
  mul := by
    intro u v hu hv
    rw [← Nat.cast_add]
    exact cast_eq (Q_add hk hu hv)
  compatible := by
    intro u v hu hv he
    rw [pow_add,mul_comm] at he
    exact cast_eq (Q_compatible k hu hv he)

end Sun303516.Dyadic
end

-- SunProof.Binomial
section

namespace Sun303516.Dyadic
open Finset

variable {N J r L T k : ℕ}

theorem sum_modeq {ι : Type*} (s : Finset ι) {m : ℕ} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem neg_factor {x : ℕ} (h : x+T ≡ 0 [MOD N]) (hk : k ≤ N) :
    (N-k)*x ≡ k*T [MOD N] := by
  apply Nat.ModEq.add_left_cancel' (k*x)
  rw [← add_mul,Nat.add_sub_of_le hk,← mul_add]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
    (by simpa using (h.mul_left k).symm)

theorem desc_neg {x : ℕ} (h : x+T ≡ 0 [MOD N]) (hk : k < N) :
    (N-1).descFactorial k * x^k ≡ k.factorial * T^k [MOD N] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.factorial_succ,pow_succ x,pow_succ T,Nat.sub_sub,
      Nat.add_comm 1 k]
    calc
      _ = (N-(k+1))*x*((N-1).descFactorial k * x^k) := by ring
      _ ≡ (k+1)*T*(k.factorial*T^k) [MOD N] :=
        (neg_factor h hk.le).mul (ih (by omega))
      _ = _ := by ring

theorem desc_first (hn : 0 < N) (k : ℕ) :
    N.descFactorial (k+1) = N * (N-1).descFactorial k := by
  cases N with
  | zero => omega
  | succ n => simpa using Nat.succ_descFactorial_succ n k

theorem binom_term (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N])
    (hk : k < J) :
    J.factorial * ((L*r)^(k+1)*N.choose (k+1)) ≡
      L*N * (r * (J.factorial/(k+1) * T^k)) [MOD L*N*N] := by
  let U := J.factorial/(k+1).factorial
  have hu : U*(k+1).factorial = J.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)
  have he : J.factorial/(k+1) = U*k.factorial := by
    rw [← hu,Nat.factorial_succ,mul_left_comm U,Nat.mul_div_cancel_left _ (by omega)]
  have hv : L*N * (r*(U*((N-1).descFactorial k * (L*r)^k))) =
      J.factorial * ((L*r)^(k+1)*N.choose (k+1)) := by
    rw [← hu,pow_succ]
    have hd := desc_first hn k
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
    calc
      _ = U * (N * (N-1).descFactorial k) * ((L*r)^k * (L*r)) := by ring
      _ = _ := by rw [← hd]; ring
  rw [← hv,he]
  have hh := (((desc_neg h (hk.trans_le hj)).mul_left U).mul_left r).mul_left' (L*N)
  simpa only [mul_assoc] using hh

def polynomial (J T : ℕ) := ∑ k ∈ range J, J.factorial/(k+1) * T^k

theorem binom_initial (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N]) :
    (∑ k ∈ range J, J.factorial*((L*r)^(k+1)*N.choose (k+1))) ≡
      L*N * (r * polynomial J T) [MOD L*N*N] := by
  rw [polynomial,mul_sum,mul_sum]
  exact sum_modeq _ fun _ hk => binom_term hn hj h (mem_range.mp hk)

theorem binom_tail (ht : N*N ∣ L^J) (hk : J ≤ k) :
    J.factorial*((L*r)^(k+1)*N.choose (k+1)) ≡ 0 [MOD L*N*N] := by
  have hd := ht.trans (Nat.pow_dvd_pow L hk)
  rw [Nat.modEq_zero_iff_dvd,mul_assoc L N N,mul_pow,pow_succ' L]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left L hd) _) _) _

theorem binom_jump (hn : 0 < N) (hj : J ≤ N) (h : L*r + T ≡ 0 [MOD N])
    (ht : N*N ∣ L^J) :
    J.factorial*(1+L*r)^N ≡ J.factorial + L*N*(r*polynomial J T) [MOD L*N*N] := by
  have he : (1+L*r)^N = 1 + ∑ k ∈ range N, (L*r)^(k+1)*N.choose (k+1) := by
    rw [add_comm,add_pow,sum_range_succ']
    simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,one_mul]
    exact Nat.add_comm _ _
  let f := fun k => J.factorial*((L*r)^(k+1)*N.choose (k+1))
  rw [he,mul_add,mul_one,mul_sum]
  apply Nat.ModEq.add_left
  have ha : (∑ k ∈ range N, f k) =
      (∑ k ∈ range J, f k) + ∑ k ∈ range (N-J), f (J+k) := by
    rw [← sum_range_add,Nat.add_sub_of_le hj]
  have hz : (∑ k ∈ range (N-J), f (J+k)) ≡ 0 [MOD L*N*N] := by
    have hx := sum_modeq (range (N-J)) (f:=fun k => f (J+k)) (g:=fun _ => 0)
      fun k _ => binom_tail (r:=r) ht (Nat.le_add_right J k)
    simpa using hx
  change (∑ k ∈ range N, f k) ≡ _ [MOD _]
  rw [ha]
  simpa only [add_zero] using (binom_initial hn hj h).add hz

end Sun303516.Dyadic
end

-- SunProof.Jump
section

namespace Sun303516.Dyadic

variable {u k n J T m : ℕ}

theorem raised (hu : Odd u) (k n : ℕ) :
    (1+2^(k+3)*Q k u)^(2^n) = 1+2^(k+3)*2^n*Q (k+n) u := by
  rw [← Q_spec k hu,← pow_mul,← pow_add,show k+1+n=k+n+1 by omega,Q_spec _ hu,
    ← pow_add,show k+3+n=k+n+3 by omega]

theorem Q_jump (hu : Odd u) (hj : J ≤ 2^n)
    (ht : 2*n ≤ (k+3)*J) (hh : 2^(k+3)*Q k u + T ≡ 0 [MOD 2^n]) :
    J.factorial * Q (k+n) u ≡ Q k u * polynomial J T [MOD 2^n] := by
  have htail : 2^n*2^n ∣ (2^(k+3))^J := by
    rw [← pow_add,← pow_mul,← two_mul]
    exact Nat.pow_dvd_pow _ ht
  have hg := binom_jump (by positivity) hj hh htail
  rw [raised hu,mul_add,mul_one,mul_left_comm J.factorial] at hg
  exact Nat.ModEq.mul_left_cancel' (by positivity : 2^(k+3)*2^n ≠ 0)
    (Nat.ModEq.add_left_cancel' _ hg)

def squareLoop : ℕ → ℕ → ℕ → ℕ
  | 0, x, _ => x
  | n+1, x, M => squareLoop n ((x*x)%M) M

theorem squareLoop_correct (k x M : ℕ) :
    squareLoop k x M ≡ x^(2^k) [MOD M] := by
  induction k generalizing x with
  | zero => simp [squareLoop,Nat.ModEq]
  | succ k ih =>
    rw [squareLoop,pow_succ',pow_mul,sq x]
    exact (ih _).trans ((Nat.mod_modEq ..).pow _)

def twoPow (n : ℕ) : ℕ := 1 <<< n

theorem twoPow_eq (n : ℕ) : twoPow n = 2^n := by
  simp [twoPow,Nat.shiftLeft_eq]

def smallQ (k n u : ℕ) :=
  squareLoop (k+1) u (twoPow (k+3)*twoPow n) / twoPow (k+3)

theorem smallQ_ok (hu : Odd u) (k n : ℕ) :
    smallQ k n u ≡ Q k u [MOD 2^n] := by
  simp only [smallQ,twoPow_eq]
  have he := squareLoop_correct (k+1) u (2^(k+3)*2^n)
  rw [Q_spec k hu,Nat.ModEq] at he
  replace he := congrArg (fun r => r / 2^(k+3)) he
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _
    (by positivity),Nat.div_eq_of_lt (by exact one_lt_pow₀ (by decide) (by omega) : 1 < 2^(k+3)),
    zero_add] at he
  exact he

def minusMod (N x : ℕ) := N - x%N

theorem minusMod_ok {N : ℕ} (hn : 0 < N) (x : ℕ) :
    x + minusMod N x ≡ 0 [MOD N] := by
  have h := (Nat.mod_modEq x N).symm.add_right (minusMod N x)
  apply h.trans
  rw [minusMod,Nat.add_sub_of_le (Nat.mod_lt x hn).le,Nat.modEq_zero_iff_dvd]

theorem minusMod_dvd {N L x : ℕ} (hL : L ∣ N) (hx : L ∣ x) :
    L ∣ minusMod N x := by
  have hh : L ∣ x%N := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hL (x/N))).mpr
    rw [Nat.mod_add_div]
    exact hx
  exact Nat.dvd_sub hL hh

theorem Q_target (hu : Odd u) (hj : J ≤ 2^n) (ht : 2*n ≤ (k+3)*J) :
    let r := smallQ k n u
    let T := minusMod (2^n) (2^(k+3)*r)
    J.factorial * Q (k+n) u ≡ r * polynomial J T [MOD 2^n] := by
  intro r T
  have hh : Q k u ≡ r [MOD 2^n] := (smallQ_ok hu k n).symm
  have he : 2^(k+3)*Q k u + T ≡ 0 [MOD 2^n] :=
    ((hh.mul_left _).add_right T).trans (minusMod_ok (by positivity) _)
  exact (Q_jump hu hj ht he).trans (hh.mul_right _)

end Sun303516.Dyadic
end

-- SunProof.Horner
section

namespace Sun303516.Dyadic
open Finset

def horner (F T d R : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let M := twoPow (d*(i+1))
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
    rw [horner,twoPow_eq,segment_succ,show R-(i+1)+1=R-i by omega]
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
end

-- SunProof.Eval
section

namespace Sun303516.Dyadic

structure Param where
  b : ℕ
  k : ℕ
  R : ℕ
  a : ℕ
  F : ℕ

def Param.n (P : Param) := P.a+P.b

structure Valid (P : Param) : Prop where
  fac : P.F = (2*P.R).factorial
  dv : 2^P.a ∣ P.F
  od : (P.F/2^P.a)%2 = 1
  short : P.k+3 ≤ P.n
  length : P.n ≤ (P.k+3)*P.R
  few : 2*P.R ≤ 2^P.n

variable {P : Param} {u v : ℕ}

theorem Valid.cancel (h : Valid P) (hv : P.F*u ≡ P.F*v [MOD 2^P.n]) :
    u ≡ v [MOD 2^P.b] := by
  have hh : Odd (P.F/2^P.a) := Nat.odd_iff.mpr h.od
  have hc := hh.coprime_two_left.pow_left P.b
  apply Nat.ModEq.cancel_left_of_coprime hc
  apply Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^P.a ≠ 0)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_div_cancel' h.dv,← pow_add]
  exact hv

end Sun303516.Dyadic
end

namespace Sun303516.Dyadic
open Finset
variable {P : Param} {u : ℕ}

def weighted (P : Param) (u : ℕ) : ℕ :=
  let L := twoPow (P.k+3)
  let N := twoPow P.n
  let r := smallQ P.k P.n u
  let T := minusMod N (L*r)
  r * horner P.F T (P.k+3) P.R P.R % N

theorem Valid.weight (h : Valid P) (hu : Odd u) :
    P.F * Q (P.k+P.n) u ≡ weighted P u [MOD 2^P.n] := by
  let N := 2^P.n
  let L := 2^(P.k+3)
  let r := smallQ P.k P.n u
  let T := minusMod N (L*r)
  have ht : L ∣ T := minusMod_dvd (Nat.pow_dvd_pow 2 h.short) (dvd_mul_right _ _)
  have hj : 2*P.n ≤ (P.k+3)*(2*P.R) := by
    rw [Nat.mul_left_comm (P.k+3)]
    exact Nat.mul_le_mul_left _ h.length
  have h1 := Q_target hu h.few hj
  have h2 := horner_reduce (T:=T) ht (N:=N) (Nat.pow_dvd_pow 2 h.length)
    (by omega : P.R ≤ 2*P.R)
  rw [← h.fac] at h2 h1
  simp only [weighted,twoPow_eq]
  exact h1.trans (((h2.symm).mul_left r).trans (Nat.mod_modEq ..).symm)

def exactLog (k u : ℕ) : ℕ := (u^(2^(k+1)) - 1) / 2^(k+3)

theorem exactLog_eq (k : ℕ) (hu : Odd u) : exactLog k u = Q k u := by
  rw [exactLog,Q_spec k hu,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

def CertRow (n K k b i : ℕ) (p a : ℕ → ℕ) : Prop :=
  (∀ j : Fin n, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
  (∑ j : Fin n, a j * exactLog k (p j)) ≡
    K * (∑ j : Fin n, exactLog k (p j)) [MOD 2^b]

def tested (P : Param) (n K i : ℕ) (v a : ℕ → ℕ) : Prop :=
  (∀ j : Fin n, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
  sumN (fun j => a j * v j) n % 2^P.n = (K * sumN v n) % 2^P.n

theorem to_cert {n K i : ℕ} {p v a : ℕ → ℕ} (hp : Valid P)
    (ho : ∀ j : Fin n, p j % 2 = 1) (hv : ∀ j : Fin n, v j = weighted P (p j))
    (ht : tested P n K i v a) :
    CertRow n K (P.k+P.n) P.b i p a := by
  refine ⟨ht.1, hp.cancel ?_⟩
  have he := ht.2
  rw [sumN_eq,sumN_eq] at he
  have step (j : Fin n) :
      P.F * exactLog (P.k+P.n) (p j) ≡ v j [MOD 2^P.n] := by
    have hh := Nat.odd_iff.mpr (ho j)
    rw [hv j,exactLog_eq _ hh]
    exact hp.weight hh
  rw [mul_sum,mul_left_comm P.F K,mul_sum _ _ P.F]
  refine Nat.ModEq.trans ?_ (Nat.ModEq.trans (show (∑ j : Fin n, a j * v j) ≡
    K * (∑ j : Fin n, v j) [MOD 2^P.n] from he) ?_)
  · apply sum_modeq
    intro j _
    rw [mul_left_comm P.F]
    exact (step j).mul_left _
  · exact ((sum_modeq _ fun j _ => step j).mul_left K).symm

theorem exactLog_stable {s t b : ℕ} (hs : b ≤ s+2) (ht : s ≤ t) (hu : Odd u) :
    exactLog t u ≡ exactLog s u [MOD 2^b] := by
  rw [exactLog_eq _ hu,exactLog_eq _ hu]
  induction t, ht using Nat.le_induction with
  | base => exact Nat.ModEq.refl _
  | succ t ht ih =>
    have he : 2^(t+2) * (Q t u)^2 ≡ 0 [MOD 2^b] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)
    rw [Q]
    exact (Nat.ModEq.add_left _ he).trans (by rw [add_zero]; exact ih)

theorem CertRow.lift {n K k b i t : ℕ} {p a : ℕ → ℕ}
    (hr : CertRow n K k b i p a) (hk : b ≤ k+2) (ht : k ≤ t)
    (ho : ∀ j : Fin n, p j % 2 = 1) : CertRow n K t b i p a := by
  have he (j : Fin n) := exactLog_stable hk ht (Nat.odd_iff.mpr (ho j))
  refine ⟨hr.1, Nat.ModEq.trans ?_ (hr.2.trans ?_)⟩
  · exact sum_modeq _ fun j _ => (he j).mul_left _
  · exact ((sum_modeq _ fun j _ => he j).mul_left K).symm

end Sun303516.Dyadic

namespace Sun303516.RowTest
open Sun303516.Dyadic Finset Matrix Sun303516.Height
variable {n X E K t b : ℕ} {p : ℕ → ℕ} {A : Fin n → ℕ → ℕ}

def shifted (K : ℕ) (A : Fin n → ℕ → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (A i j:ℤ) - (K:ℤ)

theorem full_rank (hk : 3 ∣ K)
    (ha : ∀ i : Fin n, CertRow n K t b i p (A i)) :
    (shifted K A).det ≠ 0 := by
  have hu : (Int.castRingHom (ZMod 3)).mapMatrix (shifted K A) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    have he := ((ha i).1 j).2
    have hv := congrArg (fun r : ℕ => (r:ZMod 3)) he
    simp only [ZMod.natCast_mod,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fin.val_inj] at hv
    have hz : (K:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
    change (((A i j:ℤ)-K:ℤ):ZMod 3) = _
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hz,sub_zero]
    exact hv
  intro he
  have ht := congrArg Matrix.det hu
  rw [← RingHom.map_det,he,map_zero,Matrix.det_one] at ht
  exact zero_ne_one ht

theorem annihilates (ho : ∀ i : Fin n, Odd (p i))
    (ha : ∀ i : Fin n, CertRow n K t b i p (A i)) (i : Fin n) :
    ((2^b:ℕ):ℤ) ∣ (shifted K A *ᵥ (fun j : Fin n => (Q t (p j):ℤ))) i := by
  have he := Int.natCast_modEq_iff.mpr (ha i).2
  simp only [Nat.cast_sum,Nat.cast_mul] at he
  have hh := Int.modEq_iff_dvd.mp he.symm
  change ((2^b:ℕ):ℤ) ∣ ∑ j : Fin n, shifted K A i j * (Q t (p j):ℤ)
  simp only [shifted,Matrix.of_apply,sub_mul,sum_sub_distrib,← mul_sum]
  have hv (j : Fin n) : exactLog t (p j) = Q t (p j) := exactLog_eq _ (ho j)
  simp only [hv] at hh
  exact hh

theorem small (ha : ∀ i : Fin n, CertRow n K t b i p (A i)) (i j : Fin n) :
    (shifted K A i j).natAbs ≤ K := by
  have he := ((ha i).1 j).1
  change ((A i j:ℤ)-K).natAbs ≤ K
  omega

structure Listed (vec : ℕ → ℕ) (n X : ℕ) : Prop where
  pos : 0 < n
  first : vec 0 = 3
  odd : ∀ i : Fin n, vec i % 2 = 1
  distinct : ∀ i j : Fin n, vec i = vec j → i = j
  covers : ∀ p : Fin (X+1), p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin n, vec i = p.val

variable {vec : ℕ → ℕ}

theorem Listed.prod (h : Listed vec n X) {x : ℕ} (hx : Boxed X E x) :
    ∃ a : Fin n → ℕ, (∀ i, a i ≤ 2^E) ∧
      (∏ i : Fin n, vec i ^ a i) = x := by
  let q := fun i : Fin n => vec i
  let U := (univ : Finset (Fin n)).image q
  have sub : x.primeFactors ⊆ U := by
    intro p hp
    have hne : p ≠ 2 := fun he => hx.1.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨i,hi⟩ := h.covers ⟨p,by have := (hx.2 p hp).1; omega⟩
      (Nat.prime_of_mem_primeFactors hp) hne
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  refine ⟨fun i => x.factorization (q i),?_,?_⟩
  · intro i
    by_cases hp : q i ∈ x.primeFactors
    · exact (hx.2 _ hp).2
    have hz : x.factorization (q i) = 0 := by
      by_cases hh : (q i).Prime
      · exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hp (Nat.mem_primeFactors.mpr ⟨hh,hd,hx.1.pos.ne'⟩)
      exact Nat.factorization_eq_zero_of_not_prime _ hh
    exact hz.le.trans (Nat.zero_le _)
  · have he := product_on hx.1.pos sub
    unfold U at he
    rw [prod_image (fun i _ j _ hij => h.distinct i j hij)] at he
    exact he

theorem enforce (hl : Listed p n X) (hk : 3 ∣ K) (ht : b ≤ t+3)
    (hbox : n.factorial * (2^E * K^(n-1)) < 2^b)
    (rows : ∀ i : Fin n, ∃ a : ℕ → ℕ, CertRow n K t b i p a) :
    Separated X b E := by
  choose A ha using rows
  intro x y hx hy he
  obtain ⟨a,hx1,hx'⟩ := hl.prod hx
  obtain ⟨c,hy1,hy'⟩ := hl.prod hy
  let q := fun i : Fin n => p i
  let j : Fin n := ⟨0,hl.pos⟩
  let L := logarithm t b ht
  have hq (i : Fin n) : Odd (q i) := Nat.odd_iff.mpr (hl.odd i)
  have hh : (2^b).Coprime (L.f (q j)).natAbs := by
    have heq : q j = 3 := hl.first
    rw [heq]
    change (2^b).Coprime (↑(Q t 3):ℤ).natAbs
    rw [Int.natAbs_natCast]
    exact (Q_odd _).coprime_two_left.pow_left _
  have heq := smooth_separation L q hq (shifted K A) j K (2^E)
    hh (full_rank hk ha) (annihilates hq ha) (small ha)
    (by rw [Fintype.card_fin]; exact hbox) a c hx1 hy1 (by
      change (∏ i : Fin n, p i ^ a i) ≡ (∏ i : Fin n, p i ^ c i) [MOD _]
      rw [hx',hy']; exact he)
  rw [← hx',← hy',heq]

end Sun303516.RowTest


namespace Sun303516.LowCert
open Sun303516.Dyadic

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def cfg : Param := ⟨36864,125,304,605,0xb8fbc76a93a42fc2b7206c9767fa92011e3d8becfff0e32769cbc418bdf9d00de749f6a2bb4dd752ad89834f009520a4ec36d8830632176053dfd85ae7c7d68caec0630a73e77902b5da93a2a173f5f4cf948193bff055d81cc9e7e0801ff0b38163913d1d00561561d885777f6985e2321b9c7a90b483583290ea0aca62a729f7a5a887587b4c7ef4aa78972d3d4b40e206c9b1d89d3795abfd95e8eb9e3f42edc3e6f6e210f33b3107d2d6d9db102085149d34cf068ac389b08e776db0b0a972dcf17505cf86cc0ab539f8d7f10aea9e5827abe33383e29e71ab9aa119c8c38c6e8b68f90056ec06d00079909e1dd94ad9eab9d3eb71b978a5536583bf9774281c547cccaeee183b33494814bfbcfbf1814585ce4d8a28dba6c0f1d29bc56b6fb65ecd958a78252dd80c2d0b801fe96df733badc4a9c5dc93880ae99d11b19a2fa93d4525f8ec2e680eaee9e82d593d57656826a91a279e69f4fc8ff5a7affcb13d230db7a39f70b00a07504662d04211e44581c8bc3fc7d14eb0bb5be7a99d2d3fbf114b6bafadfe61af0f362e15bd5cea39b6a980bf6b97c1b1d8bdad0e96efdec82903c421b12976a4507a0a7144293fb581f344f8411e0ee1f6f025d982a7174eeb7eaca314ec208e9c825a6f3ef05ec618f3416967298d9b8a6c2c23d633e2c863c42bb86abf1c74547e55ae5d927ece8a20f418dfd0704a02a6c058af06f6c14b724a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
def primeAt (j : ℕ) : ℕ := ps.getD j 1
def offset : ℕ := 3 * 2^1604

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem valid_cfg : Valid cfg := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem odds : ∀ j : Fin 23, primeAt j % 2 = 1 := by decide +kernel

-- Normalize one entry per declaration. The kernel checks the defining
-- equality, so no trust in an external table of logarithms is needed.
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v0 : { u : ℕ // u = weighted cfg (primeAt 0) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v1 : { u : ℕ // u = weighted cfg (primeAt 1) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v2 : { u : ℕ // u = weighted cfg (primeAt 2) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v3 : { u : ℕ // u = weighted cfg (primeAt 3) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v4 : { u : ℕ // u = weighted cfg (primeAt 4) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v5 : { u : ℕ // u = weighted cfg (primeAt 5) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v6 : { u : ℕ // u = weighted cfg (primeAt 6) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v7 : { u : ℕ // u = weighted cfg (primeAt 7) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v8 : { u : ℕ // u = weighted cfg (primeAt 8) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v9 : { u : ℕ // u = weighted cfg (primeAt 9) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v10 : { u : ℕ // u = weighted cfg (primeAt 10) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v11 : { u : ℕ // u = weighted cfg (primeAt 11) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v12 : { u : ℕ // u = weighted cfg (primeAt 12) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v13 : { u : ℕ // u = weighted cfg (primeAt 13) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v14 : { u : ℕ // u = weighted cfg (primeAt 14) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v15 : { u : ℕ // u = weighted cfg (primeAt 15) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v16 : { u : ℕ // u = weighted cfg (primeAt 16) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v17 : { u : ℕ // u = weighted cfg (primeAt 17) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v18 : { u : ℕ // u = weighted cfg (primeAt 18) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v19 : { u : ℕ // u = weighted cfg (primeAt 19) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v20 : { u : ℕ // u = weighted cfg (primeAt 20) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v21 : { u : ℕ // u = weighted cfg (primeAt 21) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v22 : { u : ℕ // u = weighted cfg (primeAt 22) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def values (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then v0.val else v1.val) else (if i < 3 then v2.val else (if i < 4 then v3.val else v4.val))) else (if i < 8 then (if i < 6 then v5.val else (if i < 7 then v6.val else v7.val)) else (if i < 9 then v8.val else (if i < 10 then v9.val else v10.val)))) else (if i < 17 then (if i < 14 then (if i < 12 then v11.val else (if i < 13 then v12.val else v13.val)) else (if i < 15 then v14.val else (if i < 16 then v15.val else v16.val))) else (if i < 20 then (if i < 18 then v17.val else (if i < 19 then v18.val else v19.val)) else (if i < 21 then v20.val else (if i < 22 then v21.val else v22.val)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem vals : ∀ j : Fin 23, values j = weighted cfg (primeAt j) := by
  intro j
  fin_cases j
  · exact v0.property
  · exact v1.property
  · exact v2.property
  · exact v3.property
  · exact v4.property
  · exact v5.property
  · exact v6.property
  · exact v7.property
  · exact v8.property
  · exact v9.property
  · exact v10.property
  · exact v11.property
  · exact v12.property
  · exact v13.property
  · exact v14.property
  · exact v15.property
  · exact v16.property
  · exact v17.property
  · exact v18.property
  · exact v19.property
  · exact v20.property
  · exact v21.property
  · exact v22.property

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem certify {i : ℕ} {a : ℕ → ℕ} (h : tested cfg 23 offset i values a) :
    CertRow 23 offset 37594 36864 i primeAt a := by
  have hk : cfg.k + cfg.n = 37594 := rfl
  have hb : cfg.b = 36864 := rfl
  rw [← hk,← hb]
  exact to_cert valid_cfg odds vals h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r0 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x344d6e762d615c1b8690f16fae49a0d0f3e8b921d5795d5c22fa13e22a4570a45597974e1f704aebb3cd55f5c0e744ca892a0b6a7c26d5036e315e48288ea3cf75e032a47910e4a659b6d83e49cdb64cc9ad25e9eb74a4aafe0e8ee5e7c89a76020c230b7cea3eb20b742106980a9e6dfd5038761a0ac44a798efa6fef50dc2531f35c59c3ee857eadccd34e311cb41e699e9c389967bce6cc41794cd937786fe9b550fcc78fe34ac23ef7a416569bd66d269e2469ca95f99a455e533a170c2ff5919d22a3d82ab0ae else 0x2c4f9f57c2104b66f09b76cab6a7f04e64cc94e69ebe3713580da7b595f9fad297f575224f14b1a84628fcac04bbf38c6e0ad9dd709d205f948929aea553a342c547ce6b0c449b0a882a890f149511dc22fb465edbf82464430ba90038ff6c0e803e600a0db7328e301f2d04b831b75f2e01908c66eea1c3486a3ea4b044aea431eb5bb786869004153fefdfddf1d7e86609ce05850e5f4c91a588353cb419602169d1beaca9b72f8840a737347748197709d314f94d39ae99a84ca4a19daff2cb47eb87054ebe001f) else (if i < 3 then 0x3137d5ea7ec47e7e789eaf9cbc47a5a92d13570c6388063cc66b351ef2550a10d6fbaa9864f8baaadcf13c0eb846967ec91ac1be99a0df254eee5702e1e4cc443889c0b9888b9715e8ad59ff0b420ac6e9fb64ad1f3a2b94450f1b9bb6209eb19b0e45fdbb46403fd2d0057221ca056da24c605c59e374334450c687dcc95a8e6e7a1dc7e7ab4da0e7e620c0eaf1c04112eacf9378a695189b8010cd5f253b3e21a4de901d2db857719ba6b4216e719df7cc1acdde30b88efaa7e29b43a484cc5a0120d3005b2c0028 else (if i < 4 then 0x33e407525e7fbbac152944f191ba0afb44c6845eb3cb3e86601324fa5ba990d5d55aa08c2f09fa74ce606088f5c91293bf134f9acd855eb7de090c19831cb18d49f4eaf04509a9a10b888018ac9fd2404b8b041fee730f05359819f208184aa05735d87d35c7655288c4997836fd0cee2df3ad4453879b70c90f568f8c7efe31c2b70472b372cdbcc85806f31fda9ef58726e8ff8709576bb04f3b4d3569ba0dc930cc96e4d90f2b5828b2d131159ee69f55c70559130654ef6fef588bc7baf26702a3d0f40b6a3100 else 0x2e1ee5430915e36f5948047cfc3724a4293d446aca775d0b5b7f7851ee44ed45f67f5108f64e39d532635b4b24c6432a9ffc18e93ceddf6baded9949f073edb837238fadb20bf1bf5e99070457021bd053d017b389e22a540dd72c591967d922720a5221cdfaf776be7c330fabefeee64710d8cf108930b97b621db46138bf3aaa6e5ba5f1b4b7ada7e7f61e0d648bcef4bb2ba05ec0d749a8d565555c98453494f9fb58839627adaabb23f6c0d46997d56cccfb23e7fff21b848a9e2e6bdcd4a14e3ff88c171783f6))) else (if i < 8 then (if i < 6 then 0x2db3537fcf1348bbf70af6f5b3b6579836e1079f10f6bad48359887c9715fbcfeeecbe1d43c1b24d8f6a853bdab1f9dbd66874169c203a4108c7b56cfed820a028e3d797995a892e1080ffcc0d1f4bcf9925a39401f7261c9acd710d31a71ccdfe1408768ef0be37ea3cbc9062749dbbde92dcf087d1387cb92424ac57e8d11d52a167abdbcffb5891ff2086ccfff854ac8959ba10c47a6006b50f4fff392a57fb41373bb60af955b93e75aea9bba41679ea42db2b05dd858b0db52de97631b0423a21825177740866 else (if i < 7 then 0x3761f9d07a2ce404b371058af99482f08409707ff96fb1974f55c1949f3350b17569c01ebaf95153d4bf0ee6796c2bd6f1cf2c9d098d4a622e08c31b611eff1ad5a56a0fe26711c3828c885922f040021f90f9b5113106a6af9f58f29e12bb5a121f3786f276dbcc0c908ea5f729ec2a9c1116b3e8be010995fbd4595baa8c1625fe7da5d14421c83959b8ed95dbd9dd67855e694d4a6a69670bc1b84b2f9a04282a3a80f65376edd26c791b5f4fa15da23e892ade05dc13b61e815dd5b99d3ab7dfb8b4ec13f78dc8 else 0x38f8f1ffb76ceae4f05dfca459bdbb6eb4ba7c39a8a166f5de9076a7c6a37f68382c4612f054a258c10239d919d357879ce23c707c8bdd7f0dbbb935693f64b9a8a7a4d28ba751d4dd07756c1ff5b7ba565f27e9765fdc9b3ec86f118afc46db6057501f3b4c2c50a807c48f521de840e9eb493821225b1d2fdef6fe10b585265b047aceca1f8d7dc2767e7431e7a6c24f0042c7d4bdec24ecd313c42557550d678707402972f0a5be1f0853455085c6022c37eb06d481036633e5142b3c7655103a0f27fee8ab50cf)) else (if i < 9 then 0x2488416bffc7261fc8994a66e4b2a594d49d8ac6331a1439f609e8ed6b700590bca821875c35fca7e3441393e6d95609893fba019e155ea2c4a2963d750157aece48fb154d2deba72e3513c5d409d8d629a2114e6f8133f4f8b748b5886ed2ba504b78be030aac7ffc59d9dbaafb3aececa748add37b28f649261db8ccfa18a05adf38ecfe7ceef6081896c98da3ed567b161b340e8b04aed8a707d1b83fec8a28e4ee9ca6f6812e246a016c7412a5889c05988e6622fc09621e9811efc07bc2d7512f64c6b9bfe23d else (if i < 10 then 0x2dd42336a8db96114df0b17f4ac5ff9a2e3fe5a0d047792f3b3770745cfb68ca7098fc5909ce51c5fcdc03dc0ff2e288563bc717e8f9b4ec7374feb45b796fe700578226337ce5a25df7aa132e7b50b8190b6a4571541542de73de564925d6ae25c08e336fd0defabd8de0a49cb07b555e62d2afbe3b165708ee33a581d49877f057ca6e8ca16f2d45d3723b6a85575b260ceebc47f3811ad168216324fcbabb481937e8737b7121fe0f4fc04db29c4edee2b366008b79abf0ffb18ad7eef18859d75308e8eecf8fbb else 0x2af60bfc4240e8190bc8d2ee2e97fed54630f79ef8eb748bc99ede487c7aa8d857dcfe1cdb9afd17ab4f5b53fe7c5fc5d45e10e165fc43a4575e3646a0331ce7b4d145e7939a1979be70d39ff2a5715fd4ce6d3e47f26ea5c73e19b8baa6d47e4b6ba61bfd48741756fd87ccf62c6d9e85e3a5076a3a38b2b7821c70b3ab60dd582afd8bddf19cc43d0daae69130e9f2f676b336b853793ddf0926b4d7721559fa076c5e8cf49a3f7d8001aac95dfb97b7bd9573cba75a81153aa90a6bf98995827e91ae05c18a0377)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2cd0d292a8abef282129ed57cb75ba0364c1dcc294359288bab48a833cc3dd2639b1effade45073a965d248993d7e3731fb0f844b4227ce682fefb580449f892aabb21bc356f3a8bf80b0622238a5d4d20de5792b69bb5b4a7c3a532824dbd0d7d250ede81d6e442a92a0ccbda730cb989e006e85455ac59f3cb698f56e37b30206a1ee61876ae71562b3973cb8ee9312e649810c3eb517fd5033bd18d1e10494f6adccdc05ca817dba2a5320a35987c4abb3e2b84531809f154ecbddec9ef984428fa157768af0609 else (if i < 13 then 0x2e44c827af134419418e50c55e12292b1e20a671af0d523d8d9859d1739ea09509431539d39d2e7c99d3f3129972fe756096551ce1cd1b771f62da630d901b1c1354cf3fedd7020d2b6eec1323df9508aa194ff97ed71e9afeed1b62552283db409a6641e6620a940588ceec9b2a88844db7cb7a887cda8f2e284a7174e44a5e24748b51ec1a8d35f7d39662395e39e44a3868c2c7657d8c3adbcb9cd29dec3e7660ea798a44880d3bf952592f8f413470f173b6d524859f2037b5efec32cf200c152f5454c0245bee else 0x33125d7446c6fa911f771c0b8ee12514adca9d641c11c548b3a64bdba855857b2b2b1ab1e87261f0fd9061b69e54c26570b38e6b91c789c1033f4b7cc92bb3abc93f3587cc6b99d79604616762de5a4d7fd9791113257ffb68911aabc0e956077ceb087434e486f9440d8eda986e75822b23281731c502e3b5e71217e1a84123574d9eae2617a834a38a4071297976aab6b0002fa7ae15239e16f5bff53224fc1230e8ce9daa8402284e13aad19c3e29bdef0d939bc126516e7af15b08a143dfb5ea94bbbb84c28aaf)) else (if i < 15 then 0x22b6d335a4c7463a8cf9258f8c8089c3038e53ed7f2b083225f6df9dfd53f00de0f7d97549e206f90640ce1b06cfba6ed3ef5882615c4f0f8c4f39d1d49aad731136c989598e84ae2ab548f4ebb83712e61405eae074e1e22e5ecc721e25ee253fa56034ed97bbf915998a5e59403bf767551683381e35603512e2e25467143ca797281a823e00189ffc313f47dfa0587543b893bb51ed301fb7c104df99773eef593af677be2a1325ce70cf1b6a859518f19bd01bcd82e438ba629ce5fb792121971822f7903751e9 else (if i < 16 then 0x2e8b9fbc778d8631dbd0e31377dfb79cc9d7f8a6c84064866ac3b6cd8eb21535ae5e2dde8a534253a0779b48a036134be77f480dbfbc8cb2d7ea4a7155ae4b1c9ae833e065038d22cac3d1b256857bbfd188da6a841e194d96de5096644ac247b41d23d3c4f5dc6464650fdb0f571509521c064f88514b96ee1b3970a77110362225dcbf3d943a7c7c7bf6049c1bae6f18745acb989ebaf42d0a2b41d6bcc412217668032e3c3159532da064cc1652b488e20e6cdb4783cbb37053695a5ca63311d02a2c35c1203a90 else 0x357c1798d5155ed7b844b1c3e30e246147727293c5c0b8f417b8c79f108016f6f62ca9f61453e6acc36dc62b048a4c6e5f39a76247418dbceb9fdb706016f33859e4aff2359771b5365cf983fb4e1bed6f6ba374027f448b7849ae1354bfbbae0f855e7a5e13ff79fdf2eb9b3aed5f31e295f1c2f8440e519ede541b540993f3f18ba4aad81d3f111e537f28487322d67e54f191f8814f8ef34632743bbb80e01a78c6e0e4d8222a68ab7e00a012e9d032f8a5d1f6826edc8283334e3238e7c1dbd0cd0b5bff3379e0))) else (if i < 20 then (if i < 18 then 0x2d78976087ef6767320c734bc8bf0b2cf9f9c8fd7f27e5c4fe225b8f434b80df54020216654094785101f6ebce421830e2633b124254cbcfac2ebb819d88e8db032557e3a8fdf6764278d354004331c9a7adfc049338cdc2fc2ffd0f48c560aec4f148dba6813a15f3cecbf57656aa8b4e7294a895e1ba5aad106faa6585259bce404c22ab32d555134cf88f4b55e939eec51268438a04655eb51bb9dcb87d8b9f86810b25d75d691c48a170c8b182c6cb6bca2139ac04775cf8f14d27ed105b9e185b794cbf8a0db9 else (if i < 19 then 0x30e6a461136237093f75fca410ae831e7546d8a962b650458ea8309235c91a98c103f55b9cff9e309f6f9950c5d35476b0b3968b4395b8ba6cb2c7678d76313c95a26faefa18f5007271a2419fa45b159f61da7b8cf6b69e130a25d72dbc293f4a9a28577b880a8a81f4089f900b82508e8938bfd79af02dd10ae9dd5f71a8b1634447946250949d293832124b76e215208bf79bf14ac53906c492e4ad8af590de5b4711d714bbee8e990c2fade9458f34aa570a421b53c03e83143c08aebbe9a0b37c54ba25f5b42e else 0x2fd0723147fa8e6a17085c3be332a2819785ab0668672f95bce60ba1e05b9bc35f13aa820d93dde7fce4d31c888047732844ea5dbb6f48d05f52a792698666c295ba1a5addc6a1aaa2f696787c6ec5bfad3d2749c37738396f400e09505fe457e7a4d7182039b9eb6c5adc6e8782d69d26cc0811449d879b83c750d5062786c072fa3699c00de02c2b77ced5f189f9a322072bc9704743e075bd879a62a81577135b8527fdf9420e8eb976d317d00820073d6260ff323fa90108bcb51581839bd15f94585abaa1c95a)) else (if i < 21 then 0x2b8c1167a9161d0608f848556fff40c32bfbac37aa7449775ba44ef28d31173c759e2adf1cf4d7d8356f04ab4f3f1cf4402e726f71ecf830ead80a2efa0ee672d336ce45d7654c645d1d2662d481983d2cce76c794e88d842fb652765cd7a83239d0c30f7ebdbbef427fd5e5ab85df1be6750ea3e263bdae1e0db1a2b1f4736f3a1337e31ec42632f46747fd98a0bf4b0efbeedefd233a5e16fb76eb34664f3371cfa52e65518fc31a8702dc9e783381a428ed6bd981a331432095aacabcb696c10edc95e967da6df3 else (if i < 22 then 0x3de17d5299d9391e1e4562eba90045f73636fb2d62996890c235c184e9ffb71ff774a74efb845dadc741fe7b80c5052b58cd614fdf9bb7b6a604f7e9480edd2352fc91596c16038b729b327c11d1daa6100b1aa7cce835bee36c960ac60e3fe429a06f2b13e4ec5d94e8a5171cbfc48096d48b205fb7026746f07f42ba9a61676372c7293809001e60fd1a18f0043a8297e732510314bbfa4908860ec869eb23511a51a3694280ba7f2b0780f53b9dc5d2d65c58e0d31339ad0b685f8397d93d48396902655340120d else 0x30a226991f8d54486cc21fdf4eef24e34b8296a7b1d790a6b555733563821053dd1623d634e9d91ae5e89e816c821acf307e3cd1a3487e2b96334a73c0f23cdbdd9933ba7b416c9fe8f6015ce1617b8c2d15ca282d3228ccbe3a14e2b2ab3f997ae49af9a07b90b74dadb4c9e006b5b80fee52730444db299ae8815c304347c901f2d4308292ac511a6a7864f4bd7e22fa19207bd9dae0ceb10348bde7f1c3dcc506c1741551562a88b6eb7ddce4a1283f667f9fcfca5dc14409afececf58064498a85956321ee8283)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok0 : tested cfg 23 offset 0 values r0 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r1 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3b7b238182442a5bb7396e3619f077ada3dc7374281e6fff8514656261c0a7c368a1580e1bf286b6b56ec7a743de2983d4db4f4c0d9e68f223789631a52fcf939b762c9057bdff05f1ec5a8e0e1996bb16e70a24ef2c97b434e493a58deefa3b7f43b2abcdb9c51b421b01303b86b6fe4ad31fbaa2398f73adab53b4bdbb42d35dd5e50359a4abcfda2e7cd6b82458accfc0d084831f532a8674b6600eaa8f656ab743c7a2a36e97dbc95799ce90ccc3950d3b26c3c834d6976a2e4b575b18bea6e33c86b363175caf else 0x25daf22d7732183a33c50057b376fb0d5104964edb0eed41ac212484ee529458e4f66ddc85c98df6a26b33104169caaadc72efe6756d97c517b14e3041beeac3e96deba169540599960cfcb7d99ca9965bfca12fca37330538436f2f029e8ddcff3c9cb50f83d2f1720bc02ef23df6d7e444e81daafb88693c5145c869bd7dd867eec7f2457233f53177598675afebad481441ba8fdc6cd0ed87fbf3e351b80b79d1374b3b9885f2ca67856aa912211999cdcf927bea1d43375afb5de42427ebc90136656aba6268f8) else (if i < 3 then 0x3c86335d7503cf7511bb33c84a47d12761fb6ef1f9282b5d7a02bddd837b3ef4e4481c825ec0ed83ff092d7f40203a258ccc0448b2c58c269bcc3c4a4b163b5ae92e182a012941ec51a7b02e4de4a1c962beef744b42532defbc7193a896e54d0357445b73d71f3fcbf5543740fc82d18cae0612727a52476154267329727bfc33ee4755770ebd4f960083b55dc98c9c15dbe74dc56e579a741744bbd3a212413b6ae6974d030d0af8e0e3e2458aa92a5aa41efde32135f521bd1cd3b51842dcfad2f422ebc94dda44 else (if i < 4 then 0x396f0c7623fe6ab308fe0b5d104ec5b0dd7892904703a4025863a79d4e04c14cadb2a7882e6365176eee48c10820bded92646242f5926e0aec7b3f949dadd864f7776e7b87812ccf030fdb087d5166af4be8aacd9e56d87266e465e5208a87dce6ec7a1adc9d4d12e121475139f97efbda5f6fe9baf376e8fff5a93b966bc794a7129b6ea1c9cb3654e337575001bec27b8c827957a9fb29adb08ee1da139634694a6e960cc5153352cc1f18ee4340d3cf61587d70d2f9f5803fe958d9979bf3ad9a94ff7c858f5f56 else 0x3a0518c18f5be38dcaf32af61547e734bb2e1d0fcd1ee4f2d0b0eb719ce1a68402178bd637358606c796b8c9ce56ae82241cbab560d0db6c04d5a570c6e730a4ef348ae62ac9ff8600640fdf1e6af02153ecac3c61aecd46d6815cf27f3252e48128b4f3d71e611774c8f0a50373321ba1b73888c2087721e1e3644411f0c0b297b70ea61d57c48715e72e53fe4f7bfe0e95e61967d82ea3870f13feae1d8bbc63884af330504dd0a601959a634597c31c7c4ebbdfaad1e300b12e28f5376ac31b528e006297bcf020))) else (if i < 8 then (if i < 6 then 0x3067b1a4a17509bece83510bf42f5e182f5c40c6964aea0eab97a931b350c0eb9a565fcf1108610cb5f22cde80b9035ae40f2f025ffa6acc5316cc1d1bd8b218cc5c1c0394f5dd12066b79555d07180ecfff7dabda0ca5d9bbed9fd33535ca85c47212cac87e6961ccac3c4cb64af03b7f71ec51d72889389a629776b911eef2b8f0d40f413c7de2c54f6ed829a00b15693d00eb97cf4499a805c021dcbce48eb8ca50b44bd2045ac10b5002ca412ecc9517e390b16327b2d439d56d124885d76648a9703dec717337 else (if i < 7 then 0x3b2fba013612c683b18421a73134916bb601a30998e0ae31c41f37af1c12a46ceea7fdbbdc594d0fac01486cc17de7dd1d12df3d037b6ec062bc8e975cddc67006faf57f9058c19e5b52d40ce9ca5314c29e83ac4eb963447cbb697ddcfe010df14143d46f1cc75c1eb800414bb5b41e5ccd5d96662378f0aaa0ae13145914470666f194dae9579a92c45e481d804fc7457b9d6439125ea35afb3f652cbb34dda2992542a0ccb03406a9e50d4732a0b62f8927b364525f2431a7038fbc2d3e699c5eeb56112a6487cd else 0x2e5213dc0a07dd69bcba39a2d565c2c6af06121dde9610ed48c92fcdad25a0ee7039dbe2c8f9114309d807f0eabe383a7804c51eae00f50b873b96022870ffea709b763e3a3179342880fbe6391428a7ba125014cdd7a668a997113bbbd016500c8cdfe127ce41495c565c9eb6bc763ad47aa0c769cae792e0a46e64a70b050dc5e895cfd8ad202e63e5911c0a32f5981fa5994f091ee35ef3b88a8ecbc7555537750692fed0d2636a5000b0aad526bb5f5757eddc0e1be8b9597711f164ecdf49bc85fdfb6842d498)) else (if i < 9 then 0x333d229de787170c228ae103a316fc3f9e603c4c12a90a7f8984988d831b16eb70fd0b96037bc49e3fd0abe5131d8d9e5c94fa1fa73445dd9acf4112d1569cc30a809b6c45079af56d71be7c8c0bda7d6c490bdba2aabdaaa265085c1d6d4a12c768a53afec0015597fc2e9af7981413d6c51d1ae0ab561343bdd6b1d2e6ee1939d3f0eb66b8c103cc80d927978fa9c9d17269ef117c979f431a424734dad85ad35ce5576f198a2dd881810dfda516536ead581151ac3b9323610190045395cb6ce3d210904ceeb437 else (if i < 10 then 0x4128beed2009e96b23b8c46d7e5c0d288ab2d3a3e5f335e458105bb2ece2aa6a0bd81174dc0817021b99281ba3bd6fdbc22446f7f75afc642f22da0b44e580bec31a362998111dfd210b2a6ab313aa1b96811666cce48a17d033f1c397fbdbe81782bc3356f9c627c3374ef5b9d7cbe1e27776fc2e9262a1eb3d748b44d424a8c4fc0193313a3f58a2da5e817a4e511582dc55a37294daeef9cc2bdd25006f985598c9404b637d9ef8653ead8aa9f82e22464a33dffc8b221791466d2622c1b8db1378de37c77b0661 else 0x2f6ebdea4bb6fd3c763f8a233dcffe54a6d0d5b7583c2e1cbfc914f7b0bf4d9eaf7e3e5ce5af8b47a0b16cf7ac22d73e68f202951576ed37d4ffdf092a515a81ce8e220fe6b3a10806e5726b1a94ac025a50292fe74f927e1ea5479ec11d9071a3e2d09d3db42591062e192d84e3e6d58d527bda6037833790fa63094143539678efa6dc8d3a93bdb47cc6d09a7f4f8c7d1c4467c6d35f73efe893c45697ce7dc0b6714c7eaeddd638f74af8d20e5821f720e0e4253c951ae6b7be724bf56d9fa8320e952ee589435f)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x35b24ce721e248d34e44d504d3e0008a4fc78e0fa43adc9c818a3f39d4768c081917e47d89f254603ea502df7058d3f9947c3d28868f7e40f25a044f918cb5b9760f94d9076f10b9b8c8fda1b735a1bb7eaec1c39f5b23126163c68e24c96aaf55dfcbc5536c9b049e4f177a2537b91a6e486dceee154f4b36dab442d11a75745514f75da2bdccc00ce9c81b358da5b533b6ebc54b24246bfab6d906224ea8576fc5e43bed213a54fa8c7635f16aee2f503939dc24ca3216b3dbf7a82b2499d20d9e13eadd767d2c3a else (if i < 13 then 0x29e1505c7826721026b18719c7d5b747ffcc176f9b579f8f67a4dc3ae854c7f7d37b207bc30cee445f069930946a4d2d82af15f22f5690e6d9da7fe8f4b3aa6f30ad8918d4cea90c95589a0cddeaefd3611b4197bb064b62492a168da5fe0e5014b7c5a1aa30c094725978ca721cfad6b7c8264b7900634d58f1256bcdf30ea9b0c0137818b1cb04f6c2aa3d2ca857169dae65fd648bf7e3022b5136b224fc16bc53edb597556b640451623ffc7cebc292c33bfae3395ecfbe05904cb7a16e004eafdcd8a11a4b4fd7 else 0x2640cbd33bc8c6f4bd79fded9e7ceae7aadeecd27fc3a10e195409c2adb445c0ab1b98b7e930f09bf29db65c600ae278b6d6bb8caaa9376ab34bd0e8bfef9feeac1adef846911d77e6d20d4df57288ad3a06f2ff79220ecbb86e05f566ef8f4374af74adb6892ac4009f8023d7b3b96ae04a6a9ecc62671fd9f4afd8d3a4ff87fb0b5a919ef4268c443912c81a38baf49ee6bc331569eb4926ee494eb6233f20fe4259827a862aa9b1fd64159351500a0a7e8abaf1f54778eb8611e90c620e4fa830f6c2a62573c33a)) else (if i < 15 then 0x28ae464ed4e1f6248be08cbeef180893bf49a35ffac62b993588218d119c3722e86b99b71edd30314347257ad2d9bfb24d20e8e7b1c5f12b40e12896f39ece798ed83eab0a69b33eea6b083756d2d833f536e4e8a49f13d23448f5402743ea2a6c1e45fe5258c585ea6ead0fd4048b579065ca0d5fa3aaf674b69e17392d4d42be3815211353f098850a83f0c660c685de52fcbb6871e19a4fea1a9c6f40c71413368f19c33ed10d924340bf8013195e003bb78f87128fd46f89f353318b6084bee746c2ada4a9470b else (if i < 16 then 0x2a67eca7b7f94210d82d68a64010a577e38b8ad233b32b0364caece70b545cee4fd2902fbcd76b9a164ad93534128377baf0737e50365ae566ace6c2793d1338d65df3cc407e2746031b95cb3fa3917b9da9126a13089d97cac9847c9d30fbe6f838fbdafdcceb6e3b14381c4dcc38a4e33ad9345c280930e7ddff77ee4e798a2684c27c4ef674fbf7eab9edb34b4b52b9e468f07073861f657b6935843ab9758e11cd0a32c109d73b3660d0acfbf90e2d966b0e89c1a12a1043ef1df183cd58b424fa4bb4035bdb2e else 0x3e85e96558623403f0268776ab56ee3ffbddf1e95a73c715efb9395beb60200bf7365b9b3399a6f13e8d59469f01298fb0eaff10cb378566267831c83649c8ee63e7e55955600c477ea6b29412c30c0e0e95d570c007b73dd659118cfc00cf7265720cab92a504a73b984fd66fe25dc612afb0bd2fb54a5733c711db6c8733f1d6a10990036dd268887b5f6155ce50555356411e8731e4aaecb0c7abd8749d630648125d3338f3b1e8c36e2de49aad8dbae3a1cbc22e232c9acf5796a8112cbfe58c28c991b1357fac))) else (if i < 20 then (if i < 18 then 0x3d7b85f825aa5b6f76f28ff4ac0ab9acc5780965076f0e89aad7b673a06ac4174ffffcb476c9e78113f2390f5815461bc07b77038df26d057f6a1cc876c7c2a40a9b31e509d04e77d3fcc25ac3052da730154284eef95340386b1ee5ff35fe36d884f6a1f30284f3d4721427d3010d918ab715af691d266fd11bbb3f127c9034a4a386f0e8c4fe7816e71180cb28bc5c1062d0405b2764cefa659ed9d93b8fca8c30ecb4a29ce7f2e4c2d30f1ab435b8b4a32a77971a72c446d3eaf6e8fe7989b06049b39979868374 else (if i < 19 then 0x2071d00cdd059ac0cc25920cf28edcb4417716a72fb6dd2d53116395be9f09040f8b01dbf11ab01202394aaa4351135826c53ca9d385d742587ec261340fa4ad40feb2840e240c4bfcd12fbd6af7e8b3ab38550929f9d2b8760f890764f95d18ac64cf52978c0ec462c27bd586eb7e31c39217e55ad56fabecc907e007af747d2d3543f111ee5ad3759b7c3bf6087118dd708f19f7ef196fce91aca9d4e4c8ace2d7fae9b6cd4651cfc1ba39694b69bfed703d043728d6dbe4dfefb13950f73d864b066a63add6c38b else 0x34d7d3068434d385600b6c90a35fc8a7ffd60d071d54191cc80a7229cab58c1089334e80bee0aaebb3202c6c3a9c2c27418f347c0e4ca0b1bb14d66643e8d51c72d68ca159a110aa5ad68118c65484e9220ab45b2557097bbc5b2a21268b4381c93078e9050e5aa35dc923b5304b04219d9c1fb37934750d852d8951ec909a8434cbd36592b3eec9f60c92ec1cb38076ea0d0f3cb7467a4cb36cd7535bad024b5e2485835ee907d27b6b4a459c85d3a7218fa9fea51895f1ef3cb991d86ef95576893f6cd14135cec2)) else (if i < 21 then 0x393e9d78fecdeb28f4801ba16ad6309b597a71da3772205085a063ab792a0eeeb051b0e4cf6ba4005ab956af76945d3bfc0ac2d8ff9e9e5eee7b2392a3cd59950e853a4fb5f8d6cc8a594f2bcb299eff6152f4fd6ef13de5b6c8cd3a79448c0b89c6434ebbd0ac2f9ee2a49b676ab05cf4947e883650149cbfd685939effaec1e68c42db2e06f44afc33a0fd33088d367e751fab425c9a32aa4229aa985373ce0b574cc3233950b97dd4795c50cfab6fbea4d519c02bec7f1b721b777a331862911ff7132c328870b2 else (if i < 22 then 0x37fd0b2035421ead731a8247d625585b42bcc27a7b0dc8c4a679253e1a6c910110fb04f0206e7991dd16f7f2084c5fa84c947cf9112aeec69e8a6160cf91d7bec8dd26dee2d6e4574fc9a31fb68f13ef514b01a4e319191c39ca0c6b9368108ae4ddde3308982313f6b81faebea39deaa9f95b2f8bb061f01c3f2e4105054d583a5e172b7f7960691e261b6220ad37b1a1c56c284e522853575f86c7ff267cc566ccba7cd3fbaffc2fe6cfad55dcfd913cd98ebed912d2d5be6a06a5739f92e1e7926a1d0c19a871da else 0x41b54542285eb71eac1fba25d9de9f1b6869761ea399242a77755b2b01e1479a1329e6571752b2596f49a8792c893e13e56e780baf013a26eac2c3c5b421ad18cb595ea2c9d9f3077fda9c0a2c0413f8fb961ff8aed5ae940435b74f378c5e0c841d9217184d7bff9b4186b86ee6e8743535dd8b82be237464d6203b403a5dd429ab4ce457a7e411257159ac2f7c66d9a5300f4563ba47dc9aea29819f55232f85d397bada08b527e11cdd15c54bdd3f5dff7519e9fa50c2f85e81cc3b6950603e0485b69894cf9037)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok1 : tested cfg 23 offset 1 values r1 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r2 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x2e75dda8fdd9fdc857d972baa2562573b14514b0c9efe9262edfdd3b19c10a312180ade90934023c6a96261a73763115bbc4e779ce8e98c82c55b39cb66f71902eb0e298881cbdbc021adad48bb60ede3588897b69582e351f66410790a9be16a7ee30f0486f8c99f7b3dba95b0c96b8b3b3d7479cbf66accef81465102a0a28d72411cfae3919fcbf5a37283bdb7762e63c113f3f0b4e6a487fe0ae56057cfb8c5ecc334bf00dc99b7820b219df238b50cb2a8935843727121c5bbc4c06c925de7fddace4c17cb74a else 0x306ec95be81fdb4d2ec51f9a3160c620209e47a28fa56c12fdd55afa3c9839d8ce5a3ce6e3906adbf42af4c8b68eace35cfc0748c8723496150425972edd1378a74af651af6cd33660c83a0f009b80d7fe292b39cceb9d13e0a2852305f75d5e5b7169f36f9025ac6b439ef2b5ce5828a56af2a8b67aab2d1b983a02694eba22b11d962a08508d3f83e11f845a06d834b457ce12274d4d30f78ac962b50efff5c7b383d9c195754682e6f21a49046f57573965764322777186115ef41ffc3b9f69db5f1cef159d8dd2) else (if i < 3 then 0x35ba9b100f3f64be9d4965251b0740b3e4bede5daaef84a4930653f6488036392192c8026ce7310f7aa1fb36e9cd075fc61dad3c41ce18185dd4ea82994a70445c25cf258f62b1faa8409216783bef58213e5f5274169328034d0464fa6ea83e7bc72114ee1aa08b3733a4a60057e7ba9c9bdedbfdf9e5d6da7777ca7f25731f0816cfedf2b04acd6f68b364fb12fe724ec560a1479353a653bebf73a059148dd22b9dcb4c263b316089c7275ba8524f2088344a7615adf3d55da646214f8cc7417226b96251aadb4a else (if i < 4 then 0x28f2a0212f77dccc1ae4757361158e9c8cc59356bbb87d127124f886c2e7ff480ddd4a6593e6ed387d89e648a144cb2e84441192f6bc39e25ffc64dfbac7d6e1e8722d54c9760073457976798dd29224ec57de9f673e38192b4ac0128943e2e8994f9311aee83cc54d253b89fe094fc8eb080ae7501a053dec934b3125c12b183958f58cba7919ca40e1615ededc6ad97cb4ffd476a45979c43843557fc19ee09cc6118468cb308a560fd71b88d339848013f4cfbdb4f023c1c5c2f0ec98b5334e404b6808ef6d6d5d else 0x3b87e293510234b647f52cd7ed44fa39e3eb18614e6b1091bfecc928b344f791a5d8c4058c395f2eab5ea257580e7404a8acd768cc08597099ef409ba3bfa765b88a4e0232269f7498397caf0a65544f507e35bf74b0afc83d66cd15555ab987bf227b88725f0e1a02dd44c5c2d868c7906997734e743f91df9851b4981cf2e2288610b224c35212c2945c346e9295cdf9e11dcfdf85c57eb2064393cde98c52088eef6cb05520055c6b9c3d616111381ee7d9d3dbe3abb74ecf02b8f9ea04e11f850ad23215dc2a86))) else (if i < 8 then (if i < 6 then 0x2a10f42991cc552fde8706f574710d983c12e2bfed6f9de5b7127a6d8700b7ae555968ccbbe5a33f45857bce18d83823799d6c900d9ec14449abaf72098df843091cac4ee390e660b129dcf651918451eb6ed8f3de9de2d286ed0ae9abc14cff3f5aa5ace635e39f29439cb85efaa1e6f7ac55c0dfc9169fe98b70c3d63d05e97f9a8359314cc4ed0fc99d648739bd2888f682b022ca4f5ca652e0762f1ac786d7bb54d8ca10b2ae1bcfd0fc1a810b06f67714464d306ffa38116fbcb2532c243a7a06594af6e4fde3 else (if i < 7 then 0x2603f4f34e50a689c6337e6d0a467782a697bb80cd5d40453c16d65048b46891ec32157b25d9f3c6e46dde389f718faadca59881850fc3031f639f51c1fe3616375119807bc57c4b95df0b798258947a07852ca7a8009b15a0431166da7ea8f05025b02826d68d6306d6e0af8739b6fe87de94aad0aba803edc19d1ded1b4510c20e64019faed17cbc322702156e2d75d7abc38160b3a20cc76cc0bb84629a402b0cc3f818a06e8fe592730e1a8e5660393c76bbf47ba080a587c6cd9ee686dbf9f7d903d0c5519138 else 0x2c66b78b36c85a43189d1885f8e285eb9a4e9b411020abb2d7af6469c13f01c78039c4f2b85bd5b960f40b3d7539048d4c337f02720265c1f8efe6d7a49c563a11c306d8854c17711dc604b939a3f5771faaa35f34ead74c4271ee731ed30eb85c9855b2a39815ec3f49c824b022475f2150c8430dfbeff165e02d7d1482bec55c6db462b855a6d87e0cb929066d87749544b20bbd309f58a590795defea1ff4f22901c8cb01c0c8394460f06f0bbd6747425cf7f35fb793b04337c986be3e020eb2090aced558031c)) else (if i < 9 then 0x31a5b81a5b146002fd0a3a444a7c9c9efa85669fa71f65b957d75b0b4ee904244b5160560908611c7c2833357bbc968ae7b91acdc769f118b5e034d9adc93d4104a16a9d21de75d758b8ed4d13a6559ceea4c5f1d65cbe8793ca44f040693f864fb545340c866cb85f7e278d6cf61c39cf12640f8d83cee54b87c24b9415a1cd1fb06337ed0cb990f5c09ed1d7dec5a158d23ddd4ffc388b67eff58bc4f34b2f52f07b9a3b895f35bf7a7f0cb16d2f5f9ea8e1111650ad3b37f9b18fcbc5b83504aea38ce6c1dbcd19 else (if i < 10 then 0x23fe5ddb7444f4296607e1e511be52fa2521dd9bdfc90d64d3a0126e93ebabb84e77cf098566b3bd8bd59930286f7eb54095865f2de18145df1aafa3d0c17b6be60649dd1eec04fbf01622befd53a4e8eaf4d98ae6a194ed4348ee6828c42832d9b49e7e11d7a6772e719d90e423d11ce96fcb5719c027cdf9ce235f5b6b5cebed7fe80b08aa766f1e6db89787153fc77526ecda4b6abd6b112450aa0810ffe4c4d41955176e9a4937923356e8d69f7f777241a951fabaa3641242bcf79df06b4ded90d693b7c2ddad else 0x2dc63b6fc10fd3635c388f8b6683bcbcf47e97465b9f7c17012f4dbbcc8eb07be54a13cf03bbcf05372805317bdbaf683793e06468e7ad3880ea46920ac0fa9c2f1aadb178686d939fc8ae4682d29a135de907f43c6723c67e0864cde5d89b2e2dfe17d792fbd1a8699e68151072504fc97ca7e4fafe12a6320803b0facd413037b08a31859548ed7678b773c6e1dd803ddbd1a11b1b74d479bd6dbec40d786ce07255792a088baf54321aeeafa19775082b36078bb265d80eef316106bc8299ae6e980d99d005f1ef)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x38300c810e48a5a1a713a0e9910b6658ed8e6259dbf453d98725629bc178ba2ba10d98d082a394069c3f96399ceae7ee1c758b1def8be50242e578c4d76e5df63d98d9187d40b8ca29d9460f8da1ac513884aa37e42192150e40c59a66427d166f30e522f4f0a0bc73ce0f9807885b3a398c087251a8102e92e064b8b6d26252421176f54e5919a56619648ae671a63639761d0472b2b91e0daae407fd2e8fdaed5ebbbb878e37a9e32960486985c3751782073e1acd0c6cf20afd56b6bb153e51d149bce60afb0657 else (if i < 13 then 0x27f0ad9af78c28a2f285d3c583670ca22f2018ace8cd284ee1225968fa3c46bf2245e7204b93c770744d3696c502f9ed12d78418a7f2aae00ec7df5f0b4fbefb57fb2598796d3fe7742da8e6e2f6622b02cefceef2a946a7b0ed7ee59e89565f229b96e0939d8032c4511ae888294d777fb5f2dcb0ee0d6b83582b22c646550aa1b57975dde3ce3c890d2077b4a85870391c8d674797f04fcf1ffca024ee50c98bc2d0cd78153ed0fc922d6f0d0d5a5b653ac15169153a2a646b00cf91bbb5f36993497ede0ab67c1e else 0x25c67d5a7fcdb4877cd72b254a179d403429f68dbaf23787c879ecf7ae32592eb9f9f5192a5e8e52ba695d3e55d758e88e6b8906a57103d2347454c48822f64580e5d5bd3eee040998a2b974ec09dc7ae01c239bbdd1619b79104255758329cffcce94645a8218180f9607937fd000dea25df578f3db1f776a620de615c13105e81be2cf48592630a020577b727ee3c525e4764fe8ab4f217af26a70250272b65dcf8d5d1619688fd3700583b7f1b0d3041c86afd26cd87ae87a91ac3c58be27231c456b3dcd064193)) else (if i < 15 then 0x385ebbe386314f074ea160e5c53a67acd91632e6198b787ed50961ce7f0d6aab7aed8675cae7c67459e2aa7384ac09290ef9a28ea30ae8bd536a500cc656f27a1b141086a337696648f8afa972d273c76b049bdb5ce9eb05f9878c9d41a4758d3a4c4e59550d6106ba21312f0dce2d27c925014ac158ac28debf40ae650de8a7b3873175a9fc3783926d04ddaef3d4c0554d8e0b23ae12221fe125f11e7bb0105bd4d1cdb317173f92f88613b4f350d615cb1c9c7f846d4ace78a2aaa395a1d1a1f4f6af85f5cede06 else (if i < 16 then 0x3c7408f0500bd0b0636fd13464a4e0ea96a3616e529411914aafc79eaddc6f4f0cf869cedcce4269605491d45333030d427547b4b57b95377c9ef30050e1b98903334cdaab8cc57b0e87ff51b0db98822ee982bec9ae23574566b44be39b61a651c23d4cfff3eea53d8c5861ba38b5fa73534ff7ea14b79749aaf7650606bc135b375304b16a20cde60952939a1eca016a68e0d984e0e5cd42c407513b43e3eaefc4b72414a47313227ea26a0105a6a9d25c3ebc1d2f16d677e95021723e01a680305baa7baae270a3 else 0x28231f70e73289c5f2be224e3dfb1bd06a04a6ad72d3a15e5ae3e4985d902f609efdccfae51e9c964c663aa84a34e4fd670a34635b2605c2c7ca10fa8c37319c74426a546d563471e47b1a07ed310e9e3050b97a2faaf6375b6571f5e1e269e426e73746af4788b643ef6bf7c84ee64c6cdcbaf6d008c1f92536b937fc021bd2a7124492c0e4cbefdeb82e2cbb749cd936c68f45788f320a84fed97fc840213cd20d9b566f3d4c151beda2fe333cdc197bae697909e98f92fbb9a3adae45e5b42cd23fae05a414db19))) else (if i < 20 then (if i < 18 then 0x27031c400cac77f8c27169f7d99385088af988f5ebb2d9f61f9f7929f905d8a49d8ea3ee916ece585e800ed0a085d43fe01323e288650b9a2474ea0e9efef6fd2663962fd942f48df4b8527cb7917e221d2a2f76647ba75b82254b143dc396c0d288541d11e654ce9c330238620346f48cc602ac0e99cf1d9932a583d9b09c9cc9826c5260f6911c2a98fbf496b88f2b24658aead5f409f1a3286c33eb797b78522b1a107e3b12580e0960297cba954d0af58d83b8df0d7591ef194d406d30e27290edf3e501ba7e11 else (if i < 19 then 0x24600f9171a81f1d497326aeae4c81a4d6be8de6e18f275d49f5067f42f02cf89ff38feb94d6a86beddc983fee7b09e544398dcfb34dd810baf3d069522c3eec8ac427d40e3fa3b21f1d5a1ef58b999a2c41e6c833a0952df7ad395c1bcc30ce5ab558e60303eeb44944b4d8374672c179bfe4529a0a3d2e85010e9abd4a8dfd5159d39f89c766b7ea9a6848f879127f10a07377f599295b2ff5e372ff3793f319677d03edf2299f893a36f73b79590402bb7ac2c017b7471f3c2af97dc3fbd9255e7062adfe5df020 else 0x2c2993c4741b701182b5bc499023e8eff3f19c1bbf046aee54d14ecbc2a6a47b73f53f69f0ac70b459ecad1111b4818fb020943729a71e61e40d750810dc26fb5e3fe689c6be77b7dbf648d55934eac0629d6fab4e75d0565798e08e4facc1086161b615aeb06a9f0448aab4fe210e675e284636c5d79e9670f3b565f91d15b2397ae5bce9e7dcde64ff212b4461822cd13e5b96c8277e7dbdb334c6b350ba6bedb71134871c8b9192a23a7b9d813ce5017ab948667a3a00aa0e0f6cd9fc9321f2fe9984fbb617ac14)) else (if i < 21 then 0x32d279e5ec39983799451e6c8c8e6e5dfb9e991dd8cf6703e63963c2d6e70d0fe0952c19516b76aab5e5e4f2cad6ce8b0695bacfd56177a18da9e6d3139d98e5ffe5a698512cd486dd36374921d5eb145591b29e607eb0e5f9140989b69549ef909211ac1543047f2b53700329a00602fe3c77a7b3d9e51760a7682a21cdcf63c868c37b2058bdaae08d061c84a8aba783ac4a677b24e4b382f5564e9ef0fc462ba80e171f9a4a7f1c5bd72178b43fb502807391874639a823e7cb8e84f47e917a14d8316722e3a3f1 else (if i < 22 then 0x34dc725a5808c74fc0be92aa4425de4c47da225c85fc7d9ac90adb0c423dbff4c49d0bd5aa7c515766639db815f2a73a0ce20b6f3554fc287c216ddb8a410d5990453b42b2e0c83883fe77b83bdf573864076777de843db8a720a26a1deb7b1d30a9dd06c73060c3517b7afe045785e78cf7c271566b5224ab895861d3f8d75d01ad52dbf6f025fd8b1acb1e0f291b2fc585b571e6758b7538ed2aeeb946a4b8e0d49b9ee6fecadbca74a38cfe62841a91a59974b25b6da0b6058983bb1cd331b71fe1b181ddcc3f1a else 0x2868a52ebd478d9cda25783a7e96115bd43daa3ae61e4b7ed2ecde285de819821d3c1c843a13af8bb894917c5a2e776c2b770944add830781fcedf4a9fd29fb9a17ad486c7cf4f838414f0dc2a9f246015558426c6dbb6f4345df3619e59d22c417b4701fa4e1e175d5793421d5ec030e0cbce74aa7c6d417138daaca6ee1fd94f6752ae4e85618a42bf650fb733e8ae665a9b754ba2957e98979bc58726a685577a93d6864e992d6ea310306cb49e9adf481794f465468d15a88bacfc2bb178f150716835f6f5d077)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok2 : tested cfg 23 offset 2 values r2 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r3 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3d0b5caa8a35ae59dab6caf0a14eb3100632c9c2d42fdd0255ab3f06188345e0473d7b8dce65dc46d8604c6416b38761535c0d002c5a1b5c19e9f158873486c12ac09a1ab07903dea40c52b3f68c68ecd35f7df21e4d97f20e21cfa6c286e7f2486ca660aa9065812b90871f7fb0c82ba05d4faa58008908a7c5643f623fd377b55968fe0b34f681819bad0013027c54629b32e06f2db3dc67ea8e7bd3716380f7131dd854941f1fcdca2e3d81b7ffb041b5061bb8946a650c75ab82c8d0966be2eae1db9829358fe4 else 0x2cdb6c8fe24f35f981c90b858c55d774d87ea7f10559571d10f05aaca44aa41a149812990c8b548520f34593835d67373c4aa9861a2330aff45ea0610becbbc7ea22d8595d52ba95bd4bf31a0cf43ca1fd3abe320335d5669a92ed424ea9171140dce9aee4bc5ce04323be751a00f7d77f7cdb002f1a4f56fafa45673ed1a3cd4739a3678bdd3109194b61aeafaebb665e96800310dca534777001b5913070557868c974381f0471142e3b61d4590e27f17e6baca568e69cfabb6ec1f1fe9ddef785061114182e6fd5) else (if i < 3 then 0x3fcc09d5b6702cd9a8a8cb163bd772c474eacb9ab36059b86d7970a9a4cdd65da1b875a8e15c4502bc01dc7c6265c1cf476c02b376be1e471f504863c3e28dbdc64c8229829166bcffad2f37a44ac26229f2982dc65627dcdc330d2ce42094ea63043e7389efdfdc91173099cf0f592a688ee4e627b90cebdc6fc5f2b03d42c1da9cb4f73068e82ffdcb931336b1444ea7ed26bb60e775b23f31b446eeab9a3986365df495ad24f6e0b7d2b741640363e9ea7e5b32184e49900538926c2d0bc0ab9b1e2c4ac21ca996 else (if i < 4 then 0x3a04799e69ba65bb0d7bed2dc89a023b588194d86038d607e98c7bd9959cd4b0854caaffafefc8eb3872c98e3be2de478ca6862f30ce74e94e5a42911f5bb89516e6e4a5cb85d31947637f239e041a20287e3f8d3472a1f4bf45cbde941678bb14a9f2cede526d9408761b786c9993cf37e1915e8affb571c9991008279109153e1449eb2ab467a5c05b1fb660fb210ac3c3de8cf200e06afa4d0bf7b6895b3b3bde0ca371a757cf6ba7081aa09125cbc8b4f030b90c401863b949e0123741023afaec8db419e720d3 else 0x326984238aa24ac93de3c518e86fcaad0a8f1c58d4cd62ccf2582b2416110d0aebc20b7d3619f6cc9456d2bd7faa78e2180202079d883e73d4dff5b60876ed5c63f449b005c4b7f90a668d6a41922b842ca644130dc8e7042bcacf7cbc5be1e2a2075f16975a6a94f920ed806c1cf69c653bdbaff2710d782148b72188d831ea53b1a3e8e3392b5741c55bf72a117be65a9ea4810c2155f19d2f69dd394466d2573efd132162e5fb34ec72be7ba257bacd93f00fd8c6292a680341ca4f93c81cfc64746534039eea1b))) else (if i < 8 then (if i < 6 then 0x33780291758f3c6a8c088d842e528dc6866cd59a9e2e71effcb9213df290c2474b12eca59347a3bb2e6714b87ea16142fb610aa733282d5ff7264be6f42812b0b4ce58ac010390226fc2508efe0501beaf649393f88861da044944873f1a15625b2a0a9260a46abcffc6b74e47e3d2a7b2dfd87ef4582dee9bd43e809bdee4c1dca01e0bb09282bbdf26f7a083dc994711f8133f27db6ace2ff3fa100d52d0c4ddc698148870864cb38ebf0b7935ec5711c1bf46e2727f70ab96096fb1d9f29a34dd8f00bbba267d79 else (if i < 7 then 0x3d94c2419a3bcecfa97309fc48dd1d76de5c59ea24b7694c90dfda854af80556708666915b5f519c74d0a0ce792b896abcf33cb2127df7a9ab1ce6de298c28325e7c84ac776da5d23cd6e1d470627ed16013ddfe16bd78b0409e838a883775659c5da592957c26cb1224febbc7a00548d6650eafd6fef73ed6f873482153a2bc6246d5b15818214357f4347206232879e62b1640ab7f4ebb404dd7a498b4ac0a473f41fa29e2f953bdecccf7ad737afbde454f7536b49a3da902ea6cc1e7d7fa1f5ac4b51960d00db6 else 0x3a9854da5582b53622369cdf51791062abbe3e131b19a15dec61b854c53ab3dca0358483e9c6b8a2ec8900ea2326bd1ba981493c5a1c1e16beb48f196eca2f63155dfada667caf5b7a1a2907d3728d3626a19b02cade8c8e10603b8529cb9c7041cffcb2fdea61ff3439d51baa208603d7ef49bf451794f7f5f2bf97b498a7d0ef5f8c55fbf67d289fa876c67d4702862b86f0537903bd1ecc54adb32d2914cc2aa736059e1f40e4d9f56f938dc1813acabd76ff7ed747266c28e291bd739343d13b6620bc71d519b9)) else (if i < 9 then 0x2165613613bd55a5bd16495de799a582531a0f00e72a79a3db7cec0e78f82d70f2738d403ca8ad3c06afaaad55670c2f1ff47ca9f89f30285ec6462cac20b8b84a54f0fa0a14f02dd783d07ba716604001732ab871fefde1cc556c26accb20d9e895e8910e5985bf575584e20ea2ff83585308a1597624d308029612098827e0551d40836fc207911ab21f9a168172d2ae6482ed2a84c6c12754280016c5f00f029d3d2ecaa6bec8eb65892b5b7550f2e93132d302c96de39d4e1d3bdb7561f9cb294510f3d6f75b89 else (if i < 10 then 0x2663d1cf234938abcd43fb124e0db0bcf9023c273289e2086a2a05710bdd67b91c9a0e4b6221ba1a80fcc80fd7a6e4b64ffed2a16d9d5e351c0e64d7a8ebb57fdfbde742632a06cb1493383a4a3083640194fecb657800473dce14bc73c6845b8c01c8997d58ba1b12195a52cb3fb0ef594726cbb44996a9b56ad04b8c509f66b5c58946c994ba42db4885ee05e84cd5847bace0498b0db1ee52c706969af6f6f1684c325b3ad173377572a657e2a57cfe1654ffbebc2d67a8e0e17667ff669642bb3073ea99cd21e1 else 0x3f6507b8140c686612d17132f1e665f5c90d69c782c9cb8c69459e5e907dffc075671d56246fa06a5382bf4927113fbd611917dc02314ffadf37e6203d68c0aaa7e948268916928f188c961cdf540305516ebe6e87dc2f967d68eb90f78d883b0a588c5cc49aa0824d97ec15db7eb8cf3413cd5041b2da87769f3242bb2a065dcd2c1811ca9ef25d1a66b9054ab0f08fca775abc040cc1aa7a4f40891ca64dad36cd8c450451403aa35f41bbdd9cfdc14dbc10db2645f38b2739a5e08aee2a10279458f9e951d48eb1)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2fe1c61c9aa50ee2968eaec7371ed5d342af65e9858b872fe45f1c4c081648f2853d7aaf47c54a1dc9634fb8f1a5c928dc05fe77a24dfbec6b80a7c15a3e95326c5697e0c1d111e2ed684e0c255da66d0d0410aa0612e2eb5b0469a772fbb57615583aeaa014d776de41ca22dbee4bdebdd781c8e66ace014f5f1f88ded063ea774bd5ed998dd775dde41f9ead1457392b3f348451f36706e03222b2ad5adc36346e1b872af14159e99d42ba941c80f8da40ad6ab0bdea81ad14faa1f41322a04453ce38c77508fc4b else (if i < 13 then 0x456c34d51dbbd42d56c1fd4423a142ee32e79a1e259e84f55fba39e27509b0128fae20e5721ac0d2b761afc41854e6458cbb2713d11ecf0ff35ba2a5189b7dad3c3c1fa6aaea9b29727cbf062b45e5a64aa39998df719b961586887611615cdfec6eefef785150add904ae12976f6337cad1aa815d7aa44426382135ce462c710069673a8b348fcfab7a2a6d72a79026ad7902ef6c0b7865bbfb23a76b42bc798823d5650eb052d419743432ba1128a63f194b307c0a82aa7a772fb06549feda876d128bebcfaf4390 else 0x3ce4fd30add15fba8c1bb4e00c822c03eeb83cc92762d045c85d14b48fc040944bb97fa26271e3b41870c6eec536588638d9b9605e5c1b6b4314c8627d600c773f8ca1b12a34ae30cd247442f18f8bc5d92cddd2552487aa027b83c320df6347720c18fb43505415c7df6fc0c302ad70800ed5324906661252f3af3578f7491890c6f280810b2409c1a5ce0e8f63c80677087250614630e70cacc7c5823f5a5216d618de37970ae10d4c1a55b81cc9e3ce7fbf440b646557f50b82626c4b078769a5a6643c62a0a735)) else (if i < 15 then 0x2b4768d55f2b73ed46584d5d9856aa1e7abd4e5023436ce41e476bae8274247e88f625abcdbb515c981d3d51a62a4879866433ec6386506beac2ea8bd3abf5d00c91b4027a1e03a22473b26ba82572955e05b4aa0fd77c3e278030c01f766d10574a713bc95380c1df26cd428ba9a5ad156882a010d1e97155edcdfb7728545fbc8c54ea17201ad665486c90ccc97be981a51940372c8b32c135a7a6d2a7262e1b6a4622f0f1454d3cb8cf6af3a356bbf8a3155b05c8d481d3bbaad47f52ac3d2efbcabb8291922c3e else (if i < 16 then 0x247e18e5cd77968ee8fb5ac8527835261875d9551311e7347f3c90e5147d1a6a51c8bd5763ebc4226da0c86667756cc4c287064cf3d45e003ad39464666f02e485568c38d0cd4c377ad7c773b0c7e495980c3959499fe3fb7e888029e246d7144cb3a538eb79ca78a72df139830df18b0d681140f17e4ad91e7e85e123511bf7547b9eb8352a3f43aa13cf64c526905f9616ae58d81235f11ce75dad5617684f19c8e6bc46e69c368cac2f4b02098d9814fc820fd63a8d1315367136861cff9e3f70319062b2e1bd98 else 0x3ca369d26bcf43edc2b83b0ecf583821e1a1a41cabb87162e21d330f1492f3d2b53bf70b432d10be7e7b22c12d296f8d18340df7b411044ee5787a4e2808e68d7aa1275fca28fc097c7444b4b140a230251d6da259329146885bba2c64a7e20c3048d6553df477869fe2f1b56c8691d700fd40a04f5775ae118647045ee6f8d8c9e67b9111f687ebdf4091c45e9694701398a1a5ada1f76e10885885b0703d8dacc1d4f93ed458eaf84a20d0acbc4b5ebe85a4023d8c95928d45f16042d065ef667661356d8ccab255))) else (if i < 20 then (if i < 18 then 0x39b5b4ef05f978b3c83abd43514e4ea415cc8d8b404394330df87f16165f26ab6023ee08f351e1c97cbe04029fceb7a2fdb30a655bc4e6427308cb21b3ea1ad2fcee85377a46cb32de76d7501d0b6c668f5c826f1f210d73211a7595185976593533623a808d134290122b30850f9364ded989b6168361539105eb38bd8c846b889025fcc0dbd11bc6b868ca918ccd7ddac6bca3fbbe55951a12f431b3ac8b37180bf69f5d449a591aa93a09921c4a5c185282bed488931feb045e27537c76dfa934737b95aa37fc72 else (if i < 19 then 0x31eb6a12abdae5350a19884720afee18a57c47f11b76e4b2e01df6e14935d8497c8dc1b88b7832baeef30061150ded4e1e7c32eca542bbe5e84bf9372320cf6bc2132aec9605b57f95ef9deb08ab84a2c4893733bca224b17595a3cf8df8f0794ab0f1732c87d4e7d09d87f64649f018119dc05ec92a6fc70a0e0a059979eca82102a3d508deaea21a3e56246fd0879f7bcecab51b64a1190d916a6fb9310d0873a18dd780a07a63d317fb3eeb1d37ea433e4802726ad8bbbd3a9278fd3d1f88f0eade10f0ad91cc1b else 0x2e24b25907d75c2ecff9085cb1d96917fdb41412131b58576d00a8c1ee4cc67ccc6496c697b479aad3a1e522a49af37dc30e8dadee0be6ce5f6c1fb2efb17d5b859ba25207b3b4977539da5390a5fa16f1bce2e9423a3787f89f325c2cbd0ec25a8406cd0cbb9615afbbd2eeca901e49d19b42930f50d0b7d67c166364c00a3b9239777e26598c0e8922f2ac4d85b595cd89a785e7477fcd4ba0d3613a3913bc02a1c0118351d57665c6836ab1bf9f53d0b59c8c5687e4e685a092ef885bf89515c485b79636fca79d)) else (if i < 21 then 0x2f34b9bc59b9cb6354dde37976e3f86fd8a21aeefd670c5f97ab18079ca7ddb242e3f22d3db783a33e9e0390f25f4e23f0d3fa8564c8e99ab2d6644830083606ab0f5092622b940899475ff9ceb864a39311f7a0d3080e70f01d821143262f095d9269a9b6e28e9578e8e47ba9fc4827064d39aaa4dfe95745416d240caef48bd6db28cd6071cfe829e9b22ecb1e5e9a363adf9e170cc1aded4e9c1ed7fc281f413201276e8fe7461f1bc6f45090ebebf9f5529baf6c66fcac13fb9e6440452af5b4baa7bb6aec1a35 else (if i < 22 then 0x1f4fde344bba237275a56998a8cb0a2d6a139bad559785e85e2909668af198b5aa104bc0dc0d5708fc39a41aec4772c9f6643673659a5eb1785f0b48d99a6bfb4f5aa62905af840928a9025d0c3a63f4d9dacbd412eda7df5e1ca10f2f31d68f29d9b2585d947e79c87f84ac24ad4997b77c79ec771bc479d2e1bc2f41ad994096013bf0fa609d7b7492c8d351c075e6474c5e0cb45cee289b2f6fe9f8fd45a7c57c742994267e489093b83f541dbb1d43b9b3028c2510a7994156f19adea5a9b1f41f4b2819f2d0d4 else 0x20b86fc7973afb0176d9a4c7310cc7885c0c88724170e27fc4da7e410a79ebffa780ebf0e7442045743e1dca73ca0a4444f045a4b736c95bc891d87d90050d635d3bedeae841a9d4b7cd9a9c6758c1bb46f33d5ee8469ca8c6ce13b35d5814e694d1c82b2983ebaa9ece8f13c899bc7b6804b30373ffc7b9f854ad546a84b06a84a2c6bae927822274a66e8131d94261ae19b44893c071e94caf875bfccb0a419d0dda9b2840885e253459e68b54703f8c4524829880c8fa48a861d5f664df171b57cf57a800b96181)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok3 : tested cfg 23 offset 3 values r3 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r4 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3ac08b3ffc271bf80548446c281cc884d578daa2b1b27d2a55edbe1ea34addc6f80b0f2fcb2bddf0d9888bdeec6dbe7ef59018258e796d3cb2c7d3f7b7974c4ead5c0fa2e327316277f2f7eaa794258662c4d1ded249eb2e3ca096f0ee283e52b729bb5696193d946d826a5e3fa105e99667292c582afc3fea39fa29e692e0c923f37bfa9265aa5a0a94ca0911e6d4757a919527579eee4ed6edd428bb186a11aaf80d851fe62b011554f05984dc87f51255c1e995a83c7713759deec295488dfd143adf73f006b532 else 0x282c4272fd6d4b4814f37c4722245939e2d7c953480f909366db2560d0f7f711b3c27825f2f4ea4b2ef8a7518dfbae8961d5891417a8d787425bfc3b97e88b90cf059ca240113b98077a8d24ec17b45d528b1cdf6d8d00de3bf72d9582e7494a2d72adc96527983f52acbc0b9b1170f30fe05ebc7d4d6877323c0a81b2e1c55ed29a34dc71a5dfa8ebfdc8cabd72784922fea0eff6a8fed703572f9e315256b12d0c67dc844b8740c19ae3f0a825bb914533f0c10a045801a0758ca55d10786b5c3656bf47f431811a) else (if i < 3 then 0x371bd0bf4ebbab17a6268c10c8c2302c3a7a007591c910349558763334040e890f02076d584aa89a76290328da9b5813819a554552262a2b6bd0a0ed24fe5cdec12b2b9a55d80d2d13ddcf344d1a395e38b8af0c647ea608fb8dfbbdcd37bfa25cced89757fc81536f29ca0db2125e76a661e660d8f291f6a5fb8c6e7fed0694cb98a24812ca9e0c235abd076462ed9b5ed2c1ca1b8af94c61a146eca2703421de0b77c5c74597ae8540c030c49f658473bdc47e95f49425d3685319886c8106ae9f2f7847832f7032 else (if i < 4 then 0x33417119b529c4779fc3eacd38a5b21d5788eb7bd584b3665edb70007fcafa44637ea0a23e6f992705d0bf4cffec4981468685c43fd5f4808d9845ed7b4f597aeee7ac65fc173276ab15f5e23bee561aa906b0c132ed88b0de577b5f45f6b6157360a4c2d9694cbf025d5d7ff9b0d9a538e073a1969fcae589cb2e96515d94a9993c380ebab2c3d662832530786df89ca48d467416c1341725f352181a541082f252fc978415925c8e1240c25e415898c0fb5ae71a83f276d0b987dea5e048c838a36cfb5192dd4840 else 0x3f142395845893895d8225c68be076e907aed2c98bc862bbaab2f2a1c987dbefe7a260c361f079b41fa00907361f0844d3d267a2771ba41ff7893b684cb5607b09027cc9410886d0f60dd2c55707714dd53dcce2301a13aca223ae373350512cba1d157be4f880b3072bbf470658d44c06c9aa614823869cc8c0adeb49a7777b4d4295a933e1308cacfb76bb6c69ffa6ec53eb73109dbfba72f6fd6bf00b0ac9541f8bbd3577df8411014b68b54c26f502ec62b4162c6dbf2ebf6dbfd129c897620a61c02a3a8dca0b))) else (if i < 8 then (if i < 6 then 0x2c1ef4c02bdeea44647680177b20d4b0b9fb7790ab9a0f8aaeee25f1820c53cdbcb6048fe7503276f9c86632b938a674c82f09a092a14d3fad8196a857fd83efb5f3ff085d6e4053fd9cdd40dc85a76b59965b77aa0849e1c12dedaaa51b208663fd0f41c61e62107961548d21ed0939887e396deac34231beefa8c78997e962c130ebc827b32025d9cbd9a38094c724722265b5927b1444866c79cc59284d188162d2924d1057eaeddd151b9af23d9aa635bcbf05110b14092b3b995875cea32634d417d3453a5c8a else (if i < 7 then 0x38c5b3921f0db9b9ef2aecd25350a3016ef6066010df55dbe131d0cf5765cd8777dbf51e715d3c9854658a695d38683187f178a24b2442f1208de413067424ba6df36af844522e93149464e58ec90a4fa87ad0f954ce85443547f9af615479ec43ea86bccd7f2835b77ce0187c2d70f81e1fa11d1bd7b2e11fb925bbd020cbdb7f2af0a7a6fd1de8c181ae4ea86af0d15d51da0c72c144d4056bf2793b27a610dfc95fb69aae8be40bd544f2aa8b07957897012b668af0a210fb20a3c83cf0b34249eef7de99b4fce7 else 0x3cab4c434fa049cb420d12be3d4fa48d3a2dde70423a3d219503f5e9e5dc08bed1dd49d1d7aed3d7a93341c06b08716ba679ba24c7fa624c520b3717a564251319fb7aa1126dd05b9e8162a08427e0655efe3ee230a40d1138e124baafea70501bd7950ba55842d6420d0791453665d8ab049667fb7c3e86219dafce353781079039ebb1b9a4b9d803f003aca92974e752305b8bb6cd98cc4ede874a9027c8cb049ccbe0132602f25135c01abf576c2ed5fdff6621a59aeb2f3f6a5dc5988664c2b64b5ccf6332489a)) else (if i < 9 then 0x22065e213bdbfc70d6c6db13360d23c829983bda179186ff29d079431828c81aaa4977e64c10388ab826baf8be87ef33ad7bc61ff9b9f3d1c4c318507848c6aa4540f311048ad25125307af1efd9c4f03a0dc4f2505329e62aae5d871b7a05103991814f6a4d8a61cb2bdf32586153d4384e23015e8fd221a1e075bb47c14007a4f435819a10fdf29bf041a72f5462a2a898f27261698b02615fef7b445eab1b81af224734410db862dde3f071133e3071d67563ebfab86a7f011762ff58b646c59e70e549d5e99275 else (if i < 10 then 0x2b9ac7c34a054854286552c5f51d004ac226ba1c8dafb9e16db46bc4d7265246a6474dbbe772f23ef08d59a98ca699511e13bd7305063556bcce734be7edcd5b488973e975d94289481300b38cef95c8455b64210a042af670bf2f81bb6dedf04819d74bc012a56fe3729a7ff591c9ccbacc6794f29ad21b11a1e91c16a472e11f1e8b6ff5fc79b76634dcb1e2c21e4b754db6a838ae68cf9b3fb14387825cc856755b508847abea1f94b9c365387433e5e7e281aa83dce58b8d9469e5526f278ab9003e77221a65b6 else 0x346566bdc0f884337bdb9f67e99ace7d67fb148cf12221c21806d6e1d319a3f0cfa1caec190deaed62e9e2098d482750050cbbb2e652465d2e99fa4dd0d3dc71a80adf0348bc9f0ee222ed958b0de869d9f2a4dcbccd78bd5542512483f2de294f81acb8ba00112c917bc0097831e3e8b1eb9ec5e6c6342731f3dda6451e15bd3f7c7a85cb72fd4be70d2d7e06824259e9e497bcca1c7aedf17d3509a1211754564b5b5d10f005345f6981ee70f147a5df52cc05e20b917c4b99cbe9a8e27515d479e664dd60c783ba)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2ece89eb0f3dbcef2e393e3f8da3c48e9c09d80df5f78b8036621cdd06276c9dd4d7ea501aabf4d46c17a2316cbcf254192025f4bbc734a5e5fe51eeaf65c6bdc5b42f002694ddd40b60088e7af6f0f6663ef2c1c1ec8b078cc6e4f155fdd5ca6cefdfb74cf4b2ef6210c50a7df6c32e0722581694f48e772abadfaeac8dd2d058b569d284217b27d138d009d0942ac1d0eb2dc9efabd162f0fa84eca13264e9fc2fdd6880015cf78a0703622bb3da27a0bd7d0edc31a351e1b89660a549f5f877ee731a000fb2197a else (if i < 13 then 0x36c595f1a10e0ffded75f6f1b16f30632c8998b61a61c6fc9fccd5d7164216cfb3ca25f22fd3d0b2a2d2cc73a3f1335546a7e70f42c4ddfff3668d42e04edf1415801f58df37524e18902ba45e59136a466f9cc65d4a87129386ad5b7fef1a4faa13ca0b3df0403f541981ffd5944c2fa8393c9e93068d96493d840692a9480dc80c5c831c917ef8dd09e4d36fcd6762d7df7347c006e647923ad8d73f31e741aeb9f359c6d3ba8dcef5769bfc27f66ed60ab5222756fbf5beed31b1da9695168fe60fec14afcf0864 else 0x4011a4af454cf38c10d5ed9e0ffafd11b72cc0d130f403b09e4e15a6b7d5ea5f71bd5ede2a8361515957f62b05fd5165692a115eecd9e5d5ad8c2428a6d8096c38f45573074ad57776555c826db35cd58054c37d860d0fb715ba73f6863bfc1a9abb17e9604040afa861b388c30cb5ce64182cf28f9c204e83e9b7afd636669c2d2ee41b572d12d37fa7908ffd4badae3c96c32fea10b9b281d5cab49f406812a6cad1c1bdfc848af90872cba3c49703b583fa3a62a69e02c1fb0336cbe18a02239f626e47d51779f7)) else (if i < 15 then 0x25f2065c9bf3dcc9ba6320af5054b796f15055565f1da66093bad979f8f315524afbe4fc37f8ec77dae95a60204f50bab0d8ef213155e43cacdb97febd549789e98b86ec12bfde159408aaca9033a22462dbd73d9169764e57aa5ab287194ab9beaae478031700cf482dc31e0371eb00200895ad7f0ff541712099098d7c55e5d97911c693ed4e640e1cec9acd36c4f8c5e8c2565f426c06d1a663e1ddf8398078b26ed91e6f02cfae6accb270905ade1f5b06f1715da9e6cbc57ed59535b1322f9627b846bffd14cc else (if i < 16 then 0x2b1091aea8ce8068a02f8c5c5f9a11c5ec61212b5f74e4c530769ea96f8f2ea68e7ce8e62f8e83700dd363b10e95ef7beef6f048fc7ec5b1b1dcbd564d51ad1af31128c093309939124631826fb98362deb6b57a7506632092d5e58de9309fc10694018417511f82f8583b5996c54b90c4859f703085f710cdaa05ef593967a81a0081200ed5b919e1f2df7c143e867fca9f4ae7af04eb0fc30f345da588e4199cf8671d9946d35816bf75e5851059f779103d43cb09e6503f9d3c0d2ae9aab6953fa71428d8329e8b else 0x3e96b43c9d9712169e05e54598e3280b2873b56893205196a5cf8228cc05e55dbe1deca451cd81d4570fe152b22a2d25900fae172f1992a3265a433d2179518d9ea7020d81b861bb6c1da9c9b595dbdcd48c39d419cb7fbd6c2810948ea1eeade6684a58eacf26382b8f5a3cbb8e57713d13f6c1eb0777b7d9ab230a584d550c5e0e7ef7a92a1a916f377a9928b6111dbd2bc835ea8554b0c362dfca3c7a106ac6a33d62b9e5b9f467147b47823679b09dbfe5db74ff2677bab0a0ab24bd729996379fde94b3808876))) else (if i < 20 then (if i < 18 then 0x33745161e4433f472841d929853f399ed42e07ed4d8965c4a12dcdb54e87e8f3ac0c9da24c3057dfb6bdb32f0599609ef6f7eb90cf9b365e0ff549508616048ec38f1be586e31ce9db95748a6df8a7235cbb58263ba663d4944aafe599809e257b435b0d7b57056d5ea69eea2806bd18ecf9a784fc22eb048f0434e6ae8e3fd581a41bb631cc2a046eb32665a444c2c79bf70269c1154124b1834125eda0f1bcd4a2a1db9403e474b3d18d38efff3439fa50f529fbe0f0be5f61fc205828c0fb0229403b5c86c3b60a else (if i < 19 then 0x217379fa984f8760396dae6c9aa67dc87367599416469786b577d632ecc2679470754b0a5688e6ab338ca7a4e845fa2a92f9ae0355208b6b9ab1a0bbba5203a4c878924ed9a71a47414e951820a32e4cc040817312a8ec82efe7cb76cef49539a3613fd4a308ca2489cf7559ce51fbd605d277675f91bf36c1625779e09eff7b58ce45e5dfdebb3b083f34dc1c2f54fe9aa4e2410937d962bb453b1decbb7fec6b894f97e0df0b78b2c01cd328c04c934944ec57bf51ae95564b9a84e18a7f8e34c24398a72b11f156 else 0x23e9a438239ade897b908dd5704d7e6a1f52a73122a2cd5d884b93c9ca9207d50bcba45f9ea3eb0948652845ebb56b4b5579c20a40797c7c30ee4b5e40d2824daddd8d34d97d257bb81c0bfab3a600e276b013d22bf8fb856b75aa913e9fa7f1add07045883807cc8856f01978a0851a311a7e95ea8141b82fd49c0b9177816d16d771650d8b3b6e9d6f86c62fe5e946ef4da75adca18e35fbb479c423f348d030e35c741b488a8262758133099f1b7093bb714a00aa02e027e600559773ac60cba7d14c6f17c901ab)) else (if i < 21 then 0x2837c2bc09c0863475fa58bcb793c4f09ebc5e4574d4c7d5955966fb1bb4d5e41185e19f4e6c0aafae5855ce08cefcc0e210df42a7d6bc23a9a2368069a9eb0b0b7704e1389d9a2719aaf220af2f340b7c86c4824ed655a8c4ce5a92afb1f543aa0465adb29db1c8bb198d55db57ea6dbacfee256c5c3ca7740c43f44ba78b69c6df43ab8b15d957d7b6143f73c7ca546896cacef32089ed909c8190fd1ce7e2114138a4ca5baabc54c962485ea6ab8a8694fc4292848220500752e994307892eae08e8db51467d1ed else (if i < 22 then 0x32a6ae106016d3f3459f4ab387534f3a832065c009a853c3c24a0748f1ac6da1be985c0bd78b7dd46202c2d624d0c9cc787656199429ab8a61152a6b8ca4776c187d47ea039e12c7bbfcad388a6c772113724d2ebbe6b3ac86bdbf0ea90724e3e4f7995ee9d565b12313c8c459976ae1878540b3d431cd69552d7b82738e272584e30a03cc3ba19d12399d81232952bf82e20d1defb8ea651ec477c6f6cdecffd02acdedaf75f5d0f10885c7d4098b55830b0422f48f9a88c88b225240e3518560f5d7442e8e8fdf68 else 0x3537681b494c0d5aa7721b71db49e3632f7e11d9faead686ba9b77278a0595e246fb043e902ca5dfef3b990f21b33a417f17c4e3f64a92ef7af0b01f24a1babd95d9310084af5c1c784dcb6d6074235222d78a905833dd2b79d0b60f1d7439f359e1abd5a4bfbf84f2659174886f374e9d509f3f341fa6996a560f085a249cf76543a6e60019a07a07c908c15cc4a9c84c9e4cbf85dc890906aa0366a62d8a4e173d352d402ff013217e679c63c2b7e218c137101d90046e88d63eba4adbb086499352b30a5486f826)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok4 : tested cfg 23 offset 4 values r4 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r5 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x41ce8d592a3cff5518953d09149d5f7ef45d190a813ca6e0c47501476e3f7cb8141559ab2b40923c3a0009034d1fabd6959858844eaaefdc8c378cc12f9485918c0b85090213a208108d35b46d2c8e046ee1fdefaf70769aec8493fc55cf516e506be9f34e01c3a5e45315a8d3332af54fbc83560ef828944d736f69bdfd535e49c9d3e29031c9f474599aedd6a3a377f2adf3af9991d23a90838287349862b468aedf207369170cc3f74af8d743c3843bf9c5a9c2495266c6796b0a4f8984db462368a623fe7dc0c9 else 0x330dc19e8070bc45a9a7640cbcc4f3a72d7b08ddd1143a4317b938f201739ac90f21bd4913de5eb5691c83e2746be37efb2f57e77121f060c53cc0a92e5ca194c961f800c0629d55185421bb590ef3486d6f688496b2a2af12878eb8bf18d466f0347abbed1a190eb05358585173bcc25e2064df1adeec64606487ef1b6a014ad6aae787be8ecc2dea2ba45ddc884e099afe58b0fe53c65b2849e740708c0c1f3b54a5868430c0321a49ba25a7567b751648e9854f80f8ca08d6ba0cfcd992acf9a02ebea885d1567b) else (if i < 3 then 0x3ca63b9bb48353283f0a01d39975117566147ccaabb97f20b440b42b08524e77e0f982770fbfee40a6d3e59887f03032f374a82bc5d5e228331a1a0c6095eaeb49d9218fc83e8c87969d38072adf261229a07fead8c33ddc684a7cb2c71122c08b313b18d4f982c66e19920b840689170891ccf816cb313f4d8451709ab0fef834b7b265f2fc016002ba53080b603776fdc566f92df864458b95472be933430c4405861ffef00b91942205a0be72b231d9182f1f656db2275772837abfd92fb86872316d0f378a8c71 else (if i < 4 then 0x3c5ce096b755fad5d338ba81c5e7c59dee22965dcf4ea911784866183371470e4b9b130f7f4ad4aa558cfa6919b08d4531053fde31ef9b0c23ca78f0c9a6929abc5f8ed732d248ddc961dd298bf7ce221365fc92f31581d802535d4c5378afa1b20f4ad7659eb42c1bd1cefacfb4143ef0be1e94eb9f277df1c3c93bb3f7b0b97babe3606fbda476d0d54c786b891d869c34511402cbce7eea6cfae54b943ff394b738bf8ed3cd5ef47f7448de372415f5b1747d64cb0b90bc52c7b1aaf93530e8b1be6d82caed45e6 else 0x3543d79f088036024243bb701e4d1930eb75a4b4ec3af7661dd46df50a7629dc500fb565961bbbe7b1a087afd327091d4abd76c30b0c5c2a7c33a31dab204d78fa0075f54da61f1b9e8a2688b759372f39d2683d94384150505362c3effde70e2c5931956a3d5f7603f77bd37a118e4d42d7195b7c57080097c96515cad3554c246eb69f500b630dc83184fb5ae068e858570f580d5733d9daa22bd476d70d493096a31167af52f43ac5d6c6f759ceb2fd6385391629bddcdbcdaba676e394353b7a4b9898309d4a1b))) else (if i < 8 then (if i < 6 then 0x3934c262f6a548bbecd3cb1797669408a74e70f3e3b207db426a0aa0db1234ea5bb3465c2f7cb09dee75f6a1638422ad90704d78ffc1daee61917ecfce9bbf21d4970139aa5e0ccf10eefc803ba4090229da77e5ad67d3c4cca4eb5f0a865880651b4f6bcb18596f74a08f224eea4727c5e149b1be0f3fc210d30ab15c73748ac5926fc719cdafd32bd817b554a1d36306607dd9a8507952cae989e7221acaa5a0d56d5d2b6ba6755d931b29dd05ca79914b518e52eeb62ff6a6db220d9a08ef8a6b9df84511df7c44 else (if i < 7 then 0x3815d639eb942f28ffe71d72dfe968a3755e9ed263e98c0903dc439dd8229da09da82e4c46890c52bfa6bf7e2b3f8c63504101605049923a1d3f891025f41acf17c4c81aed6c21f5b1d6352d9503508432c5f71dc7b9d05385bfa6d7f9a328f422e57de68fa584c68597a17569ea0c733f6e91b0abad3a6e55f7f17e2a6473d1288718ef4c8db81ea1b2ff13966e82aa683513322f73947806603932316a77bd86f4ce9b3af48a189ba18dfcee54e9ef311499cc14433f3cfd30f13f3a88ef8de952c97cbfcb69c14d else 0x2a1bbac4085d2ac7d25aed1acb2bbefbd0357b72ba228e7a03cce6ebbaa20a91208d108ff9670de62f9e2ee7d4478f5c9087303aa28c29d02c45d1a75dd56e6938dc01d5b4e1eafa2de3b4467b8880cc2f612ad6307ae7884d032856b7342534c94343882eb620e22b242ced06d6f1c263ae94a98ea2180211064f1d58a7ca33afb472306b490ebfd633637d802217ee091eb51f1709ed034f5131bc83cd6e48ec90d772f0ef4b6c4f252dc80c6e28c2e167f05cbee57fef8c2da47e42c8bf9ce473124926580c04a2)) else (if i < 9 then 0x1f23023510d5222db4a0853ed5467227f90a882d5a3cbe8086472db6afbb96c16618606f68170d8e2736832a12e236b26919ab1c6b925b1270e30d19c0728b86ef62553269cc809c58bc0e2871acca52b69e9285eefde0c34e5e9fa1812867da6c5479363205802a31da5e08e6b46478cd94fc20710fb27ea277669dfc1e3ef7adf26a4dd995fb5def935a419c1e281f41bf29dd6efc1997acca3aea99c4575b6c21c794d9b39a06b31387fbdf64211f2e80f383c23d1d9eff8ba6c1991db5d024ecb6a27ae5368853 else (if i < 10 then 0x347988d242b5da41599c20635b3c19210799fd888b4a840072dff1d01d3f72b11d4883764e2c8ceaf6cff1a354afb6f1b03896b8ab77ea1c8041d9a7c6d17cbfe903eb0ef427e6a75967d30db156675bd30e70829e5914d8a8b93fd19cdebee24777bee352d96d294c7efe3bf4d3bc121d7f5b4ba35be3f537efbb69344465b685ffa968302fea4a60b5cdd0b93db3af208703c85de83aa2fa7e13c12de15193e9d3cef34230eff86b1643a897de39b643861474e87a4a0788c61679a4aafcfb898cc8eb8fa1138912 else 0x31619f449c3241901b3305570c2a7d0a6f93861030f289dfa21aa153bcc66dda3b16e87a6fdcb9494e83f5e2018334838178494dbc0dfcf58fe5f62b0b2f32a3cd5405b103734f292b3714a095706d9bd9cf07b5dfc17efcd1e9bd40d3206eb8807a5d4a55630e547ed8fa96fb30f93db11b08a8609738580333ba73328d08ed624d62ecb3e44fcc32fae3c903d2e8e846812e9f65e0f6c0be60346a4f421f0a86304d72fe034020d201a5eb9f08511eeb02dae317e0661b18db0380becd70c5e033d46818e0913ecb)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x3bb0175db60ec4f04e1eed3e23999eaaa1f5d05486efd05b185fe19f01b51f2c4e12686197021a5653892c0308ac4bb2c661b4722f06da91d7ad7e8566ccd3bbf48133f6c0560470e657bda9dc8c015ab8052d8881f4395b4ecc9562781c73f16972f77c21d0a08c4e87c170232cab773689ebb66735330a4d40f5a0ded05ab2e25f07d7a8896e0588a186894bd3855cc4aab6943c5ad1a5b177b91db2d6b0c4be8abff282c72aec1bbe52a9ff245a6b06d01bcbf4c8499f490b90a76395f23a9f6fb3259e56adda81 else (if i < 13 then 0x3131e23f3e741a54cecaf1cd022da9d6af3f6ca1d32c565ec29392a2e653e4e2bdd316e3feecb3cd126fdeeb4703fadfff87f93e83aec2ec3ec673636200a772647a2cf6358f9698966c9953b08b41d4ac356b781603997db940fcb48a3ef85b8bfa0847be6deb7b7c89aab34cb8ac8cac4b6107778a6f5572c2bbe20f493a345f8a7a5e2ac74073011c4d7d4ed9de6dc58fd2bae9fb0288500901c54ba44cab199fd16c7e3ad366454d97b8a93b2d45951a276efbaf96fc33073133f680cabbbc97fddb47ba55d6de else 0x30579b05f8f9910e04d22afec0f8919680887795742d91ef35a737049872ab5c26202a1a5589072bb89c7ef4c98db48f7dee5df6c46c7ba5b7099d2adc51ccf93f5742e416f737149110b056f6c477a21b4c45baa864eca822454db6a2152aff023a2d48ea7ba989a304588adfc4229d7ce92d3071f5df3a2c872ba2d8d303b1a3f7d6859726a92dffa9133379d6e3a4f9b6ee9db8a8268f5806c0cb1872c1476a9c4de10d3b9f1be69b924a527c47a03f38fc5e10faa640e0745d78f40d0ca46cf9642425621fc0ab)) else (if i < 15 then 0x2e5f52db453d1383af6ed1c81fde114852be0b41dbe75cabe8f236b7e1187afb88069fb9ec59ceba1f54f26eac58d3ffd3883747aedce4d883843996aa9cec0905c2e032436fefe7397e56608e4b5e2d55c1c8333f014733d538f9f22ad42bfed774da45319f4bb31e7ddd39d12caf6a4cab636908bc83df0e5cacc7000236334cfcb6338c37383529400d8e17a26d3099f200265288be218965abf03c029e9921cd63be5b06f5492e79744910ae058e80d97f2320dcbc433bea43aec57c1812aa513cd71dd9f0bf2e else (if i < 16 then 0x22b53d84355e84a5be3284059cc8549e63121b530eca3b5b7bf41cc37146c75d35d308f85132b5d6f21b19479530ba337f6a82c0fe0a2455601c03714e9f253b8faa8752bf9719ee8d7309eb4af83b939e5adc15a37aa386bc0273008e985ba9d01194e0984b98d5c450c21e314c00c807e6935a089a3fe467560bc86cb80f4a9761c120efc46f585621bac8ab1d8b53de59343e1f072ced0227c30d5e41d4871dcb62f2570f97d893b8b9d3447347fa6516b3ca2bf579c1f006ad722a71704b50a5b9c5f934194df4 else 0x365698b607b3272b7f3dd4b083422d9b344761957a499af21cc1abf07608fdf1fb4d6be9778754486cd207229a7d22e060a09cf5a264da3466d36cb82d9c8709b55f0b61b8afca7a2f1ca56958eb60bc629d226504ab083b296d95cf14c88a7e312d1c26edac464cba2345151cf5084596c459ff5e5a8c17e884f1e2c881823329c008293cbebbf8757c87fe4243823b391c602df416041e457002b1c1c13acd1886bffed136d5ee517dec139c1e40d3d6492dae3d519647d6bdfa0e425dc7d89928a4382f42a4c6e1))) else (if i < 20 then (if i < 18 then 0x3b62087527bd6104d852f8acec8307c31d40a698da9baf3dfdaf11f974741cbc6c3d5eb87b3324a051ec83f820da0ffadb0896818056a15455d33c9eea25dc8cbb444a629a5ab8a99383fb3823a96a0a4b43805e44e10677d52c15d379b3bd564cf5da4152b353a43a115078082744ced21720ca8c582fee30cf8b7aa3339a3d7e8968be8da2cb9d9972f4bc7f807f1ac974ea35491c3cf0d02e4c1fa11f75d2744e3503791cf28f2d6c39ff1813435255c3f2b4179744d5b838ff55f2dcef6d933df7d59926ddcf80 else (if i < 19 then 0x2c34010718c305b04112d070ccc4e37a82cfd308c5674e759670309be5e335d3f0d1224d3001f144e132699dff748f57bea47fbe1b9755314cf8616e174bdfae93eb04f604ec55339914e2853efbacc49b46cb5d73d1af610e7d6b9cfb26f80681bfc35ecd81f16a14efd894d8fede648f5a427bafbb0adeb560f76f1db8cfb24863ce4e8d6a2141f01a8209883a85d6dd2092ecbbd24c7c18f9c773435ae4a84a5d587577703114fbdf8b50384be7de1657381e704599c07be13a3a6564126ff87a9329e320ec96d9 else 0x2280ac4d86247a7c0bc7ca249d4a8c8ac654d44343f5fa29f4e8918ec2ebc62919a6af6f831caac17c58aa7ccb345be6f0d9a539c2069c85203e05620934d0a4f35ae4ea2a5bbe7ceccd30eb3e3406ab5c2496293ec9012dd9004c9df704da059602c5961a68a1bacfc23b458b0aea5cbea41aa87d96fa44066b78bfe6c984a6e9351b1642532eebacb814e528e0bf0d0850b2c162ce653477f5f1a8b4bed0e19c53f4f8cc6da55c3ac275a176fe2fb0960a05ee88c9810364431fcdca5c24963db0b35c68a4a40dca)) else (if i < 21 then 0x335d7788ec3e95b42f898f00385b21a5113d12ccc7eb69113191bbcd42b01802f9ebed375771ae93fcc9d7e32791d7c7faf62f64854e4492beb3b7d6b8877febc09c419bf487879c9b698d4025920e168614ccec3d199c3893a7ae775cc917b946b3016607caf1d7279b0e159073e68c4464f16723885559fd7eb77d3334026d0f39e509df10290af827db9b557ffe454c39230726cae6c846eba0c05ca3599d1f2557507e248268613bc9121861d0f4528bb82b1a8776894e7bdd974e5fafea21bb985e37fe635e84 else (if i < 22 then 0x2eaa09f1983a049404f79c73eada77439edb053d9de48bff4bd2f53c36613d3f91f67c5a58a24eea006c75523bec2388e16f7403f5375fb73477dce722480bbed4f3d54b311bd738be67d5e14ed4642a06917bb505c104db31a5b7acc0eaaf3a2655d1a0319b14f66e10a201ac0f26bf5c3275a4627daae7912baa44147ac2b4e7ef4953f1fd1d45bed3cdd242e5644f0833959167c95195be446a60a763ad6cc0490be9da316b02a461c1ea2ef2572df90c861bf3e337c50888e20f3ca11649ce762d68809184c8b1 else 0x3a31e3f7df2a45d33172214f3512e5db64e8042754e3f4cf6cdfb547d266d89b3ae1834b3c9047a292f8567fe32cfc83a3ad98cdb2dc5f7f0a62c2c2be7da80ab91cc6614718d89cacbd467cc43b502fa3c93ec9927896d83933b3d99ac504d2636b24cf14dee39b000bc56b01cd5c52d99157991154a2aa359c341873b4bc4b5b6929eb3414791d04a5cb4322896ef1917b6f614088a9b553c78d784bb07d80f39c3214af7b549a2328a0201b04f474d3e3b7601774cc6dc3f5ed86bb3579bcda640cdcd66c96d4c8)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok5 : tested cfg 23 offset 5 values r5 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r6 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x239f30152aceaac684ad874e4e713f9eed845e9c83f2f843105da77ed3b8267ebed5f399cfe047e5722319625462f045d15cfa76f70118045d7f14828e277362a07514b63363726983cf915669b77f2acbb19715f76d220ce33ab70c3a084796d1dfa118a2346b9082aab8cf9457bc47d9dee1235d083ff03d9641daf9cbab1b7a9aa41951e94eb6fecb4c5a9c181a8fd57bcecdd8a5e0c7e4a7fd956cf14b090fbc53c62765714372a59b9207ab4219ba00fdd168544208a513c5bba36e1a5c58a84407b50b7c1743 else 0x252f1acfc200d77e9b22eeefe3d268601630fce3ab626185adcbb10d8a502e569e19a3ef41a34da3152e678e30afc4b7da0ab95f404d93b7c1e3277b5a4520d639b830dc7bf1dc9c520243f4bdcba13a2e7ed1550a130d8de5be92ddba179f3e17e6415898f0498469bd8b2e758f72eda2ee1cd4066240892816934a5055a049d5a610ed2d4d2e3618b389a6baa0743b2d280cd19c1f737e4d0d2492c76ab8505cc661cfe84ae3b32d96b061a65a4561d53f4a8eaabf99af4968d069c2831e38a6a9b90f6ad5b1ca24) else (if i < 3 then 0x252a90e3d008186d3c368cd6a5018df402518c397d3883b787b9b6b7dac6cc600fcb75465c2efebf7e59b3fedb346184e5b2cbb563f65da360c776c042329aea3469c441279c15b1e741ad38c6ff0dd950c21c91d48997530298edb24c39cff4208081be2904a7370b740aabaa510a03ac43d180b485bf10c7750b13b71d9710bb053a75b2340b1cc9559875b6c8b050365a84b0a2c1b7bcb850a807893c0494081421f6167abb51ab6910cfde83c57481e1410086e58a499b4b2285fe885748ff5e37d988adda10bc else (if i < 4 then 0x2d9c6edbc4e784f08d420de2b9b85a3725ca9810cf03a8b90327868c2c7cc8abbd2f626e3d0ea8e99167af171dfd307d6239df3bcf061541e03f75f51111ccdd8d480478c58a8c9de25bbf16553d1e34cfdf950fd5607637b3939fcb043cb9c7413c9a9b00605494dd04e423ac232c7336471c8b77e008b6c7b3cafaa5625594267d0266c133ea348f57754683a623ba724b33d0e7f66c4a58764e0d27b7b78d52f0986ae926d659682dc26b44d413a31aa294c7a719fd6cc9489f43973e584c53c8350f47931c9eab else 0x2f0f7bbdf441e0bdd0789d1bb69f58065fea448487675326c6b2a2e4290c86d62fc3f7eebb95e50b7a9dd1a30e51df904f0cba7c064901cec0ea836e9082015d13cbd70899d828f5be3fab662e1c4694a6718062718af389f8c6ec9f08e73fd927403639b8d5f3cb3e3cbc41cc9512ecbe8be5ed617311e629fa912ffa8256b6401cc823d3b282a1615d663c31b31d68a5fc86d82bc24575214009f6b9ea67c074469d866155de01cec4e4769f4c7ff82d22bc75ce0800ec4deb9ef8af8c35b5efe4322dd9670f27a4))) else (if i < 8 then (if i < 6 then 0x2a4a5bde5eb28635d34aa43263a6d62c06a1b49978063cee33769fd54c84e6e3a86153e16e3f18145b9e9726f432a99af159dc87a7ad5d1393d8293dcf28f83241ad1e3727cbe0390423fa17fd379923c2a0ba89e99b738a8bbacb133bce67099f7719e133877137dc5a6529ee9b2eacbfc4db04db4cba20d52f657bd985c8ed8fdf2aa2217d7b1dee88d2a48e63c8d4b230e5b8474a221e15f07205d73c113a5e680fb6e50410fdb1a2a71a902befd3826ee2337b3f626d4345a2e2f24a8f42083e4f5e78f9d5b32d else (if i < 7 then 0x33deb936e6b1db507c706e3d10f508b99f7d3ce96f0701bc5e0d43ef2aa26c20ff9ad6ea9f5e7b58199eebdcf7a219ca55f2f6351b6b254b42a644fc4b48fd782e66d482bc4c0e6ec2cb9b80f5ef2a1ed049287bc700a1f8b20c7a3afb979bc182ee571fc07eb7470adc4d9889827a240bdce6d8fe05e6e9aee05e3745f9417c1948026add5c51fb79ae77e244d4ced59770692d8a1f3732ac2ac5083357ec0375c3f775e0e72caa468d98e7833c76d95946c0426425ddb1d9446a8c83d927db39f4ef79b38d2ebfe9 else 0x357247af97286cead06e18f038ffcfec26e658fb5dd72d3065ca4b25b1d50129cc4ab320b0a70bf69b23048328920604df64e2422623c9e696abc0f6dfce8dba48be176b9123b75ea3e8de76e314b6f9bda2ebdf7e3d0aa3a39eabe17aae4caaa4711c42fbc766a208dc5324819cdd17b530f39bccd5483b0984b6e4c8411c151ed37f4afc705e59eb4b16085575ceda363d05852a55402c998ac88c3e1a2d0dc3081f0d137d0e0676ce37633090fa0a9f06a1e3e1f63a48dd6d049ec32e9d6f18a80f913c8aced7a5)) else (if i < 9 then 0x3889f71ea895e29ca32b4119d159727f8bea0d7d12fdfdf514b10eb6185a8439b3b8dd06cc3f5c6e9857ae3501f84275d99b5dc41a4955b9376d546ab8cee9ec66292f6153a66879999db92211b4eb1e17e8dc407219c1f044a5181c1edc35512d04b04e94a35b65ea96ba4ffdadae86d62642f0c2d07563c700677c6730e7397c885cfc77a5a73c9c4da5ffd0035055efb398eac9d0ff538aa6f8ede887fe303b8a0ef809676b713e38e5e630c16a442d8bb91652520abb53918de175744fc0cc72fa7c9cb2d041a6 else (if i < 10 then 0x418ec70c44e57eefc6ca914f6a4238a01afea130035ffb135c40e6e6a074ffa1a249c7bcf18dba255ec0de5051bdb8ba30a3672ca14e8400f84f98432c3d611285855e9846cbd5f2df84810696d81dde9fb22e4bd90be2d6f20aaabe31afc132a3356a79689f8e2fc98cc24c45f2f03afd0640824846f749a58b8cd01958575bb23f91dcc348d50d0dc515b568bd5b93541d5321b50629f684ed606bc3ba6c2238a9b399384e330e36617a1b961eb81d15705f3c6713b15d423e28fa1d4f3f948625708754c9961f9e else 0x25a9c0d00e11df319152eb5883140f26e9d0983007c075fd5594a8b4589160f488ab06da50a19eb490d5fe7cf27c4605955a1cc237548f0d3243d63d5c00911d2901c99051089ffc2a48fbe091a32b240af7c9eb8a93f1125a37721af471b61eec09f9808c7beadd4d3c09e1a464c5049cf1fd19b78ee853b7b27001821f82e8d8242a8642f55c779a497b70ba95fbe5b30c2334b9c6ccb941ce11862ce8d1888d903ea02f411db801891fec3c00158cef4029a67d484f7e077482a6bcf74772752b903e9c2b6576ec)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x26fcc65d86e9a9a8ef2fcc5898e9d3157ce7132fb13aa53404d41a6d6a7270b7c7ba4eaefe1cc00273acb8ea361aed7ea4fcbda16d391bf18092f945d4313a44120166ba9ed0d7e0a22303c646454d89b58c202c7f55764a1a1200db27b55e076903e6380263fd9f248275e03642b1f06dc87ce45bf04c6764366e6147fbe1b900c9e43df43a9fadf2de10791e43a82b5a2ef0b1a9ef5e4eaa97cbbc74730068266ea52315dd5c8d2f2509b37b9208f043254a2979ab9600ba26a2bcc65b7b58d007879d162dab12b6 else (if i < 13 then 0x23354f07dafbe5966c9109e5633270aa0ee24d7c85a3b761c12cee5478ae2df8aa00df28318ae7049c025be9d4c673fbc439fe6b5447077da8d72453b705e7e4392b1b176632b84aab7fdf147953a5dd796d9110318fb88962697773f826debda283462a54f31c2ac389bb767e41099bf2c125783cb88d82892d153812af4b8b1bd9abe7180d36431d07aebdaf784ea707b81eac665ec326dda4745cf9906600d58ffff50f5098de27cdcaa3d319a16947de7467aeba412dd4e582a8ea286482b6fbfbb1afac6774df else 0x3811630179ce16c76b7dd2f2edcbf01ef96616ee9e28d5dda78f577b2369926e4483a12090515e831bb236e310c28b50b777724a0a792a9d48b5d12ae76bf5d239766bd51bb37951b8d4ce5334da8fbd6296bf1ccb02ede0de062ac3c240518b7d8be02d145978bd66e7678d166cd0bfac68188be810c99c185f1963f1afa2a45f56deed2a9cd5edd555323c460a3174be2661f5de5139631ecc944b21ba766f8a76e282fd7e9014bff94f5f129ea7987d56ea841069a3e122d2963244fcd68e1b98882a5f8e603cfa)) else (if i < 15 then 0x26e6ac148f928663da089ae7d9b40648ecf2f663d8ed1fc956fd84344113bebb1631d356b9f758479d2a68ae74aacb7e2f3fec8e19375c6c509b5e2bf74a4db1080b6535ea4315256bb062744166e5bb982504b05e18523c1317186409215a7b3bd316d585fcfc806369f0ecca660d1966fc7441b1f8a93cc9934ec48057e63089e998a806965923915935803c69f4f5f5a1d50d06d4c9aa2ea33f121b6a88e448b6bad38ccd5f81940ec7b76d10f025bee0b8bd47b54ad1c13b1d9e69a58deee8ad0c86c6264e7de1 else (if i < 16 then 0x3e2247f468a7b03bf558852cce014cc0125ec8a2c5efdc323326eece80e2dfefe099c6e01422834fe93aa93812b3fe5305913728df0ba716ec59bb61654ec096f1ba1bb4264dec370f1e8576a1647c51079c269b5c5ef3bec4369f8c4cc4f812f36b63b0fac8e5fdfe74e0da931cf62b34280f25762f471a5eff813b120c2bd7b620445b3adf17820c02d3f94e6006b426756bc889c6de1bf815fd88ba68aa43393d3a4c3c107fe13ba42d0c68655e8dc1e3aac453ff332ab40ea4fedd3068e4729454b2b1c5877df7 else 0x2f867b6141395af8f74c981aa60de4b712d4d42c7eef554b809f5eb1ccc1b5f95e6d17d0c49f8a4001816748641ae39290f4a4702dfcf8c347ea500cec9c3ba22215da816ac1890cde6ef5bb1af1f752d6cf2d4645591bd7e5cf3ff3a8a26211fd6a841e502329086c2cd12c62ccce29d34a400f1ea9cde5720461f793bf441494740b05c9345edaeabbd1986360f948266ce27db955d066df3399b8be6a8bf24f01890a4fc549629a4a4925861c20e2a3cf2a96503caf139e202fc4a0fab8f2a8be3d748398d9c78f))) else (if i < 20 then (if i < 18 then 0x2841345bc6e5bbc268b174b0de1c28fc4afbbf8220b15c7c94006ba04ffc00f6ab6b0a0ce962d3bbbc9a7b0de4df0168405194f6129ae405bf2f25424e5225e290797c423c4939ccb94c36844d6a02341ed0d0e6bf08d7a0fc35b47e4c2fcda63e2f2f39df4a1e816b58dbf5475ea64c4cdf7e758a599c8fc6de4aacd8aa8ae18c45d1e20b964d52efdb8e704e4032945f07de2e98c30855046c5ca068b82ef60caf34f4426d017536f4f97e2799b440417b6256e214163c4ea7e505e65f0ed89295381acaacefc719 else (if i < 19 then 0x397b281467b2eaf345dda5492a8b42e5e742f07c08edb7c8c92cd72f91923a48ab196f06972b2484a38eea81d86303308abb1ef8e4e3749a7579c9bb814b88f0485221a8d392b7549bcb75ca0438746bb9d20eaf2a28ba92f31de4def9e63a22ad57398dff99b96d2b011ab1c68e8185b620a9f62d1b38c415b16b2e7677bddc1fd90ff587d40dd839f1b413d66be73dd30f05143f37e8e4fad48c2f8be7edae3c6b7e095e599592626d597e60fe21f2768ecdc0e481b9d2add77fb26cf7dab9bd67669921fb51a76a else 0x3807ca3089eddb615070c5238298843e7a0d86e198e27b749c5e7ef89acbe75d6f8f1ba61efce9c4d6ad494c45cbee198d52659b7a1c9b921c5a8e60268947a6e02672ea4d83efcb028a8e8c28d68b2a97a8a634292ccf0abb7dfe25bc0f912e0b435ecc0dfd5f5b113db3888d072a24ce7159d209a19690df8697e075491dd12af6b0c4b1cba62f363418ccaaf1e75d8965df8fa36dd30100801e822a219217e2c930fd675f70d37a0266d403fbd452595a3a29d38d805dd3a5501c707b1bef39f7ae419ed2fc6109)) else (if i < 21 then 0x27d7f11a392e1b2f37ddb69d2f43f06b182d06de5d42f922810245960a89decabecab783fbafbc72b842881a843ee4edab6be5263a9f80940b306a29d19f7bf0de5cb58ae37d3142f91ac31f962a395f580b415dd48d363ac7a1d9d483d260bbedd15d047161b5b6af2fc7b90422e78b260691dce4f74bd2ad6493cb7d17d50fe01d3d8c83de4dc642219c33e0313839058b2c7c431787676963b92272feedbee2bf5114f5b3824248e3e0e33f49f5c08ad1f49dc22c21fe9902ecc81323eeab5fd895c15d65a5d57f else (if i < 22 then 0x3a33e5d5bbcc02b9ddf3c9c22196373e91dc21691faa777c7774b712c7798bce9b8cace3870d2a7e357b1cbbde98f16e63f888d9fc97af36d2cf684e5f21cb3fbe3c9486d2b4b95615b64ffc745004578fb5196518aff4de182f5f0fd0cb6a3b3115ab5b3a42d3c835d6f8386128ccf2a32ef3df32f293e8768511e08b5feb6b90d148240e00ed98eee4e5ac9850eb00625ab54f7dc923a94fd070bb4c7db321c02a4a23d7c04ec61ffbdf1ae19ae1257e2becc115a2b114ed853cbe8fbda75ec6abb08cefc4471a00 else 0x3e63957a9bf5d8cb2f85ad258dca1fc393bdb496ddb3a8eb7a22a4d156be61d51e2812d28461d91cd5a93864afe0bd65312cf8bae4d48bf6e19237eb457be0893703812f55fea22581c1d8be6d41847f9dc55e4b692eae1d1c7a94b6464561884d97a2d52d28b51c92641127e434b55292323b0bfbdbe54d051e86d5a67c6bddb7f66be0050d76f4e3267901fe51c007fe015f9224b6064e05a555c25a587c82648933f7e752374d5f1313c2154091cd81bd9d646ff6a5f26d8360d978f61fe01073aca2efd13bc508)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok6 : tested cfg 23 offset 6 values r6 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r7 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x22c96d2bdca2587b794c6e356edc7133aa4c32657524a1f4a10960bf9cec30c98363927c11499302f025c5fbf96d6d19a9e2a67b2007adc83fcbf32e01852f28877b4aa990388e916104096b2d2714f030119a220aad20d445081f667172bde7667870e9967ec4bd7e048dadc5dd10cc5f656f257f7063065914b202b3cf7165ae6fcb5b7dd139286226aa953a3b7308f836c0e1cbcbbb05cfc7c8a64350950229d70159c48679fae9024030e873d908e8f71f8c62529a9fe2c0838c54018b0e07d2790eae1774737d else 0x3725a66b493a688deec92f321ebed1c98894b8c4c4623ff351822390b421f5e8663ebc3e7656ed326d670fd7c242341e60514d15c5d41294d9b7421f1f74d568659ef5cada078d1a61a06c60f92a86afc89600013fc384958b73e529dc8d6821342ca9bed9e7901ed86b2e179145b12c6f62117eddf2071c9037675a01d1697627b7f66a56f0e4526629b0593157a9ec79fa3e19783a61e54a3556ab44d8a9c6ae0039702fd76bf795d123225020089e7a00a7d1133049998e9e033d161d176823c76840a9e2e62efa) else (if i < 3 then 0x2717ef8e44f1515e3ac222709385fe7a8f19889b9c74e6025364306e93eccbc28debe8ee276c6d16a110e0f936cbb28b923406419c959530429b7c228ee17aeabb2e434c4071cdbc37fd3dd09985cdf7546ca8e963d21747a50c4d576063cc8ec4ef92760b8815b82fc866ea56070d542ae55c8a8b493c61df49ce628812f2bc04aa5ab1c4a143be8d4812b7da95de1f0a705e8d04ed8d6d49d91e758dbae3e61bd44256b6e079f4ffff08cb72cd863ed71dd48e5e31a5805157409c8edb2f92fb7a903590e603fe8e else (if i < 4 then 0x1bb8a7d511e494610d9aecbbd81dd969c8e53014615ee7689852fdfe494662abb0c393985fb09158289d20bcfced496468d55876dc7c6151c3bd66cd828137c579720b2f8088a9028001010d32d4b123f0ba00444015d261f1198125b040b3d13622387e18c68dbe365cb64c202352898c9cfeee6923e78c8b9964700998fdcddb87e97e20b5a141aa72de31035fb4f8c11740e0efa75ae59e032957c4b63377bb40ede9b467d240f6277941181970b075cd7d5647a17c0397d30829606dd902d417ddc04d25c68fbb else 0x32b7a1b6a71608e1a98cb7be6f91e74a25ef6615b9ee631715f4b8de4f28464d6163a378406f02c42762255f5786d2a314fce4e232a5ae20d33386ceb6c53f81b8f418dac7a5d742edd54fbece6d9281fd856cb61b473e08e2a9e6596c4e4aa011c84d3c62d2defc2fa149777a1bb10f74a8c06ce5303af8290743a0922418dd1ef729078346adba112edbf386425dd34902fe52e47ac89da03f36d17fc276c7d39e168843cd5031b6105c1a6822487597b0fdb40431d4310e8d254789719a35a7dcfd0845b426eaad))) else (if i < 8 then (if i < 6 then 0x30674e5a0bf4b50443c3cbd9ee1ca3be09dde94226760ad949f24d129046fdab606ae46d4313c6ec27946a0ab82e743c4904da00be216fd1ccaff7d8f3405962955801220c80ec088c50d42a219de88230b68620ab24e5e9ed73ad726f03ef7e1452728c61bcda28696e7d8be7acea3c1d7acea39977d5855c4cc8fe061a26c9ef83a2e72578af596517f41be16e54c49ecda6ad880fa17c7b6de5722b59b8c3b5ac60e59e4610db7a095eedca85cbd96079b61231691b312278e53787dc3d80eb6e65ed2589bd3acd else (if i < 7 then 0x2edfdc0347d07de9573a2dbfd007cc06ba5e02e2f878a60eecabd4f6915b6cb337a8e43749b12dd565a59f89836a96e2bf113398237ae29e42e5eeb8c9a79d88822a750fd838c12638251230f754fb8a204f43a0d78a53badb85ddced0a6f16af40d3363eba903a4c038d247ad444bfeb7c52e832240e4b14bdef83c773398d8bacce901c29881f7491aac6edc92197d2c9a18bd8cb787e7ccd02ae9088703905ed36be1ba84ee901353f53058884ccbfec2ef459e65342b93ff347943dc0aaf8cbe98fd29dc244a47 else 0x2a85ffc1a758cf8d97badb311c371ec3ac58521154f4dab7250ae91e3362637edf2a7aa2f395594c11ec612765d6d58c657db6c1b9064e69c7ad14632e053095f6b3254c044d84db400d73cbac1a051d5897a6063d423bc3913e8105510224810095ba3fae2603ed876a9b09ff4ffe234dc2b0e65f0fad67c0e7b2ac7f629731b90adbf542a0470e217ebbf0741202112b8828e5e2d491614ab67ac7fed9aa41285483ba8278072b09660e97afaea4c06947a857dba6875cdcb150b7fe38ffab654dc12747833f9df7)) else (if i < 9 then 0x38e1f51ea34a3c288d8bcf5837355e4546fa084101a99b13b5cf35c25c38b62468a31d289ae73e49ebcafc45cb5e3946b015093d0b86e3f75a7dbd77c986e7adbf96563ec945863e8edab015a0cd9d33afcaf992e8da4506a92483247845cc432f3b8d216a434872b7498b45fff31c743cb38723fc76d5a89ef62b2dce46164e340bcad8efd006893ec482529c1bf074a4cad7ee8174a847ac3d5fbbeb8b1bf404378fdae2b12ec11285f13cf2a183e5eb96f0ef3dd943a20399165ecbd1dec159568155330ee94cc7 else (if i < 10 then 0x29c558310dee69d6f9d3dbedab20148e88e5a07a5c7d9fa2ad28e916adf2fd323fe23eaf5e871e008788d4a3a10e48d7f0242d62cf4653c06a61ebdc917882c54e6069d1ec6ae7e2636cc8dd7116a43d84fc1392ac32812cb81c368ba74e152eb1fbe6dc10e18a3f393576b304b9f7ca6e725909586801d5db56e74c98ec3ad276930050b3c96bc2ffc793819ebc5baa572090715092f744880d6bf86be78128f077f8a2fc04c82c9bc65b9d554c930b6d06202aa22c75bc8e1ed80e63a1614d0dd6e7cb73c9ffd959 else 0x2904e9344f9a5a790dbf2ddcc5757ed7411c70f2ba095fa8b38f947a91ff7b45070b1b8199078dcc0bf173eb16bfc92fb94042679fd1e6a8ce8d6ccf163d563e4544f7e1b5d30b0f12471448e8e1d34e6eff96531dbf25528117dec0fe22fc80fe6dded272b9b639209c435174ab40bb806040b9ee2361ddd30887157fa41a1e539290be55aebe77df563cd991d0101d5e8575878e5842a46483648823f12640acdff930bdad924b9a4e0faf0f02e99106ae7c89e7cf686fab75add68f62c8ce8be0a19cd273908bb8)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x259daa55685f3a483426c1e5e4b436f036421223fb6cc6082637dbd81fc89d6b4424a78f23aebdee43ee00b1f97edb2c53e31a9bd97f9122582fcb5990a44c511035f26964fb69f0135ba9288f4ae431d6b10ca33b4de40d9a5add6e41d65a3707b3fb2f40591cdb8a1f29fef2be22008920c3ff8b552d1f8bc93a2a4403f67214867ec952ba55026920dd2b78c43daae95d7a76405f63ac017070f592ee9dfd70d314104d341a26e88f38e62b9bea58d5cbbf520091ebfa01a5f091328f736f22678ef1c425dc634b else (if i < 13 then 0x313741f058273dc28bfec7c663397ed2c70eacbb8b34db62861a5152718c7d92fc518e29a685639f30bb1edc10109df26983fb61e60684afb2bbc7d499d445ae76e4e66635dba4ef17ff30da5c75e18bca520471dfa1648b2ec51aa5277fd97515bc2609dfefe35d1c457fc970cf7d7e8fe6bb6799ce4160c8d4a9edf4fddd367a4ce7683d348e53ce9a30777d5f5bf10e1e711bc369fa2ae40bdd4ca324b2856deb691a1d41bec677953f1490a3efe31f38196e2f471f0aede135555cabf81dea4be48e4dd44d8c38 else 0x42f037784cea77ce5922969c82e724bf487084dbec1204f158b63b27a8649bb4ebf39cf5272924492efbd19c2574fae3b718228e29642b55ea0647005536c54202d5420fcc6a367650ce7f85edfff40b6111a63c355a746c77137f43cb4dca9d846c317e1992f8990c15e78a6ac63193642e168eb0d45039a184f6dcb0c4e9b14bde5aa873b1042a2c7444c643fcbc2382643bea70eaf3fa7ef79594fe1972b0bf197ec3d3c19257c73d74da1ab26414d6e1e914a18b20498104fe59ea130b28c94c8b544a9a3966fb)) else (if i < 15 then 0x2d05be29ee59f9ba09a10e373c30e02a0859d22899415adcfe75659c475e4f4fbcd5810b68b867ebef31900f1438c970e8d667da72fbcbc766dbdd8fc79ea6870e3354ba40d4b746127a5fce9cf68f7e1669370fafef7159e57957f147fe5c6fd05cd868f60ccaf7519a33ee3a535c740ce54196479d85ff6d44131d19a9c3f7578fdd7a438a571a0bd12a2900af698b5e96cfa97f48d7cc07d41309b12f01084d0b0d6835848c2b723f5f15ebb4f1962e0e7c227186ee0511227a149def48f899bfa59aa66fb182bd else (if i < 16 then 0x3282357c9c64dec0a37f918b3e02e512b985ea7d296dd20c101014366c6af1e902e4360666e131d92437c641d45827eb4f451c28158051026d6e1f64b1dcd8bc6546908112f7f1191b16af5be65f054035547b6fca48e3254e846a7730cb16fe7eef2cee2c9dadfb2a2a1a20054d06f02c59ea126c2ae9cc841161a668f0d51d4377841327c5006def2f2413defad4cc2b1ddc7ef6509f3467f2fad46eea442f1e1fd0f507877ad4e149fa2a15e1bfe293c98c8f503e73c36e1ce316495242e1c7946e2d3d5d52558e else 0x397bdd1c933603c2d3ae81126bc73f078cbe26852326da26509fe923c9b803993054fcce971864e0a63660afbecce5923d3e767c5ef07069907dfc2776d970d2cebeed1b70329e38ce8aca74ba6f10e09bb1a24c0e9ad06bfba8bbed2e8e9678c8b427a99f3a94b92c989d83c98e6b33b0db639293a219a9834decd3c5578147964d6d809c39214bdec9c8deca3b741d1d2b6a35a325e7b2e074b6ab540b9df9b4978ba66e6b89e70d2d644361a38bb35de05f22aa7f9c194272a1472a8a6d4661955ea8023a7c47ff))) else (if i < 20 then (if i < 18 then 0x28df869ab541950e81ea912be6761a1eb493483254d10aa7e8e0f77a97695c7f9f45667279367c79f36d3d0a7dba648996774e7bd10aea4bfe954d3538deb5b0f62325d9fb82e6241413ec96b566a09ff3d695c8bb47956c9b17379656ca7d6d62b30cc858cdc5d6afc5a122a5c71310131ded4307be884a525f472cd36bd2ab628a9018a82603d9da4fa01e8c69ccb4d1a973d0ab934bbcef4388de926b66955dd666f36973df425388b87dd0488258e77ccb26de60c277ad138ad714a2dca96042d82b42965b93d5 else (if i < 19 then 0x2f1ec0ba46529190fec37e72ef0049ceb76f6733d0532f7e3a9d60bd9072ede4afa1ec2d311889e2dfdb5de2cb39146ab655ffb6c5a019bc35246e75911f36adf88235d0757c89b9f6a7ccfcb8d23d28a47ed4be416b11c8179e7c0052727e78371591dfa042a295877f305e86b44257248e2620a35552bc7d6fb07cb041e43fd962996bc5182ca331a5fad1c227d0364d557b3b741eec154b7a5ba6549478fe6344f1be13e0229cd4f68506036f07a5a39f6957a0d0bbb331d4efbc0f4d377c2f1382c0c87052dc50 else 0x310b48d60a9ec3dcb4a343c714b4e4183f3779e2a0bc5912e94c8bb50a12227e74695e9cfc9465ca7295f8e757190cb63cdb6bb6dabc4b884061b57087f151266bd67dbf4c4c1f2c2f27557e328c13b3099c90bbc3df15b91e07d54e6ae64ec18917441a09433b01981503e9fcf0547e029ba3ce1ef74d413e9e61f53d40731d0c2c5b823c5426869f9762ee83084eafea8a4eabe90a6b0303024d251163e9407338663745cda01a51a583c8df78b53c988cab008aa939d9cd75b20b992e9cae84071690613ea7fdb2)) else (if i < 21 then 0x27d640480be8a233b5742ba13a1b9cf45ccf1fbb557dd98768fd91a552b1c0484750e73b04d7c050b5cb3261fae33e249ecbec24f883eab56e5e7f9c9b26f611d00cde6d3f2f8f02639f7b336280559fd9f772578b6c4e5d91b758da0e2c0cdf6b535de78819bff14c89d1a204cf35830d28eab3040f8ef3ceea44e1dc9dd2a810391f6161b549658029b52747c537e5af5f59ddbead1da39e8dc538131fb081735b2cbdb8c7698f1fc1c485cbafe956080a373c6f40ce95172de363b6d60ea006773fdb11189118ae else (if i < 22 then 0x207ca2b202469d40def9d4430ca54616dc5ff52df0ad3336384eb50145321a2f6664a979ef1df10c7dbda7bdb7963503b624f661e890c60fe2bef7d18a580ee9d5d456fe2fcfa42105b85b2ca6de233bd2429ad65c888977001f6b77298459207a1ad658a5e9b76f5f5b89581f9d6c95317dbc14f2596508e4b86363afbe01c1b77500933333b4e6e65589973213cd738ac95a3e7e1fb42e506fcf66596246b476c0e63e0be102cd4cd741fbce745b1205c6d979bd5638e1d3a232ff9f4f0c21ca9362eeddbe601f6c else 0x324173aa63cdfed2a3ca06901108e0fa5226257cc9b0ff7e8ac3a18941f0636961ff893b2970261af5263347211228482a791f968b55c2510cf4df6ffc9c4a0a4a5fe87f261c7c808586bfa247ff866e9f0dc5d3a6e9fc8e3a02d354de4be7b15037e316d3e1e7e02cc65bbe1cdb41be769a95a947c489eccd0f5b886be187db433aa410bf0a33c11ff52a57cc887be3d70d99d63d2bf08d2b3110871d01a74c69b49f23b8b1e52ff1c7120209593e4f6cad92ba2e88a87eaffd461f9e3a1012a04d7fc05b4c99a6b2)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok7 : tested cfg 23 offset 7 values r7 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r8 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x35bb653f252b4fb5e66a92b283b31b378171b3f8652946b8a48f226e5b146f004379ea96a0a0bef4afd469be155eb48e9b85ae1155be1555a8d404402d6b0b30b047d1151aed0767810c4c56df86eadb635040f0609b49edf546f15152310f882bff617ac87b5f33e58d7d7175c221a790b1c1c6c74d8ffd3cb6ef1073fb62746aefe4fc50c289ba3e3d8d5c91574c536b31ded61f6b7827a62457e3d6396af846f77ea287d246c80c4db092fc1186f405a0ca486216728ea7b9299a46e18380bafbf34a080d60cd7a else 0x2d216e5916d04c028f30694c7c0043bec2f08cfe7409a27c91a6d0bf8b7b31f87718edbe335c70444ecf521b373355f9f1ebca0e70f232a8f1e6104ff7451e44ba4fe1e8526024cad6632be57b25a6d876b961671f04d45ef2caade952b1ccf9daf8074dbbe4e773ab76e968e683d1ef9777b45df89f8e75e1c3266f0565b6acb461a6d4d695ca124cd6db3d9b4e63fa41b46a18979d3e76b19320cf0ec0c4a7593e963e53ca1a692196637dd0c9a0e0b135f1022bd4415c5759ffffb9c98803d9a37da8fd2654402e) else (if i < 3 then 0x32ab10873a26d68da58723a6519c1d9bb2bf9c37e54ec835074d615928215445ac22d17de3f01598ceb7fb711950f4b063f931978ae8ea7aee75df3a3dfc219273574236f149406c786d4ab610157697900cb999f0b066cf34ee592f9be30c030be41726e5d3de203f19db6143c33be3dcaf82ae3d12d126e402ba2babb8b2524eec0f549beddeaabec50b76836b9440cc526dcd0cbaebe7de893558ce6eb0995254dc1540334a8c0c8670da2090b19a426531606caefcded0bd214c6c76ece5795203f679b2a3e461 else (if i < 4 then 0x2d76b08a55dfc56a479c09c7c83fc080300aeee9e650d0734518cc8b1def16ee58671565defc2076ff089c163a3fe55298fddf92493b9626c0ec3be98f5c2d04dd5aaa3c7d78a910c2843f611c04f36f606116537699934cb3357e10fd4346b4534b4851828393d9b9450a2746aa4547bd8c7909baf2c9f959c5713631834f642d94bd09574d816202fac620d46a102ff0933f35036f0e917afaae073bb620dd1993767a7fb5b5c061c451d9967db028e16002caccb16fa7ad8e05ba9722d8053f4ba613e2025778f7 else 0x2ead21071f61e0b1cb499ee40a124f1e9a16bb192a5aee9a611ceba1eaf7a022610964e6fd9b3a7087c9d3a85a42b738703f206f6846bb4efce0849ebf1478d05c5ae4b4214d39bac2d395400ca94793fc89458493b0a3c7b665b2f3c8f8bad3ec925788903c6f96f575489f52e7576b94b7952b6941eec640262cf90df4b3d09a1b7a3011a14caae42c20af0f28a8dc0034aa9ad45a8484b11d6c42304abdf3746a00dd9691d46535f573b0fb1513a133c6fb9dcf0a3596802ad11b8ffe5306c74a34289992b0cad3))) else (if i < 8 then (if i < 6 then 0x2f88352bc2d5d4a5ed7cc487f28a5d57ad92f625f2be65575052feb7963b03c72dff267538c0d2e54e1cb2ac587fda99b1deafd324ba5b3320ff84f8a8fbe6672c65e134f4dc0958f9a5d1d07dee41e75eeb937ae546adc6c70f1b8432c64f1739ae3c276fe498d7c4378c718f09aa5eab7fc814ac59d4b57036da386ab17f1874cb8b24086788c84e0693293ef7683afc0cc575f46fc4e385fc903cd4de73a388f5ccd32ec176670b134644480394aae28dee2af3df00aa74bd9dab0c926753c28ef1e44259b284d2 else (if i < 7 then 0x2fb5898c41cc86f02a6d6f5ff8ffa7681d4feef80e8034e4b34d716057a758649013281bf5cd02eadf7771c186acf034a9613b2f44a7df883b71bb775b0be0ff65bd0d8bddda405dc3ddf0cadb0161d092f41d33622b4405a253033cb6f689aea340ec34b368d697d37e884832fdac82abdc7f8b20f72580b856f296a64f5bd49c15b9f8b114ceb0b7bc8fb389cd4f970b9a84e57219558f51b955f0f998f98f08198e7b0ccd874846c4ebf58571b539bf0415489f86e118e5bdb16242dd647d24128997bdbe7dc72a else 0x2d310014f2190b4bba26044fff6efe5b1b026f00082162c93a1514709de3fc50dc79abc84a41fae4d8c08f3fb733ec8abb99adaa86adaabc2273bf1ef3c3b9da8c7535edb843e5df89f0e7d38553d01950b1270bf11751cfb5418ed20ab94280308000bfc996261246924bbaabdcc5b7eaf4c86495a588a3cc369785c766da5cc10ec964dd4919d72d8ef4a6ab11a1173053fbf87705ba4eec4fcb20f36c37a20c1eb95404fe3a346c9402173835290694d679fa94cbb7964fde8ea6c76fe34f7139b749c0d60dd70c)) else (if i < 9 then 0x2feeb3a086568cfa79e474c0177838e72ca6282254dcb1ff35ebc58547ee5237fdf1f8496bb195682c5400e33463beaf1c337e237b1acbc9846122fc0fe7aa1e30abf4e64dc61874b3add03d4490cd4f6b9969c26fe46d9cd882ec690c43dfad70128a15c7fee25e16e1db0c85126eadf874fc2a7aaf35bb646ece5a22723730331bd2662baf70fb733a9cac74899fcd758c5080fb0d50396c6faa41fa92ce2dec15206503c0995eb4dffac035a0a4614dd7c8202d7c7b9fb4e7955d43d31cce0d0808b103de8995fb else (if i < 10 then 0x3edd6a0b0fc3ccf8f586fcf666f53738c0fdf7d3c03ba4260ba9d6aac54b0d68118c5d537bc24dec26021e403d5ed54a76b80e21f28d41dfd186774c186363e6f1ca6c492676e470ef2a4586996595f27f1d7408c22b88b528129e9030967f53c892d095989552875ecea61491d3bfdc970325d6367669d8703c095304445964b119a1b8873338b3e44c963bbb533e4a2b6f88786dfb4efdedc668c0622de883dc52c2e4c3a8834085e152b6333c3ef59e7946167d575285a1cc73871315a9f97c51bc9ab877efdbc2 else 0x36ec15cd61d3143d30d1ba1b1c7d1c6a1498c51d6cace54957f5b041d24397b60b532e3c78dc55b9a10f9b49ff80cfe751e47971b54dd89f32860aa4a5828fecfe3dced9bc21d68dd50a38a73804a8bcc53d90f99d72054ed635b5a221d85dacdf46ab4d9cc7e89211eb8e6d4aa54f99b49cc4a00b96c0a57fef5d0a65d7224d6ddcb27ff336a39c4f6d69750a26c1c80f75f30616df2cdb45df1286ece938e0391b9a12e00d6afe7f8541c1cd2a7ecdd429f0772baf3e801f5cb5f873caf649a4600585c8fe35287f)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x327a0afb326e227c2aa6c0dc0f8fcad2184319fb25f20842af66be6c486199640bde327e25bb086d1b094a317f8db74905116f260df239470716e0308d6c8de206f546dc8c1f0a45da321485f3b8d411ba5eea0cdd1c3ae167fc5b0ecb0f947a6bd147fca2060090d8025463c0acb4e8b9242e4a8e17255c7e42388ac0ae0961efd68934fac036c87f0a2aab034ea37154cf111da7448c8da1a0f1165ba7ca0ccf87c7bd5f6a6a0b886d457d197e6cc675d11341a9880a6ef36a842b04d8cc19098a63f5c32dada915 else (if i < 13 then 0x2fbf9991d86f537de40a3717ca1ac3399448f9eb68e453020648ce086b35ddb3cadd0825eae60f67b2f61709a2da32201f5f0a6c7a0c5ced21a0c8148b5ac1ec9915a241f303ab3da7700b9ef3e891ad37359af8acb1d031d7c7f1d462b6cd45b204798d76cc81fda9bc88175a4f888ff08003341de2192a40d9def823d3c5cd388023ba79b4054ceaaa189d963cdacd2a3dcfb1cc8f416e82a62d3da8385d55d3da3a61bd84152e2d166d08f1aa93ebfc87c3b392c265e6f606a12480b362b0521bd80aa016799d97 else 0x2523536764459057537a3a50d451972813360154095f59b21d9e7f615185df0c3051cba9158a34895e99ee0068c7601dea3429d984b8d483cc9fd0573a90e4c41f915f5cd5009f6507c23b326d7a521e3ad480716edca25fdead3682f1f8bfdab8d1930e128e25b166de8908cfbbeccf80836f0093404d53ea9645faab53bfc5792745321d3c425d0a84bc8ad4362400e06a25dea77ba6d698c0a8d394cd62ccd02895d61b658f19085d9e324d102ebb8049e2faa2761a809d51a4f4108fa50e5dff79dd4c5c872347)) else (if i < 15 then 0x2fcb99b524c882b1a7b7d01ae3ae3a875ed70406f9cc58cde6f2a221f538150bf52ac2556a4a716a70888e95a0ec8d6900ab9b3a080221e11bcefed5465c34e397ebcc5994665818e83ee7cb25ffe61af2d229813d1ed80a9bacd8c3127648cda94b3c3b3ce39786b64d9226967f21fd66f368e260c411758fc2fc6a13fa50bb679a0978e86f8665d85cf3275774a728712e8e2a55eaafec4415c7fe44e19d84be64b81e28fdc6d898bf56f28b645acdea6767d5747c66f635107f3e23064462a74df0fc61e5682f77 else (if i < 16 then 0x2527f8d4424e84f33409fdfbf130fdb24d0b4260a75488c63403c72193c7a6e0b23d3a98326358a72f6e9c046cc84f9c5658a412a1c3c8669a9ab6d3ec56726532c21c008fc75cb44cbfe5d22615d86662504a0cd0173ccaa6483176190ca8f78e32197d33a47adb5f85c8fd3dbf1de4a0d06be6b336e27a2ea7447a629b5a1f63c1cb9b5693ff4e163c1688226649c5b8cafc1ca799bdcdae090fbed642eda730075257b074bfe5c9bc29022b54c09f58f86bb49664af29871028b6b8ed46b875be823cf4eb6b3f3a else 0x25c2e73e549ccc147751207aa5cd03bd40fb9cc066723fce83688e96e60902f99ff3808d2b44ad4b19a9816b19261df04de9ef333e0adec23759be2c3bc99b498778be7e8aa6fdb1a2e116d7a3548afa300dffc9846bd092931373505b1778564edc20805c6347fc9218f3d13b4ef932e3f0f7d2da83847301fb9964a7283827d2d77f5b402fbba6fdb11b3364582a8ed34cfbf23570f1ee94dc5040d936483c12c52df7438cb96179efaf2e96d6940d645f90957877c54a20620221dab1bf20fd95344c9e7c7bc4cb))) else (if i < 20 then (if i < 18 then 0x40d40b701f14963d3b661547adf195167cd9ee70b85bb1bffc8e11a785f1b6b0f183e857f83266dac0d65add22b4a08a95ca7d0858445cd0b956d2e1fccf9fb95b2618ad361e207d5f6ca9fa12d8ce173614350c4d2778044e0909fb26a98170a8ce473b7bba46ded2187b7a159ca1a37e747da858f84e68692e7a131d8c4b8c8c85e50f6b62b3334b47d7d53f4376115fcc8b58c770ad4997e9c4900fa58920ee10435ba9ce39a2b9aee5094c033c4ad43812e0954e97a93e4294b462010e320b246a2eb9fb588177 else (if i < 19 then 0x2d64e6a431c397b7075486ca11f6e22b8bfdb7521b510cd57fa59c9579d2ef3ba1473d997b5e2e2f23123d6bf7ac6c6ab123c8c2f411f53e8123cd61822ea90c153cf534df67f3bff4ade4d379a01d2be7d3f2eb82f8d78cb87322c5f62b921edf9247fe73ad0a965de55cdc0076a6e3f528a7cd8eeb18776486ae3f7dd354a3babad42cc99ce6530bf591fdcf4f1225de9eb015124574a885a270b832cdf3014afe595a6395af624489e95bd55a25182a8c58cb7eccac0a85d9c17d855d647e62e59ee11b1c00b56a else 0x292da5856b9edc5af06d7f1b69805e0d1856520615d3d051b60b7b2e7d4eaa0c4496227bbe271f3d7ea4777f9b38aee7ad5eb186f520e93121965ef70bf1f828021ab42fef0b0439201929e4e3104ce781112776b699a92e4651dd881cbe562509ab3751cd79a39acde0f1fb759f70575224288faabe904d5a284124ee954e25f91f94278b0e7bf7a8e25c0265dc6ef5377fbe3f83a4154783646e15b6147fbf376625f3d0af98c8e7f522fc34f176dba71666ff4b3c60a8010a58b7d8a5272e3835ff6544feab88de)) else (if i < 21 then 0x43970f45972c569758a016e18851af1ff661557829e55c9caa053065df0c2ab30e04c85ceb7adb76e6e7a0942628380f56d00efb0f408dfc563c4ff44ce7b0d1545f82bbc8ac1a2acf61601a057a1e7365e400a61f4bdf32e0fb63b919f20f7382b3862fe33f95bf685aba0085ec3b15de96801d454132e26c2dcfee78ef30a4371fe104ad7adf02322b2feef9c5d2361ff10ff9e632cb7fa868074ecbf34902acdb4d7060bae764ae9eb20b9720343e1445b4abd2da9296053c50697f20e8f394829af8ea10e1aaef else (if i < 22 then 0x325082c21235c8ea8ae765037eb97a44e1b39985204691be8ab84d96985c92187b615a5712f134771a9558ec50ff697a9c0be9d125362b621d2092e785b406e6067c22911208692778b436c74e5d05b799909e601e6274a9a9ede04283b61fa7f17bcbd2da5466e78eb63f2697854e8752b8c35c75cba0b0989566d8590344c4c78f247bbb3e040386099fbb4678c4038619e4015bdcf50d87b00f3fa952660c18b498f4ec43248a281828590c62b6b7bfcfeb78121d58c17444ef6a2a93bb5e3f92e8db4d6dcb53e8 else 0x318079d491bfca17378cb2dc7e393bc1f62aedeba72be891e86f1ff952babfec5ba37fca46887c110ca8d6ccdf959717db2d57644879850b6319ee05f8056508be804c3936da584dbe7f9bd9dce861da55cc61433fa66c109bbc1bff96e69eec81a57fca69e32eb69e3fa8106637a226f527304b92550fa9f09c7f9d901c66933f4d152e9ece92cd47aaf61ea5f72f50aeb15cc5f6c7a8f12b86992afcdff4a8064b3c54e1a20007e78669dfc7bb37936e00be2917b81e9818740bceefd6141a3702b72807a90b4ad8)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok8 : tested cfg 23 offset 8 values r8 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r9 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x234255729694f26f15b2180fe62c6e5c9cbacf64e5e93ab6557f6c11b5a6f9bcf4addfd7a511100d130dda47e1de26a5ce6e623eebcfce781b4ffd0879f4d6da24eca75c3b3a4a043a57e536b6f6c694b5ea51f71875095d37c8f552934d675e38dd8ee7fead495d95081dc9f6105b11c05969468e2225aa18b85e95164eb2f5e2d4f74a77435145621ee31e1072d72c29a816c2b925a48b1917566c04e08238f7a95d940668702f870876a0c15a065206d3fb7bd16b5a0e17d06ffc125cac73b69775f6e902c5a30c else 0x2c3c05f02cd3b4c74000f0ba4d4eb79c4cadea0a39241d4ff17eb039b59c48f64589825af6b785ef00027003c349a63ab89570a323b6a4cebadbc13870411163da07d0eee24ac1ac0506dddc0f1171caa627056f3f8a075863c018fccc6b118197593f929d55f79226e5d1676ef0f4b606a0fcc1e2e26092d8b08ba900b2fe3f2ba6f7509ea69d034721093a50e60b0457ba31b994a34386502bab8f64c7641aec28ad8835684eae0951d7758d14155b605bdbef7d8ffff8759e78d3ec1fb8ee12d2e771b158ef97b0) else (if i < 3 then 0x2ee27dbc4bcb101f0257379e73b2a62b2244547e297c83482600addc3ad662fb25abfa5b40c0952cb7c6afee39d575d7da3b7f9c432af5f37500bc476577684f2d81b0230e90d33e239efda6ce80b8b255cf33d0b293139e0c793435fcaa9d4a884d2fea47e75c01f725881f33c6cebc2ed607a49b7346eb62031e39e0c5155f9ccb04b78f48bd26fc783929f3a0521a7351a53f07f5044f8b690dd3c1952fbc1320a0bf16e8c396c60443641f1d19328c60c42a13e600f3325917177bf88701ff551312a6290f8f95 else (if i < 4 then 0x294109c8547a1bd385bf3e5846d587eb5717733e8cba422f78716d1809d284d7f529ddc30efeac8c9641304be72f18282a3ef561b671e25cb8f4ce6fb3c76ec941e7a00f6fc6a2d3ebc844a3803f69a4fdfcf2e143b947e07adc06367398217309c69cd780c1719ab37c0320567978cf2e59a0af4cfa320dcf91370b6581bdc317323e5b60488550b71a92b177e30f24b1b0e68960209f40f92bf5913da1cdd14e4e4c8c8c42cf051b83173b2ca23a73b22a7aabe2936d11b0beba1bb013eb444ae0eb4eaf3949d680 else 0x27f42cec7fd537c8b488e777043b738202386795eed9cf984d7a934fb68c0f144528fe6a4541d005416eeff65c41e332501437a087f602a778836c458915f7ead60e4e0dcbe67dfefd6d8c07060fca3ca9bb2856da8ca20ccd8505db66cbc8231639fd984860183cec589a8bd87cd8a5243684ffdac8657f30c2c8cf50e55919e73ba1af06b63a11c4ab57c3bdd9ce96765b9351621dd02f0f6ec49b68b129aabfbd2bfb8bd6baede8f0519edded1edab8fda59264f737d02069af4d50685631e3781ec4c6aa4b62de))) else (if i < 8 then (if i < 6 then 0x2c4f69294caadb2608240056080fe52e2816716e20360db7fcfde2342cece63776a961e60ca07c38ee5facdb1027dcb59821a49ce38952270151fb3b0138cc4c71c5556944034e707ba6727af48824b07539519ba3068262e74b750d6b697b6603c54bc127853a8146cc10b3aacece0fdd44c5c2244a4127803e4c0eba7337bcdc43aa884e84d50e3b994bdf92bdb80f0223d747736782e2360828b8a8c8377006afdfeabaaa15ac7f7da10a079e714194ac6610fbeb93a0877d0f0a33bab6c63cd83ddadfdb29d601 else (if i < 7 then 0x342d4578472d60d8dec36af5ed70d9a29daefa5e42c64c6b20d932e23b48247fa8ec8c5481dfb954b977e7c53bb594271e71821711df4c66dc0a05350bf7cc1a20b1ac276e13f0258a42ebdde274271e6798867a2aa0f5d6855620da87d7b2280d75c96c86f385f35ec2c313981abac2741ac43e6089dc533edfa730b92b0c7355eb7b6af757c660ca0fa3b6179ce93f026fbb845b62bd0efc2cb17a10eee8ed67707db3d0c1d93f0cd693b6842a69cc19f1e50487c5a3f95ce952a7d8ade41649e01f4ffc3b3ea72e else 0x3aa54459b56d5369c82af63420e14082be15b30c1da037fff076bc56891fd3fbe294f5d6512e0e0e1bd666047f8abff5d628a1b35bbd3159455f9bb87b9de6fe3e4c8a7d27718cd616784dcbbca60de9ed0e2e8edf3df14e8d23711a44e73d53e5a2e901a24c901b3819359a9f703c27c25ebcb1e0c871f1b9dd4f70e6f7a523ae7afd10a50726fd8b98ab9fced007a4482c4a3b60a2d21b73c4ce5f375a31556930301087e054d9574fa4dff0998a429a9ed5fcbdccc8b552540dead51959c5f7ce2b60a7e3e09a6d)) else (if i < 9 then 0x4382e95c188ed3778b49621545d492666d0d1aa8a23cb0a63474aca7b2aa02c154ed5850362f1fce37d154a595a62700cec70ecdec7d0c3df56658dce657311d52917e6ed07020301e0bc4515c0401445f6104b44beed0aac1b6b903b70f2dedb3ef5efb49072550f296738b723cef29daacb58b9c3883cf6f4b759555713a11ef4b82d6b6f0147e5f874bdfef944dae8c760ac2d3838fc92e1e9549675435accf6af29461caf84de3862cedbe221e1f1784dbf2283d83f0c158850ce13d9ecc86b12cf7ecc1c86dd1 else (if i < 10 then 0x3bd25431b3f03a6cf83762828325af5321407d2cb2e2960cac9a8ebd8107f52c7f00be02bd3de0e381331b5c5535e37f1b34f73b76a4885176d772e29d44fa1d810ffece55155b7e7885b527fa2b739d878ce7f65cd93a2b3fc8187f395753af452f0da422131107b6b20ac60ae26ebeb77e35a1ba3f1de56b76ca7865abafc6a95a724abe2b58eeae8b7d9d4bf02a24353474bec8b21fda31a330618b568ad86032a544a588b6cd5576df4dfc41ceee1d5e69177af6f1168e48da00c43b3c2437e04f1df17f51a1a6 else 0x209738b294818089dd7bf31650d7ecff2d2b4901221da0bd22b66a39bc829a7f2a52023606ccb451157001d86807a2f77b714a42f2d2106086dd3ed43db9eb5011c3ecb0d703e9644746d56fce2c286246a40278c42234708b1bba5d26808c44c729073d2ef51cbe4108201a084d68905689f36a24854c77575d195899caa5458a56d2c4a294092dde67faff1a2bdb1ff4406897465217efa95fb49e98a4df264c1d395e34b726f38598d89129c1a5f6290c5a575f36020b11aae64d88068f399fb3d75c277d2bf861)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2b9d18998e7ce8454a4ca33f6f629ba32ed4504bcad3dd9089bea843872b9b89fb56cd26775b1d000cce3200cef9df5286b91d85d199ac5017f1442d7437ee368ac86b3b8e92e7a286f9ac5007f50bb2685f3a20642dfd6d65b95d4a649c55170991b8b3e30663d8f11c7442d2cb95eaab2e3bfb121a46c7231d8f32cea9f47c1bd61b3a9fd36e7d49593e9cfbbfa2db2db143b45e42388d2b0062343ffc2179870d257b408e010ad3e598f212ad2c89babd152d66baf193e07038527d27073cfd770321eb9a23a60c else (if i < 13 then 0x32fb664a7e0b1e397f19614713fbc13cbd0df7179ebc1469f5f5cb83b4b97fef904495416770c233e0eadef9574a7159578f38b7596a500a9926a03b31508b62f62146f4912aef632fa0338a7612054870e3c47bfe9031999d6e0b690db63b1acdba1a6ef5522aa25b2b1125ed60cf3561a902f631a8a5ca2537560d42758d2f2fd3f2162eb4a5ea487d55e371857afbc35627c86666488a1a6b5b55233967fe2c056830e55cfa2e75f61dbe7be26c45f1f8a9502a4973976059cc7e9d65526a4c793790d2dfcc3904 else 0x3737f16c700d8874df24ac34c773690a3b21e88f2efd68d07db2c8670d553fd8c49e1e87c6b47be32b7a1d7e03d59a13d714492f4c1e925f783ec81ea9ec16ddb91fff6d0705a4b33f1413eb032ae50b68535525d316c3057197cfedee72519bcfbd88bb666f247e0f973ec90a113960795a5317fc0104f85cbc0d147810c05e19a527411c2dbb2c6e7c99d921f1b5525981bcd876a1c69b2ee8060001103a5778836051c9c0f64f8045c4baeacb924a7e0899ff6860c64a81677f0a41dd57a9e9aca472c9df80f63d)) else (if i < 15 then 0x18efa3be3d4a6d2454e92077d7b763dc86a85ca175e0bce829c82d3a3735a0ebd2fbd552c3c1443b8b19776036a5fa94a23da97a059521cfa832b13cb81afc216af7bbb67dbd71339bb60b058b18815a245c74a6513a04f36516220623a2601d5a7695050ba4eac6cf4b99967a26a8d9d236a985069d9e4976100e2a00785d5febbaaf4cde493e68f1cb8d641f6aafe23843442c7a038c346bb13b3b283da49cdc9eee247ce5a346bffcdcdd505268c92c663c6e3810885bf938b84f5b3589259a7b49b6815e2fd444 else (if i < 16 then 0x36472f4f180eb23a6e68dab0ee4183ea49419b68d12e5fde124651192d47ddf23893dfb63f5bd364ebf1930557eb7a124dd1564f2173ea88102ea2296d3c62e0bb35fd87f0b38216c0d9fa8728643edc4eb82cd2021ff4bd30df92bc2e93464f692e1341f57def039329a0e5bb046d160516361a13fcf0dee485b9234629ee286db20b3bd34a302bfb070dd07b60781b4e723b6955f5db2f2cb12b5ee3ebf09964a971619c16d176b26e0929621cccea0ca7a7189f7a6f933c7f2e880174449a917a0fbabb55dd2022 else 0x2ed739e5744112f3e956e030b9f3487d6da1e51b160b08595647dcbeb036a2235e5bc680a58494ae22dec9fc144d541614f12cb971e6197f9357cb01aeda167c183f7e8a4f87f927043b55a1fbc6e8d428d192b48205d4705a5beb7f54aa2db82a795dae5773dc8d51a825ab42949d344941ca84da276ca528bff1e60d484939244ba9df92c0fd5b26030b410ae2fd6fa7c8bd4f7cc736a2f00830054b2d335ee1f42a851f644495489bf038048240a74c3d7ccf1a4d249cc1c99f4b9f6a98f3a492cae1e38d86ef84))) else (if i < 20 then (if i < 18 then 0x192a35d5e9a8a4e2c59406ba4e159eee2580bd1ca61ca1be3b0f1113afe5a8296f351df873af61dad0daa03ae90d787b3959077875450af2f2a8b8434a317ffdeb466ecb66911054df30e08889798efaf6ddde6f256c0cee86a2ddd810acdcb6e03f7ba83c36a89d31f8fd5e9691fb00371d603763e351b572e637af71e65bb0737ed1252b0da8c5ca56b56297994bb0d288e1f6fe56614e56b7964b11b9c470c7c8466d99019548f39c90f538f4bb340532a521e6669ee91ee8906ae0faf0c32881c2120de645f51c else (if i < 19 then 0x40867c9c7930f762c4fc71b6dee9a091c60599a302338d819755e0631169ffcba8b9d7154e87a044be50da061ec8d5f77fd1a12d938ce04dc63c59557cdb1a57edea8a5c815a554a67060ef041826ad5467dd939434ee6e8140fe152fd774ba7d4389f9e2e1cb8768fbc8b404ea11e20d4fd395f069edd2f6e4ef28d9bddeca9675f3fe062f6f3b0d49dd04f8ca8f77869aa6f10bce6a902dffd5f198e78e11aabc8ac31f9677b6c056485adb442660044a6202d403bb0096f3e9f2c69ed4bdd26867db6e3c5ea6655 else 0x3a98472b0415132e6b977a640934456e0ba90bc597c4e9aff3742fbc36942322c7e3a6afa3b44c516aad0af0260d11c1fc51a9f6dd94ab28dbda14eca61dc4a312b8b0945222fb5821874538c1b9e45d7283374a54306f4cd8bd887677ad9a87627a8eb0892609e502253e82a6ac2fbc644cbd2be0048c87ac00ff953ca22ee1070f8feff5de34752006c9da422fe3315074135332b945cc437ba6706b83633ce26f0417492b3fbb2b59810a10e799465ed003ad9527054db5dd7bf6f43b37b8486dcfda74e68c7f79)) else (if i < 21 then 0x2b0ef64ed5a358afa6fe8741258b72a1dc6609fded848289abbd0912c5887e22b6d31c31b3f954088ca9748370192eb4d10b22ece6b635b3fcae76beb2269418f03ae8b56e6c4db8f56d46bd606e8bdb65a1b0a98a676b3b2fa4746bff4c4e7427b6ab85656892d2d06571ae1ff0cb0bfa2c8a71f35484f4dd66d8e19ffbc9b70f94f7d7e2641be134fac78cb29853462fe39b580d392399f2ecc0ab0fb2531d795205895375c23f46acf29e56e8384b6d8ec0f55347d52fa4d4e86619efe2a1f0770f379f79b445c9 else (if i < 22 then 0x2a44f9b5368a6795cb011b3354db25cfe58895ec09d1a0394a4d596bddfcfa500f0d1fe1b3de134457cd5e5a609e914ded17eb2c643a69cc6e72105fa32e8c654342c22d2ff5bbbad9de55d4fdc5ac384f67eeb228f7a6a9e5e81f72691f351c940576ece996951ff420d0e8bf2ffbecaa4fd0b6f7b86e417808f73e6cdab1cd6187f09c319e5973521ecf18da667fa0cdd58bc33b0400d6934778c9efbcf376952b77306c24664cd7db8237a1020c42f1b9c77248b6eecae9f99e9d936ea7cad18a467f037d148530 else 0x2de8beba17cfdc6b5f53a57bbd2d47f7342ae995f59bb843d1b80978842981230f496fe02f7c0151506ae92f7205833074e4606e7a14a8134aaf284604e098e7ffc0006bf8dd220823608c51f78ac51285ed76caf5991b2c417696e385e676125f49237d466b95c49f608b13898876fa5329c197b2cbfb73e11be9c4aefce541d3479237958bb07b183e3783d47472b3fe4fcce682735a026fc01ab02a32a0088c7c9ff6920075c8e067cd9bd8ef8dd0f227bb6230c2e2ebc77c2dc1007991db5cf2431dc97e7cddf3)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok9 : tested cfg 23 offset 9 values r9 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r10 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x2ee033545c0aa24eda7abc58ee221ab88688b8e664a8704862b8a55065ccf1f9b811d97580ce4f289ae4819d9ba746cdff4663421ad85faeb5f99b5f11e78c5fa83432288481536248729ac60d78488f7efe190f77d97447bf6d0dd38e219eee9e07dd403ff7281d4d64905521dbec9c734208f7de9cbace382efd1b579d0d09938c8a2c811ad19b401793b310f19ac0ecf8ada7d23136257e17af307685a8f4399c3a2bba85a60ddf563a11834c3629cd9d6487a245b4eb772c27ba1267f5325ca0781541120be1c7 else 0x303afa8e1e6f8a61a0e671e33eabe5c62165ef9f08c7c02f37eac67cd44a7f668b8a9ab5710324d63044c3a4c7e4ca9790ae814f507f83104f6b1fdf585b5e71a1326a54d8c1ac74266cb28d911d6221bf5802090822b49f781255ab6403ff0b614169d803ad6e99a116248ef01806cf6094728af6692a8248998eae05303146df58e6cef3456a2cfe9891f6182595008c5f496dcc44e11f703146298c8dfb87efac4a53a5daa9d05359c599b602993b26b8cb014e6e028cef52100f310712e135350ecf217acf29fb) else (if i < 3 then 0x2fa1a33f1062f884b9527c5bac24e62b31473aeee77fe24c14cce35deaf5f21e3fe01ec84fb6e791daaec308ccadb7782ee6d4302643aaf652e5c4d40cb0678b282c1ad510267b758a0d3d1787cc88d69c2ab9111ad31f5e1905b0523e538423e1bed1612db7d6084b3cf436e307dfd19c14fc6171765d51aaf87b7c3529b795a922291f10a6438f1155c610f817580562aaf23354dc24f9504df8790e343b39f3a0e6229cad15e9a57901ca9d7f8a5b4567dfe5a8461014c1ab22041fbe9f2e4e9426d148310efb0b else (if i < 4 then 0x36e4f8b49fe23b7656806a3478ab16a91618e43b983374539a4741510d4e4dabad4d5e567aba0edb183b1a9fe5eb0adf5d131679962869a88ccbcf10dc6a5566ad2d8decbbc8f355792081e042eecdc3a3d62740e898cc4ff111a0d92049ba1c019d748bde4519726cd8f6ad7458025b130291a21316739926beaf7fa7cb7868436997dc40e23efb7cd8388bf71fe91a5884c30043d838c502c21f003b3433e0b50a33623b65f2cb74ca220cbf63a0d9ecf60f80325a5bd5429e38d46864a8b707417bb88f1a68fe05 else 0x2af25675df72f9add8f77618bc54eceefc611d3972d6208f65801373ef81c61378c246dbf1e902f1107b2cd6b7d6373a0e4baee788552625307331db83bcdb7ecfe34c0c201065552341524172fb53797553df45cbd4f3d0576c87c1050732e8854ad592451c327be401df3fb08e05141a01b0d0eddd4a80abe4862b2a0ae993d2f942febb39c9094b2b0c326435d04d27dc2afc75e338e3efd8903b933779b132455417c531b4760e936cfccd959c0d39730e91e3f3e247a9d8e302b4fb5f0c8fff236c30be92abed))) else (if i < 8 then (if i < 6 then 0x2a215f1cb34f56e2ab612fc2cf6f3edf1f140a3f5b60b899112418609694033c4c1dee3a67800c026bf1f1c8fa01d36ee8a9c4aa2c0d3169b1fd2b8f5cc175df69b869c88be4909e8ed8c562b45afd37b8ec4a912343bda439db4ff312547fe13ce42003bf58eba8ee04445a310b27ca6f81cbe013cd0d13b9e15312e008b58898ca10add545de401dc47f137d4734ea2578a695eb96da6565028987b1b1dfd23eaf116ca0942f1302a32fd991c464a352d630c00a44d01fc4b3596c5d1a45b6f7184ef326e0ffdb3b else (if i < 7 then 0x27f5d0b5971bbcecff7e79fcd92605f0b6663098a6cbdb31a84042df70728bb433d89cffb56cd9babc6cf038ce13008f179578788b30648b2159d8a48721eea12f48f7b3583aef614efa96a242519aa5da813b69df8f84986d5717c0c530fc6bd4b17f76c39260d961e433b71783ff306a4b365a0b0f099849b5a34a53a1754e67356e58ab0f115466757a40d718435e05775d36f4fdd57ace5a542c159278048fb26daf36acecfd745885523844edb950ce640091a496fad770ad50a763d2e5d0edc34d0e257bbf30 else 0x3528727f3b3e2bac0d7f8a73fe8bb2807500954d3a232e7a5b985a8d9e9261ac32c4b8c26a9114fdcea1c780d3c23014b18a882659aad9b9d584a9102eb6179096e70068ecdadf46142e6674e0c02c4861f3fea2ec2b16442ef1fc361d5c5033d31efd4404d36f517d712b9c01478b8d11d3f0cc192776058d998b617186d6b94b0c7c0a2f0499089012848091f8a675e698c2a538edf9186871c60bc45a9b5e4c635cf0a2c516aa0704b163964876257b938f6db4d2d8d5757b199c3a6297ded90cca22b440fc7cda)) else (if i < 9 then 0x297b6ceae6c2a32a437e6707136e5a3c1db82d8618a3cb5cfa9d325839b21c446959d18bd2d8a60694724d35245e79fcd9961cc4a6e52b269e5db2d081dfdd7cfd434140f7c7d29321fe067fe635226c363eeef7a2ec7e2a965fe1bc53d43a9e6b2828c74346b7e7b73d02af50319cad04b29d41dc563865ef6e0e5856b7ff13e23186c51d26ea76e4bd808a2ff58b8ef4c44bef90e00532ccde7a5ee903ce350bfcf2047b0bdd6c9c9b60c8d5994a2090b7a29200f64b036416dd49cc7eace9244cfb14c2118aa181 else (if i < 10 then 0x25bfd97e71de1c682835d67f0f81d755c1c7b0af05a74c7c9edfe09009b79154306b582ec675b9976089375736d2be8cd330dafcb16749aff42c9139070ff2d0b64e02baac1e7919152f715bbda5f37a65c6bc1aff4643a5f8ef8641234c06f22ec3582e561cb54931442642308f997eb6fecd1b629d9f35c9c377ab5dcf3239f853c1897d8eb8b93fc1f0edf62a3a493527548688f50cb82d48e6ac55a63b8b652d0005dcbfce5da03df05e73c1c89ec55c4eb3efa598f851b2c8488d4132e8c9913338dce6e85222 else 0x2e169f30a7e6cd0eecc342e86ea4fbfc12de62b4c0c98d9ff1ab50726801f51e8be9b31f4ace0c848d5dfd9ef4e5e1723494b576882be62f3354c9e5bd43c54a92141b3e8f0c52e460ea060c21639df8bae52a2afe2963b3009fb97b096ecec9cf169bd8e635593cc69f82b1993d1f666ecbcc6070890f35bc6debe60d2980a3a74f3077be5bfbe1672bd482bd39770e68037989c758cb441d47340c6efb0c4b3ebf4d5710b7792695297d14d88aa8ae34ef4b27d8247ccaeee7d28dbe001701681dfc53314b2b0932)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x39da246877f3dd574e0c2b5c630801ac7039f9d01b4df24742165dc5e48127e9268c6cc9f0cccdc967bc30f1c16adea6dd5c4c7ed811e1d8b460aed578a3e2d823e6f443e704841fdfa13955a36404b6ea3b550febd5ab56a7c32d316272d37fef3f56a3a22c2bb65e3be6814d4aedf48625615b252582fb0415fc730e14e3d8695f8ad8f131119d23eb267991826fcfb8ea8cd11b6c6f5789e5706ac24e93cd0ecc37c6200a8679347ad4824409265d3e9ddd125acd1bf4b75ce3888366110e48e55913e3825a6651 else (if i < 13 then 0x2ca4cd14b970b9f1078e3eba7c74ba67db051f10a13d3860523107d51216567082ef894741d2a9f00dbf06495e78d337db630396fb394d503fdd95dea373a82ec8eff66cc3a9de298bbe7c371c14328a39e79d5daf7504436c89405d4b36d7c1d309b5d374898cfb76ab59e303def615064c17c31cfd344cb31ffbeddc183127bfba42aa19beca638a755cf6da81739603e44f82197e7b718de3f7c3724ba673a521cb3d2057780bef2f04b681d185ed5eb6c7a667ca868ef0ff4439683dc0aba56a29d524b05ee0b2 else 0x2a715e0ad624d31239935da5e98a35a730bbe54431cc06379f66aa0c83e5cbf2a50f32e7e8ff0da49138e329afda462b61725f3dc33d8b939b0197f2b05cd98278761e9417da8db99c48f5368aedb2931c2fe9aeed77be25138269d8d870916d3e5548b2d4da854923b0e1c4b84ffe9cafdeda893d6bc7d1442516f790fc78c0fe6c95a37e9683eaa6b2dd83f559e2b75e435e0f2d1ac7fa18959b9d8b64447833a71f1de38f10972c9f10d4548819a043d355dbde4bbcec483bcab9715ca0f98097a7b6be4c8ae030)) else (if i < 15 then 0x2dc7c6d897bf3c97061d65d841d671e62ac448da626c2927dddd61a7f0b44498f84a51fac889c38777caffc9677900fb840ea665129325f86c381056bd97b1951daacf298ece05889ad495a058f78eee2b783253b01ed048d54a5c4ee99530ee3a80fccf3f01c9ad11f4af3c3847c8acad288161e94fa25ddba2dcaf1695a5abf099adb7e249fb82f272e743a6cb9767a60630d031453280df06a96504d7f2bcd1ceed1ab49219bb36bd43251762dc4990db3f0224bbe6f08ada826c8e6941b69ff3f0e8a5cf4c672d else (if i < 16 then 0x2f9c77334602125df2d5a9b0620a7effaf646d78c31b6a7d594309e4b88425314852eb8fcea1996f963ea72f473dac119e188f33e2167ce3f416cd0a7d0a33c2f15579201aa9d4c65aae02dfa6d1ca5f2aed70bcd852942256f4bcb413c14aedba0a060a12e29c1d2465ae120af69f4ec954d00d14754f2c4e09c3ea64950bec0286d4efdd595ee118e988681a7f129d110de94585b27907da0a494b05c58514ffa55f55161f980ca3e5e00e110a2d7b616bc35e4db3811345d2415f25191dbe96b32928252c569006 else 0x2133655c1b1ac6b9571a17290e6d847e0b408df4185a87c1f4cc10d2334c3a851ed710f4c04012740fb6c0a20ccc5209e991040f6b4c898f4c96ad7d2f73aeb37abec6aec9a7ce64d8a87eb3b0527bd004568c073275167b2e52d91db9e5bb53719ae4dd5bd310dc00cace9487d87c97f05f0ef5e295e3ef33aa6c023301f2fa7c815a3da1facf5c10b36b74be80342647abfd327de0d6e4c74f38dd280855a5dae2a612d4a5a8abf63198478867d96159f99921e7a216bd9af268b9bb0c9217208bad268c16e6d93e))) else (if i < 20 then (if i < 18 then 0x2458e2688181b9f6d1e682a8b2e7066ce3f5ab667bbba873ebbb6ec43b9109eb073baeab5597c48046013b3e640b1dd6b85cd680611114fbcaa25586b6aa962016f1930c72b1d32b676d7c115687dd738ad6c054c0bba9da70af33a2f98776d568a8b64ca2f867b36854f0503ee2da23d2789af16a483a8211fca0decfd8e6d99389686385a271ef4891f29d31e8a7215990722eb7bbcd4efe2f8f64b963437ad1934dc9063033ac6e33b0e6cc334cf13b2fabf16e249b9020cdac523e5a4c38ff567f8f9db4d371c5 else (if i < 19 then 0x33e5948f5f28a76ff8ca102d913c7dfaafa2486601dc3ff734889479dd17c25e857e8af3bbd0e05d1c3d04bb5d4291e0e5b8b3bcf52c342084b4d7ff28863564bccca2e76d684d6401074f8c7fb27e8fc63b64aa476e2886af417fd82ea7f8aca26807ea50dac70ebe045038ad0d678545bc503efebab084c746711f23800acce4cc8271a887db717cbe5f3097d44398a3a8b2560be4686bdddd871d9ca368964860d7b3fd3721e7fa66ac7581541edcbb9db51ebe39919e01d4b5d28637100be0f3a9802c34a3fda0 else 0x3298e22948fe2fcb8af54e7d0c91bbc949b3f6881cfb6dd48e585ff6912c8f333e8b8fd7d0e1e46d014f51b9c3611821632659013d9873439094cfba928c99a09eea0d740ccc0403e0fbcc9186a0ab53485184b048380070db7ba450fd816337f38eaf6b251ac39886cc83eefd8440f1c433ba895d5495f0ac12eb79d4041bb9c0de0f14c9358690cd649cd65b17b88d98672dd616ddb1d382f29bbbbb3b6e8481a64099b057532bd4ce5ed23fd217e65741a571389b2354277318e219ac9b6b4418c1fb98382d2848)) else (if i < 21 then 0x403565eb1061f9681fbc580c8b73a2e18297eff0840a16b264a613da7c80d952326c9360fe2e33d3157fffab3ebe7b065686077508003d727f237c63ee128039b36ff6d2402d08a276009de20e0f49122ddc603416ee337134fd4b8b760ed646e8f70810053572d98f4b053b8d9fe5f59dabb027a604ce04a3629a02033593c98e67215ad94613cad275d2a9aa188d6df0d7ca68b73b092415569dee05dfa7a5910fe571d38b05d8d1840868537933c032fcc72f129148f8e6945998519ad7692dde0448474d16933d else (if i < 22 then 0x2d774332bb2acbc4f2ba1257f9ffb3eb66a43632c68a0400028a7d5a1f87ef104e1cbf195696fdef784bf0d8ccc3d9fa1e8e8e196d19e2dce4436162ce79185518db9253518706d42d6dec77dda3164d8608ee66e1ce01212cdf9af1deb7a330636f57fdffca9857021fd5c87444da382b537cbaa7dc19b3b11d1876ba3d907771ddf0f9c3f71b9462e17caaeff27e1d01e9b48523e1f6b021e9d8ef34ce72bf64d41eb3f1f6fcd45229730be436e3a86c6815204b93308162ba2786c136112aeaee6d64c9c6b805bf else 0x2b0677a9e7c3597bf05dc8846297b5b2df4af0c3f31a1b5a5a941afc6ecef100c432885424e97a6459bfae043d9911d88c862bb93774931bb7a3790e558653ac58ed096d639a31120559fb78bab056f2549d344fc2336815c4548d89c9d9549cca85ad53e824dabd49be42c5cc7de997efada0b3e218f2628e7facbd7fde719979cd62842fee4bcf7d59a21bd432f8615968a926152cd84e03b0a066188be7923ad90e9dafe2586821bda84e4e2c9cfc22573f11982d822bd671e7c16325737d353a8581691ad0ca52)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok10 : tested cfg 23 offset 10 values r10 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r11 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x334d993bbb3f8fc43b6af86ba6b9d1ae680db050f290ae3e85f7b327b578cfd27e69ab5f470632dfe3e78e02ea6f3125465adca3335522b46c0a12e22487e2d558d5bb59875ee185f41264881a44e99e21c2c3a306219d033ef05125dff5d891274bea41b94923afd03e4d00a2b12b2b75e92abd954dfcf1508753685e684481b4fbe5f3ba0e5b18e3a311b352b0d2551187ac7af5ee0aac51cfaaaa5ccc14d273a45da521db5256601391f9db39243fe2c1702491fc04dbbea766f46143812cfbb1461fbbe898d7a0 else 0x2798e7e5a75c2b01bae3b9d22c6077ebd83ded7034b1f0cfa26bf7d7c207abda7550dfc898ccf4983f0d59ad32f6ac768e7e098a8448d5aa03c59c7800553ecc8d32616abb9141837e00da87a049262bdf075fca5606582f49b4006dbfd414f7468d874cef47ec07c0b25a3d6a3b26bce5b371ce58cb7a9ed6972c136e4c11019003a650549cec893e6250a93fdc60c472567e8cd259132348211853360fdff5af56443159ec4019cae5f5f0820b51eb6888f658fdb784be0b7978d4fea9ac2e40598e99857728e321) else (if i < 3 then 0x38d082b914565432b8cfa28746f358bb7b4a65b48039144b19128ec40b25cd8c90bb88d440ae5723d804bb82f2ef74b9b8089f50b282e4471485256fc260dbbca588fff63b5aa66562ad401c61b77e7243c954e60aaf9d249cdc4610e4024c5d62428dfa3ba5c5a6104b2c7f65499d51ad6be90814adb6fc5733c47b804a1d081f7353a64de2da3790834ee28832f215c8553ac420962b43d780d81c174054d4375fa82cbf1b2fa8b755703c01fef131eed55f31d6a217da97a1353f1084e38f5746b0c0c5b6e4c604 else (if i < 4 then 0x3b4f0493e1781882f3b319d05b94f046ac179a4723e8dcdbe8d586e4d42f8b2d452ec926afa04da664675b4da051b72050798be9daba7fa1e554567bb6b189d71f5c8596e8fc2a8aacb5d5405e67c02d3ed8e8a1847bfd713a003a403987daea0f1a077d0c1d4a1476c6a9551ff701358e49a0a1b2808987b4b408f156137976d60c2db015c7751fbbf46d49b6d980f6f4c0f874bfa687eb9ad404f4a12fd3b21e13fac09f1463b3de229092ffce5226f94604e41ad80ac23d549a34651483c1426771570ae18ca948 else 0x36e0dba124d2b6cd8ff01260c7cefe8707cb85c995d624718ee02b82b9442b1277cc10e98614f8cac896fa30804d1046781a38cfe3e45b2e961de8dddb4a07f09a380a22ab5803c9891e464dde100f996f0de3cf396b276204ea315fc0295409d31755ac30ae9188d9c0f2c90ef9a9c2f3a83fed389a474b3e7d233de349b83ce1584ebe86e388bedab1e0e0c28804350c7f53d43ecf720ce349e8773784184ad387a3fa5c3126db2a60e3da5f482775811523e7a4aca013e9e0c31e7832982ab8f3a4e1905ece3acc))) else (if i < 8 then (if i < 6 then 0x2c04b61757d50f1fe0d7b3b593541b429e3e4b2d500ca4897bcec1b37784eafa085b38d1d5c01906c9ccdf32b0c6fcb7f22bc130729b123ff674bbea84dbd7b3de8e4b040fa435293919ef92a0931b3b90d4555229f2e605f3a009f99d50f03923774175464fb5f752a2115a05671ccfddb6f2534850ab4f6a759512b8054888e298703d7bfa2a95bb8aab94dbca34b64f5d55cfd1bd8adeaafd5cded4c6ce8e76325a8d83601e334190e67459544059c207c94df407b9c3977faaa6e621fc766df628f9f33975a059 else (if i < 7 then 0x3580e092317505206bde10d4274cc0b7756c9b7934831d9b81f07b23074f00ff02a948f2ad51ece1850dda18bb07c2f1ad37a3946f1372d2f9248ce1f8bd22b875548153572b22f331e3cb0d44bc067fab5036a56ee9a414797248ed6328f625a6767ddcc418159dcec0dd218cd1428eb2e7e9a6d7896a09d357f5bcb6a25bc66d29d6a2d14782a9f4fbdb5bf9fb07245d1f48d954dd058e158ef83da6e93b570033f4cbe6d48543167bc1842d575dbbc370086866cd2cff57895fa0972eecd3c13b7c39d2397620f4 else 0x2c46115fe314d4c08fb5a4196f3c53d9ba9f3d626739dbc553cb9b615a1617e5624656899f4f822e18f4ef633054c8a021ee788e71c421c2ee1094c6b59bbf65a90f339e30f261430fb708c837316cda8f1ef93d6cb028949a6be76f5cc7d011d36ad4fababa98fc16e7036269c06b2b3a133dc92c2a3f6b274836185b2eb7d7e90383129749dfb0588e266ec47e258e18dcaaf29c56c9e58ef1b7dacb182afa3bf5e4ef84fd3104e00a50dadd97acbc19c701e0849d6336cc76307d82b0aa02bd4101a402b9c3ab96)) else (if i < 9 then 0x3afdeb73e3f26a6e2d2ce70d2569180120d66499d0bf5e1278dff05540a2aa0b9c504331420409f7ab5839368466a1ef750623f1aa45ed243f04f66f486d74811d2148233eb16427937def23889cda7a13478a15c012c1362d586efa2a368a49bdb8b4285132ce838fca074423845b0fee0dfa88463b71cb5c4b9d9a991a49c12c45da04b9c71631720bec4ff54a096c2d13253db91f0cdbdaf6ccd1d56d9e16b452e6f5df08d0ff5130d4cbe59d11ee13f0a2da143822715af2ab32e84cace314c0df6dd1a5271dbd else (if i < 10 then 0x50211629099c1978f516652fa8412ee2226929c3734513489b81f577d578b5830c1c6be6d16e6a4dc358952e7a6febd30d75a13472ccdae2fab4c9aac18134882b9290aab98686ff51804cdd951bdba330ad29b75b91f64e83539e4144e6b760ccb96b63ba13a5ac3d56cb6786b786eb362eba671f595d11f352eba9c9626a34a1400a61b2455e072f324e0490f1788d55f8bfb8f01c91907b11a77f9836963b1f17a7ac85786452e8adda63d9b4eeea663a14962590d4925e4eee5f69a10795ccf1b0abfafd6abe7f else 0x39dc26aa235d6fe638c346362a128d25b0b1cd4b0b5d6ae815f5ccf5199894f0b47000c810236e28baa093a9909d5abb400151d2698ae476b9cc88f62d61fd8dcc322866cbd3c3d02dd3bcc0358ff033d27fc59ffa0ce5ac1f986bef473cb579a99030692c65ee354495d3f541c107bcecb2972d11d547dfd8d85cf4385ebbc90f5117ea33e6cec34da84d4dbd9523053490df7450ccffebb948dc4433d47220f9a9ef8a4342313a744e0e17872376d9a00787836a3206a1c46d8f02b80a5c50de573e56959aafb47d)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x275cbcf5e88d3adac5330e697b45ef98e57b49356d6a31c26355040346f09d3b2006e706bee74a435b2b5d2ff4870de2fb2ce542f766cdebbe5eaa177622fbcdf76cdf6f744616c978a34bbd8728571adc9dcec301c18a4387c8591ee3780a962d742e9d58271d41398c997115c93de7176f50653de23c29759764c340711630f6be144a7784a3ff65c1d3e1b36ae3b321b0dad3178a0688cbc119b1e83cd10707bb4e56edc29106d7b9786d74c591ffc590c9b0d2c42e28c16199f4fd3bdbf4a3e5a49e0cf50ff3b7 else (if i < 13 then 0x2982e01790ba1501795f0d69fa5bc00c07f5dbdacf27cb2d004e159225cfa3861d192cc062c324c2348b637b2189b96667911ccb776051a4fdc1937d14319fbcecd4c96f31d2921686c2f581f695ba872ac0e51e96f9e222be9b7cedd05b34dfcc1a97140dc44dea445788d55a9fd56db19faf7f34aa7f710c98035901eb1c5ab5b74f364ff7118db2d91aceddc71b6baaecf6caa08641e795f58d9c26fb81fe21a089346e135a9d1ea3b0d7f94dd63fbd0486e1a44822b1b3c512d48d762d473d03d8a91c0693d980 else 0x2c6ba322f07a58a3224ec5f9b1eca7c91bee6e7a76d79229870dfb73812dfbbd085844f06e2cc572cc708a1c78374676b72ac369f68e3516e353ce790325c9f32bb6ece7ebea36462ddb56f87460224050fbf672d67d9793f5a7ecee2e19dd7cfa97312a4fff17f00451c663e8bfb50a119b98b318fe351bd907709c727069563480ccbf99709c9bfbb642e3508f10105fe694b0b0b024e45bfd9446e6952f7be7a46997afe9c8db0ecf207d3c5f9d45bfecb33b63b9817f94adf279f465740d89df73f1653374e857)) else (if i < 15 then 0x2eac886aa1c74bd4f2b76b463f64e09b21caedd20cf5b5469b77b651bda13880eda2c4a4e89f7a216652ab8ab90c183d914537bf9eb7c1a32ff890fbd98f3800a87cb74c32b9eefffe51306ed5d3f40c5a09b670f14825f42eb4791735c678a05050dabb300385751eae400d146de57688702f48988d3b95499723e33d2f74392f940ed0aaa1f229048698d77ff41806bfd275a2c73d3958083e537ba585f36efefdf89d1ebf2374708612db4716fc2669e414dc0c17e33f984d340b12f1a7290bdbb619b56bb47b1a else (if i < 16 then 0x2cdd3721152c2d5db15f1d42fa5cb221aa77f75811b5834c1b4a343a779078d0adacc5fbd8ab93838f7fd9243fa13e6487aac2fac41bc413d4780c049b09f95a66291049d003cedd8c88295e156eca76f725f33936d4b6e22c30ee78a2b419623806d3b2ee6af4c2587092e29f7eb99ead059805359c0c2ef41ab009fd14f2e4bd555de2c5fd8f5e25225f047c469aa7fe7a7f6fe02f1c1b83505414a752f55021d00149c71b624274651a7d45841c65a9f4737decc117c616b1c9a4e413ceb49e60f0f1a3786bb853 else 0x3413c0e4b5789df7b0b698c82598f898fbc3ce1fee2d2462560efeb0a61b7d5bfb9ebfdc7e51a7623dcaa06b84e3156668bd173000d0cfee189613765d08741747ac639d270cd236763491bfaf0ed61fbd3a5f7d9cc6c2a80054313d7f81a6084774e318c4f7f23dc9cc7f6014022a68dd5a2f9e0f900b3e9225aba0ba658c346f48181f6cb17f900dbb11cb52dc5f3a172e7f7f725b32ea3431e82bd352ba6becdbcc749c776b81570725a4aa0fdb9de06ee8106310345335de3017068f02549ee42cb70106f03c49))) else (if i < 20 then (if i < 18 then 0x412d58ddced7dcb6ae3ad765a5bc3883ad21cb4ceb9dbaf8882084f9ede6b996a334c2aa0f3cf6c6850fc94ac3ff27b3a8944aee57cb92cd95b9dd4ce9bf1e973c462a597a1fc72bee7bcfbdbca7d6d4e6f43f0ff93a331134e5e7b1821ea47264abfbec22505d9aaaecae581a07e1d8ddd33bc251af3f1b6e1342a6ab53051b47bb33e99010dbc7ff7e4ee4924dead0f442dd31caf0542e410138eed2b73e2cb8566d05ace6a3c1ea93ce8c50ee22e4b4ea50da3cc0b25518e3ea0ab544873d47f0b7b98c8656f17d else (if i < 19 then 0x2b63903d4d845e5d3102c423b476b74af7f6ecc7ed611b56c71b9e7b25dd2c902d4df052c994bb773caf6f279034b78daac6893f054bf26e9eb40769229f3ae0d6afabf949e3bd071f050199a4e4ce080178965fd08da50739ea1dabcd415124571e8df13636f218edfe66298d73bfd1c8efbe6e1084d3a04bf6192697565f34dcd0ca8f330642659e64d2ba88e041e4f9f5f2727cad3df911fc4624ddbd5f86e6b6434e9b5580e1b81ea1c2ef993b5e4b201f7206519b8213eb5cb9af18f471099c449634839b80ed else 0x331cb83b52b05990ea9307a726519fe634c9ca9d10c9bcd779d7d368b80531993d2e8f8abfacdd070c1fc3eaa394bd42d54cd1aa865ddb65a2e27d4f4ab4d84d443b12a0334dfb0c82d57cbada506b591ebf139417a70a998dcbd3e8ae0350d1cea55db1f81326a51376bb325830e4bdf67eec961c5f7b4e3f629b1723ca7fe83a750bd12596539ff211db36a17617f6600641874086d655143efe93a4ded576ca85ce0361de9f412b1dec245465d7fd6f872ed88cfec039abac0b0cc261b8500300d37b9c6600d5ca)) else (if i < 21 then 0x3ae8de0a84980a72a2de6dfb204f51625cf2e5c2e8d30da647a2e420d48f49b946d078707d72ccef9a2aeda663266e77821a88479c1e7b328320c1ee3c9cb80a13298e47f78782c04781ed2a3f5b08bdf0a5aa26dd876f2084e7cd5ef6bebfecc12838f8dffa95fdd5de9c69f3eeabdae1cfa39668ba9e5e64a1b0b66982c835d0e1c93a6125f3a0f5dfa813134c5b745e398f9421512b5c2f4f7e9ce013e338d1e22f735f44c3e9ebbab24625e026fe59ace1192155f40f64e4edf41fff3ef00b16a2b765a964b5b6 else (if i < 22 then 0x2ffd896291ce91e5cb66a90c8a064063ebab93111f53004b9c6e8878dd610b3b32e672750f9093dafc1878f51c6af17632551bfa0a119c72c4bf231eb253f7de15cc11fb4b8405753210340f8b527b1dd76cc87a5ad5fdba50b491f6c4122fff4d215cb309f9240b47c5f81cda31609be972c001c65067870c93726440cdf853e0c3820dca63fedeb02f42ed3381304efbd066f9ad55875dfe56142aa6712a7b929f464531ec2f51138e6df0eebc195aecf9026056f5730b0079f4d23b621ae03c936ee4240bffed1e else 0x441a5d4be731d734439aa40dd004e40300a744fd00edfbf67c6cd5d806faa1b2b42252bf4460e15a8757944c6bd75b24e0ec9f03acf7fd76974cb873840ad575d6b5db8612fc55feff9489e306cdb7437595e0d042225f697b59f595a9ade91c8d093ce4d92b53187dcbd662305b71c1bca67aae2c17d9c6dbf915044fe1580def5c4fdc8f97b5085851c22bf2ef147827b9d76c1fa8d1c056df4fa563e18fbe6535938a12e2359b072a19ba77f7b5c1a350f2e4229ebb12aa61025aac9882accba18e2143588ce9ff)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok11 : tested cfg 23 offset 11 values r11 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r12 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x377d8a24497ad3ebd46b773a934173db519329dd7bfe3500140538b7f79034b825c0254f1e85f3682e2d0f5ba80fdcca1c53be7fc0f862b19e58575c1c00ab25c6925508f9e87bb643ce59dd53c31c3fb5889aa520d2083c93db1e9815f8c499e5555d33231f1030df50a21600c322d9a88209f7d158753d0b0753a00f52f11dd007f4e41dfe0e871048def57f97304b1b0f95516a983b5ae5c57ff02c398851c5e6d7f6e055f2b201973a706d83aab1ad93a06e7d5a5d4a96c2e0cef2835ce58a15dddf6bf4d819f7 else 0x35bd5f9d46d7ac448ddfe971c1526f8565801c11b300cc1dedb1fbcf9f23fca639ca722307f98dbfaad0fe13c11867c4b2bb6064b89abf6601180c081e95628dec9caac41b996bc4a710cac89f0a1ff82c1c5cad6945406536da2a58c496bb4c359c45bb47fd113042625bd6154844d285b55b93580f9ed770f6a8c2e2c59021d55deecdb8e6d9e0f1d3f51a0d1f0046d6e753119933d811c3d89a39573cdd39e88b74fff11f45fd3eb2334cb55cedc6eed71a9cfd8d74e06ab3b3e2c0b58fdff96c3ac29f1013c3b7) else (if i < 3 then 0x2f4c6151e8b32d9aafe39a36f6bbe11857a1fd3dc26df0a60710c5e6ab67f99759f8818a29c7d92465cbf3f3674c782cbf5af85dbd871becf2ac30743b9bc40f3183af421d51a3cc07ccf07fcd133bc0b975638da2f3223a83dfaa8d12559ace0da133c5f351e8951c37c1af8fbde7c8814c7fcae1876b35ab62476a2c67a7bdeb8f509d762dc315c21c12645e803beaeb7da5bbc039ec728c6931a4e5e58ce41c666a2d7ea25c6a3e6910523b3dfae83f410391ab1de2400f7d09a31ac2d1c191ed1156f5026523f9 else (if i < 4 then 0x2f9762ff15185afaabaf911c5a7cfc789f036abca6f4b70a5ed0e15bc1e900837e69f3e597dd577debdb01ab9c232c57cdaefc7ab09bedfd412996c9e3ebddf4a03f96546d2358f3cf84e8e8df3bd088188977a5a6df17592fd645751e0640e49a28bfbe20906fd9b661a97d5962c85896d049c08eeecec6f011fb915b85e51900aaa98e5ca67196b6ddaef03f02f99cdf1bf2b23078b8824736f5f368ed54601a62742bb126d06bcfcf72a279a96b8f4cd5cd25d1b53b708263f70ac9b3f396d80d9ac2c7037ca6a0 else 0x35fa8eaa7ca7bfc5eac8299384fd72f891163e225b7fcdf62f31531e68ec7440e62ee37ee9b0fe8dbfc66a3c430aa4331dad35210067834a3d5c9f01a55a0f1aff3252a6c7d3de583d57d7315f614a1aca7a6a31b452d70e7934342b1010cd4a1d8db60e512da9cabdd77e5b9860052601586edabbc837158bb04e84e3ae6a203229f5d605369764ea04e566049738e2c1178e79cff85aa1c79afb109286dea9f8fb7b58bf61058916620e1c8557259b63f1632c25de2dbd4cd200ed48eb6cd9d5785702868b5fe963))) else (if i < 8 then (if i < 6 then 0x2bb5e5b09ae5d3c0ed0c8f9188b6106619657e0ae725d75c481cf7b1064bc72f982b88d71ea9ca00b16d14c9d8e84c57b680f9e9d134adca92b9e6fbe72386459bd99220bde3627156b22ed109e631fdfb0762d43199d3ca73b9ca7593a6f715e70a75cf701472227f7b96953581ba2ec0aa8da481e35de5804902c5f97342914ab4c1ad12ba58f320948400664d38199969c0afee9c24ea5b70000bf24ac65c657756b13c7fe946640f8ce8a2780181f5d449f7168b7339e113bbdcd0733ae4605d587a7d8c825a53 else (if i < 7 then 0x28d0cc5ba5af1004e36604e89bd43630a93866753fe54104120d73405780413f743398a800258416055a73e48d2fd6f6b1d2597925861687036dcbad56346886c88cfd16f926ac0a83c5228b16e8f9fc5c8eb18b887824e1011d064ac162635eb0c797bf9639a05eaaae5700e7b894306549e25904ac3e815e109bcdd9d185dd506cebfe1f79b89eefddaf10172015b1fe7f8956264d831c0ed80efb3b3b260b379f6495cd52fb12931681c65a75b33696b404bab401e996cd98a099e853b4b8987cc700f9fd3e78aa else 0x25190c6cd448a630804717de6b727ecc4efe208437753bc7084b378d261eda6992ed44ccea048e3006cfcdee5f63c68823104e7eb954fda46cb458b9ae0baffc827c3077020103b4bea4e561a41267971bd02bb9f90363a43c071acdb35e3cdaaf88f52d8fe13460b67b1e541dff248820dc1ef46914739e418ede143aa7c80cffefb62363a2f6eb3653193033f4a4558695ac432937e2c8d669b0ba53709339ee56a42615780862e73db2fef9ee7e2849d5f03effdf64bc780139f8f11d62464a6202a5c472cd973f)) else (if i < 9 then 0x31d0e6e56f69ad7724fa08e8342980c4fd3833c075d1120ac189a71b5288cf33677813d9b842db19a819811f8c95dc1813154ab73024f9e8dccc9ed1655bcfd9025fbab08e337527a69d87594d0acfca2ba1a6fb4ffe570247b6a099129b365aa89ed3be55fc782582be4314a711526035125730a67ef274683c3389bffd8cf04ed8590278c79110386750eb3ad73a53c891b5ca0705594d4027b2e94c3580f30630fe759b36d232fa6f22b71940a846766d1ebdac24c20a323c3762f73197355d755b3f197b3dabcf else (if i < 10 then 0x34b9e3ea959ea3947f16a1c396e7707dc9db6dbb1e93620de108fcece978356c4b2fa18cc9d3b078ed143bf47485655c4b2f0dcac8f5e24fd6d612cf05cbfbc301c45d7c69f63574a9893863aacc58766a8389fd780938f28af23ef9e64ae45c4421306a77ea954f6c972005132475737e57b4a3a0720c498383231abb24fef343bc5bfa3605c640f204dae7ce45b494aa1db63e3a0734f761e6e0ad7b900ec755a1c978df549a3adf5c54a35557ae15417bac73871d6f522b73015931523258142f9013548e57f819 else 0x330ff6a2120cce12a5300605429026f8a7d64485a631b3a0fb6ed7538d60c85672766d4ab3a9e30a9f6e33aa9c7aa6ba9188f85bba31eb6ba758f65b3bbe3177822360190187d9e3eabc4ec387a6a63e542c50c89cf58ee11c84a609b641a23d61772001fc0d0d4b53e68d90d50d02792d5d5e2ec93c4de0d72d7e7302d2dc3398151ed7535b72d903ca206bccdfef456097bb758e87e58eddc3a0a3913b518fe4054bd605d1162bcee3ffd5799df5256e7c4ae8d90e8a929ffb3758e705229b32e2f23400166d5d27)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x291dad8af954defe3272b9e9035e026817ecb15a20434c720fcff865c294489e5f0179f535d53af6baa14bb3e2a91658bcef8db1c3234d79db5f4bd3a78c6d66a6a63bc06f3bedd99aa44d9716fcd89fe4a50bfc2aaf04d1ce90b0a948108e6987b69f83c8c3389fb6bcaf04cbf62203b8fd4030b092a114a43b1d6669afe46e850b0d69ad093e2a48f8354fc2fee6fe9baaee656592305fec7bf1ab4d1131770a03772a74c9959cb2c825e85cbaf3a5380d04548a45f2a5b5ebf6e9a911e7ff2cff1a8f38e30a6f7e else (if i < 13 then 0x29fcb9c98a4706480439bfdce3027fc9cce065144d354bbfccf74b248c4bbf23a3c402b27b5166235501fc901c50b7ee98ddadf9d6e5e9e8dbc8df88fe02fa0126aecc64f23732cefe382ceb8525c7154c26181b001e8d146987054fe191dea66ad893da8498c1a84d793d455c56a7c3818d210b7dd7b6b9abf24909d8fc693d78b502d79db39ffabf89c5f8e0754036b2d4b4d16e13e8ee64845c909c2f928432e416ee2763a1478bb5045086dfa7e1c6bec59c7cdb95a8bea1ae6401fe9b75e1b90db12830fbbde8 else 0x23800534714b3d4edae18ab94964941c51652acb5d85db60840db96061b5066f3838d30cd77bd068a79a675762c68f2078e5adc916f8b86eb5faccbc0787a8de946d4a83312b5561fa093c8650d92c964815647ed3d599bcd91850e4304c5808ac860bcdf909a3cb156eb1cc23264ff165efb11c190dbdc3f69aaa330616ee88d999b0b90f9d89a759fbbbd0865b0c807c04d752d4bbf3d77a5570a5fbde4a9f44ecbd4120870146acaabceeedbcd458f647bfc04a0f40d0d15f72ca06e8e8b5f196aa07e4ab78777f)) else (if i < 15 then 0x2a83c004a9a938d72ddb7607018c2797f4d1c79d011595c813333b76e23a6a34fb6495d3180b41df8e728195d8ece3eefa24ebd97681d6261c6910d59b66408eaba3130a002b63d679a1a272043aac9e8ee332835404d2a9c27d80d3e05b1e7cf6787425eaf57126e00d063f8b9ed6cefe836f20b6b1dfead4b2ef1a614d70e41170316d739ef60885e2a55fdfcfa021f66160382e83b0258b41a2cfa34dc24c60a50ea176f53321c9e6393ea0c794dba2b51d995a3954a2fe6e18c4680cf3867afa76c657ee17afd5 else (if i < 16 then 0x322e90bc0452f5581caf7b5af8001a1bd8857549b6fa935313a7a63009b9a95be25d4c571e840fd07183e398ecf222c6d493670ab809e337c9029ed7fb3600eee85b07c793b85daea01f52e20cde77f3a92eb546b1b10609db36e9ab3e524cf68bb538588e155242e035247f39c917593343f86a486289462828fc46d74ce9fd9640d73b7c5787f033e193ee7da22e5fc2c0f7c9e55adf80a31a34043ede078696e2b281d69808f22ad3b8ff73fa85023e27f56711a4bfc93d1e7014c7d4291f71d967a2fec3f4cd02 else 0x3c8679af0f7219c8fd7bb1fcbade58fb38ef79362b7376ef9ed559cdd69a9543329b2960bfcd371240b6f9481f9f33cd40d4479392f021506a21b4f2d1196f3416e818b78d1624abbcd823c11263265251423bb45270003508449e5a18991fa4cddfd600215408ac10e8724905ffbc18c7164f215bb39384152d394d531a611e5a251aa60d4002695583eed92037ac5458ddae4b1dc3fc20a12eb854cf692a187f2f8381405e5f0caa21af189913fb57666873db369322e2f63d1ceec452f92f7661fbd11817b2e111))) else (if i < 20 then (if i < 18 then 0x2ea1da2ad39196092469146682de83c10b38e7fd59e913cae300650ebd0999de3f90654510b9beb73ca02e4be9f6b2b61e4bdef52a706a62ec3869e695f52b5a21cc94697572fa0c4c4fa0e07cbcedc3c866e5a075dc1e55df4da64da859df597027d21068cd37ae3db7f0570cf2d6d3047255bf78cd1bb273c06bdfc785db5af69b084c363fbe07426a6e99d1504a6019d90bfd58ee46d6bd20cde4e027c4b4d30992d25b06d89e60804cbe39861eb38fb64c633766f1b361166cb12db0e04270737a462770523b01 else (if i < 19 then 0x2b364cef034e06b8a68d675db9904142ab939a2a7b8ab33d328a732f984c8bf4d9d9ce5882382d536bbf13c18da1723b6520add26cb081cbe48c191e1eb82e8823809dcf8241e857a07a847c93a59c333924ee1ae76af3f2b404351019bc003af8eb9521f4fbedccea9f4dcc90d33983cf8f1d743bd61b9fd507ab3508f680f1d69068802021d4bef13769dd492ae9b67066b159d4339f3aaa94526e1b73f8732f5312f09c889c6f7094a87bc46432a150fbfced34f9683d23bdb6e04aae9c1ed58b4dafe1b01c9789 else 0x2f570529423e5e19a2a9dabeeb25beeb1b32eaf773ae6d8e7f63b85081e8a5624961969f4d1f5e9639b9360431578a4d7dd29e9d10010d660b68403de12f7a9331c35a5457091e9fb87dddfeaf6fcc22305ee2a49224c09ef731efc89bbb0fab738836663be670fa8dce2fdaaf4c9a8dd742b0a2e78043aacf2b474850beefdac7b89eb67417494af3185b52f13aec1ee4f5fed4b7915a8469dd05fb6b55d8f3eab7560903f6e6455e014f1f56f23d40a4ad45d064f64e15c60de6415f27bcb9a074dddf2a36f71759)) else (if i < 21 then 0x2e665ba5df2fe12e88425de5c449d5115d53ed15e35538b65ca0612ebcc62eb5e5d2679d754947c3eb0e8be80df4346f258ccb2347ba65ef0248fb4f46907805b6618141f37f6178779d8f08816acb457371969ec5f5a3bb57fecf716607b5587eaf8dd0a6de9b12c0e1c02ea1b3fdde3e5ae669e28208d04ec9d6d324b4711c65194224539cf202d72e5071b657923de6750ab40055de4095ba7765755f87a4ba5bc3a3f52aee355bf6c844ae6f636d6716c6079686646d073d739ca36585312564482a2f81839b13 else (if i < 22 then 0x4128ce0bd681548f7744c9a5306fdb884d4e304e516d8f797c881a4929d7fa193a80fbe75dae55599761ac1a6132912cd751254add1e5820a075fdb9f17c9c928432c1a48c215a7b9a32af601ba7aac56a019a15730013991bb8e16879f522c4668680adf7687abf556aef53369d2e94248fd7ea7377af0fa1f10cbe328e848cc356a0356454d5f43b9ff7481e58122bd480f8d42933006e6b8867a0b8b0fc6150bc51bd828f98869c38cbdc32c4dc580f263bf409ad7099c61525772eff4a34c8af85513aa2fa404a else 0x34483afb800627296de7914fec4a93945d68b64cfc62b6c6945ef40b5a9dc40581636281973df50e05c03d199c169910d36b932c264b7be87ecd880fc3c8c6c5ba9016abe40992a766f1383e6bde028a193047e97920e478f423f7ad066d30a54a003ec46f8f0ab60aad7dcb5f5eaaa8de872c66d5b2980e8d874cae90cac6ee2f798e31bd1d9288e4c160f24ffc54ada8f8b775bf7805850ad1befca2ad25a29699d9fa14714143568f55ed2c80d3c94e31344e3c530a27d6cefec13cbe6a2be32b43b1c96a8ef3e1)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok12 : tested cfg 23 offset 12 values r12 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r13 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x39b6af58e1697abbcc4233fffd70d2bb91aceeedb7ef11fcb8b3bdb0f2740e472a57504558d297f8a8d1a5c1a8ecde96cd62f7b658a642899bb0ec187397ed85abdb1217c93fbb4e919452829fc44c42a0bf803838e82955da511299c4c45376c2e715b8228469e15a78b4c0185c4344afb14fd839f0f70c71748c8bec12dad45280398d27b62a5d1cf75e3532e8016d08ea00152ca81028d5b2516e8da8991a3753004e1d743de6658978d007072fa8002e69c41587ede85d876ebd70cefc353d0ed30d094315f86c else 0x2f78772f3029328dcd8ab30e2d004ac90adc0197faa33d4a446eb8ff7bcd0fb5c64c9a4f4a1459c2b0c907da2222becf3568430ec80bb263801be6bcb27c2977ec5b652d5a2f33a094691f931c891d476a53d54f2d273c4929b2e49c0b818c843c9e0e2f1bca72c652ae2ef9616563055be5953d299548d80b03b1d1ca67816b637f7657f56fcf66acb7520b909ba43061cb9c6cd01e9cb5cfe2ad054835a7c87ada9ac349f2a8ea055d65036fd95718760bdea710046271bdc20feb56e658cc8059d70eca42966ba5) else (if i < 3 then 0x2ea0fecd1b8e2922d034802835a1902c505211f3f4a56644f32e45dd1fdd7c9851f03dc5f6a3e84ae28e4579deac9b570ebf4f791a1f914a3a59fd0312ae90edcb1b5025a3afd9dfb380732f4ad42c1bd3686d6fdbe0f86e01be93e349ff98afd80c8cb05deb5efe99bd5ea44c42c027aa78b45bea923cc914c2d012e95340e246d20017c5a687ce8571459f9101f2a6a8f71fa6c2153f975fcb4d310a2215b47bb6e8a3cd028ddb638a5b6ab34a14c6775769174629be7704b790410497205794a8c86eed0bf6229e else (if i < 4 then 0x340036dc9a12abc4ab54bab8472f8adcbeb71c6cc1da6b15805698168a18455f727b5914dcf1286acdbdb64b1bdc4a937f842e80da834acc757603782777f32998c9b5bb0ba8df89cbd039166b57bd3372547319be05dc4e881e7dde19e3b4e20d21e04edbe51a4d1d486a6143c0fbb594dcf7b2dc53fdba5277cb0927a2967b1d9e564ba8de6969799e7fc8a0893b6c4c9ebb38f8a0021bf17d579be5a4c71fcc08d9ff72369a2ddbe3938afd079488d7929698c26df220b9b9f92e14e621b0a716c64d99d624e663 else 0x23689eeb07c13f6c6c7caa2922db5a662c8515958115fa253505b0e6ede93549f9de38f2407143352d73cd0abf18f88fbc73b03456647139d7c0aa1bde461ce4b5533d85b66a59dc1ec943c6a57e099c6ef2298349b2c59c8fb61e68eef0b4245aff8053c07d9b397c4a02a025e32699579b3f155fe273f70fcb9b0de0ee8ca4caa6a5c23720b28331dbe41f0e5eace08db754ee49209a799219c894fe2837793b39523aeb4a227cb43f8edf0e76aee8956b5dc3c5bfd24f09927685e0817647808679d463a19b839a))) else (if i < 8 then (if i < 6 then 0x3e4a986904275f67507a5ebb200e9ea3ab7099c61b089893d98b31fb9c0fe93a1b270cb5b0494e2ec55e463592759513d6670a871caf28142200ed8e664187b6c393c71f34eaef0069f9bd7e2129135831ec8045fae1cb4cdb254d4233465200cee5d24ece1bd7d23ba56de47af0fb8743a0075eaa681ab3e61e245f21d4834bfc2a6a694902199db2fcba5b9045c14142ee855c9da2f84b91fa7e3653d78c2117cc2ef02fbef2243b3cd0bee5000630d31a7f09886313149e2dd1032c9fcbd6597615113191e17bb1 else (if i < 7 then 0x34ba808d6dbe6ab437fe76b984d852f77b6b28886c86839195689b79a00be3e04118286437633e41aa3eae37bb1b401d277fc06552b3c663c4f1b5e9d5a93b5971940e7ff022cd11c28ddc3443d924bfef7ac7bae7899489d73261f6d163d9b6447f44b4844b159512171ebedc457827419baea38d8dd35a4e3a2dd3e11a6bab42968f2a2d68d73a01b000e7cef884cd0bc2c60bf23930cdc7b912ff375910c6c2c924cec2dbd7e4d7ea8689653f46426adc1c0d9f060157123f9511e601ba4a60051d45bab3141f13 else 0x3d10c827bdaa7140b26669065bf057e4b5830e179894bb1f8e0b0c3a0f16e1c80816dcf2762dbdc007155a61bee4143285b8a6cfa89fc6a450b4d1c1ad4184cf3fe812b227b424c66e9a498e861c8fa5eb13974b1ad9b2f846bd9ee9d6987673a33a3bf9e72ab36a265d5356f44215642c4c0e97d68ac11be8bc5af36172a95534ed07eb881e19664428f4592d0a0f363ab7d9515273388fdac905a1440d20337c15678ea465a6da7815c233924beed08a1ac6ab2fb5e4ce07b772020884908841dc7c68cd4af499d9)) else (if i < 9 then 0x32db2f5d5b2c3b91a88f9fed89fd1fb462cdda051979d2de68f2e8f370058259d7da4ecf00bcb73713078905d3fc28802f9de6910f5e4b240a1fc92501624167d3f60e43ac8d4d1743d2e11277e9b4d34cdbf14c99f20dc81bbf03daeb8da79a44dc0077f0ef303ffb48f04099f6332011e07717c3e87efa1f28ce6d9817d67287592589ff17341f44ddf04f2e842f743b657c96cfdc5d467f8111d33231752533d0ade5cf48824e39f8bba335aa6e1d60009bb685e300bb27ceface6246452ac827b1c3f2bb0c4f5c else (if i < 10 then 0x376e57e50c7e703dd26f38d726876d9919e76ac3f5202345168bcd3db802fd59e45f2f361b51a892c2ba6941d990e8a9ea9dd34030b5332c773e39bb1027c84c8608c26bad6b16c76da761be915aef156968d4f8dccad55d9859d772afe6810e91e0bb644d0e38bf23031307697e5efb8b27dd5f622a12349a519c2dfafe39cd08ba10419b2ded6ccacdd0deed266f94dd36cc253c35f5588c92907f912d01bee8dd1778b7b3d8971c8ca312d7b45a0d1ea8bb368d02fb121083f979f29023cc6f06db7be85f754b20 else 0x2fcbad14d2d58866c5d9e7e11e8948f41bd4765892853fa79f7758a9c992aff90cb06c93477724aad143b7e2e8d9e748ec6bd2a840e8e7805da1701404baf2ea69937c7ad2d2bc714fcebc940bd1efc6e2d9e03958e2f1f324f73557e1a975c6f8b9602bb76deff8ef537ae6433ddfaa62f023e06095d1632221caf637c00413c9130f3b9d430a140f8b36c699355f4b6101abe48a5033eb8c76544e1079d1fb6374821389cff309cdeb3e3292198ba2d6ac79c3219596b9ac81e788d7ba23b74957ffe02fe4f161b1)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x3f0226cacea3c59fc7ab7428325da2fe1f799cb939d9ce48ce6d96298979390d2c75dcfb2d6de6c043886b3093670ca3980b0631ce2364ccd9d0a58f904b2c0048c7f1b19f5669bbfce0df1f038d4faa413b9876fa2dc2ef638f359cfcff93fa95c7a153a0079585a1ccfea9f932e410bae838e7f92df8b88b287a012a235de03108c6fccd314e6e52aa196368af116f16ac3a7f213bbf2e05fff829663a1771e9a24efc90880fa58e544500a4bcd81f699c210a6146edc0c857361efd14893831c105a9924dfa175b else (if i < 13 then 0x315ca5b827bc69ef4e1f41c5f1c96c2ca10e402b3bd995e3210644383107f41b9b5a631589c99a77dcc2ef4c2fc8e8b57e769d4b5056230868dc6622589ab1b3e25d9cd6a9349bf3c2a8753c9a3087b3763dd0ee77f206b8997ca936a9281b992c76e9d55bafbbf97782985d3cb2675b58473a695012016215435c9c2cd914c786244e5db9d97112c8a5b6417d741c31d61b73cb9902eff088a40df8a04be0f084095c7decfc822d9d57d60c6f0a48b026fe44e5061a2b3979ff9dfc0f086b1bd8bb695c56b0404f5d else 0x3126e47ddc0fb170556837bcd1786e25d41a63f7e5764c39edfcd547aee23fca9a99c8081dea8ba52389ab14085cc9ad88ecb0dd6113114f186a22c483381cb9935b2176252769123a9121595d081a2a9f64043c88e3cd535b94f63bb03a8f89f6955bd735dffbf2555c5856a4c1b835e2995f54751a11605c88c9e75d6f47f6ebec74cdecdff978dc1e9a7d73b6ff3aba3ea2c46f5a36e7ed462a7e7d5ecfe27cfbc4ee06c2f3e78a485dd26bbe2f0785ac9b05f0fabe0ef5ca3c93df26903b7388870135db5f7cf9)) else (if i < 15 then 0x2c929f7d6c2d963e7188f9fefc7e7b907bedda2f0cbf138e2f676effedad2576cf10fdeda3947b7aadf9a93a75242ac94f2954325777239b114df71dffc95519990e376d72a51e2b5dac5d709afa33df7246917af3205f0ed036909fa521c7726586919e4364bb98c08c3369e5166a59990383b1da3e9b8efbf0f517d10211fa4c9fd34e98e41be576795577815089f570f9c9117df56c476b163257593659a4575d20425132cf77090fe9e188265d01372950ca336fd45ea900030a4658fe245adb57a55d1b1d4d4a else (if i < 16 then 0x2bac9b9cceb059105703f0029504e8e849b65196b67149000ed4a949a2d2c647e861a94a09cc861a71bc06e6fc26a975d689b15ed33182c8cecc8e7b85feb5cc6e33f53180f3bc40746c2cb695144306d8e06ee1e1df35d37a2c92b1bd499843c17c242dcd4d5ed8e69775d89ed0f6a0b9f603b4a3612139c11980139355786c108f16ef6db97e3961735655455163d0e460dec7a3632f189765675d4732660cdd0b1f07ae8011c9909b5e66ccbdd4335ff1fe584d925983853c1116d84963ce316d407ba19b2e9fd8 else 0x2188165197eee1b287966f80d9a6642128838f76b9f39ef2dd8655849949308f4b4a88583a6767dd55eb22dd47439b03bd0e51d9295ceeae438338230a2cbb66db6ad6b46efe20db388a0064e8a759c78a2133cc99590fc514b4b7f50386502e44cf40e10e284ab2637290976b8ae42c85574235aca7ae4668b32d943ec43f3e3a9ef6b0185a9bd3427a9db22512c4895398babb445b2e330adaa4e810a86836a4252a6e662822190294bf0ca06cc00b2c417920e91f9b47481e7f667b6d67ade4f76eafb7b0247bc6))) else (if i < 20 then (if i < 18 then 0x426bbfa6f6debbdd1f4ef3defc82fedc21bedd78fb2f8f07910437edcc62af63acbc61ae61db41e628a82d1aab433318846f5d35b5721834876bbfc0fe3f26735f64fea7ad7f1fdc873ea6a34327e3b5d4d4fae298d06cf3ad289ae492a2ec10efcf8b51300fe880a066f1c695234554309b2e0fcba10c1fc80c8a2e70cbf74d16bf687252ca2f6435266696bc725744e0c6f4e05930290b2d93e35425abbbe20491810c20f89e644128460f5db3bafc529a9500067d1f2db697b4c899a8a4b3cbe78cb34e848b5161 else (if i < 19 then 0x40a42b0a1a7311b2a0b19c18afefffb7ec4a07bc5ed2259c6076fa8a0a95412a300f83b01f3d4d17b3a1bd815564ed0a15e97cb9c82ae9a8f27fc31cfae2eaf83a8f84e0b377a17046bb07e99549c7e4ca2d32a99fa551a90cc5b6fe84f64148a6eac7f9f2f3b55fd79fe74197154e4cbb509c7f1eaad3a6cf9ed8ae9a8c3e29182c045232482b5a87731c79fc442a81ce47ff01a6bf96a8642680f2e111ccb17a34866ca738286c263266666cb41bc38120f12b587393e68ff22ee211fc38b137ec327da0758dd9b3 else 0x30df66742596836dada7c6d6b5f65cc8e8d9717bd41bd0f88faa1e78134d0035575bf6b0daf2b31fa7e5ba5ca5e2fdcb7b7591c5331b6c50ce6fe84a77a01cf9ab223e1e90f2c9d2557324c924696469dcd15435ff7b8865452aaad1190cfc47176c291b06215aa65c71db621d244ffda8143041afbc3fc113c198f08d833c48bf95356d7c4ccf6c67430bfa91c5cbc5d664cdde9068daf94ba6287b5add2480885c2bd58f1742442c3931a7ec05d9cabf9ff5378ec294d7dc8d31c7cf0a764f0b00ea6ba87814719d)) else (if i < 21 then 0x370ffcf40ca30bca96e542b81dd5d163c43a84324b63c9a8999965f4b8cc4334c41ab3125425bdf6ccbfe58f8a3a0089c3e0ac564b4522972dd797f75b7df33a8fdac7639c3d8e84129b565c14adabca8221c7e929404fa425785b41558108fe2bc8fb1fb0bf1ae4a30571d34861344eb1c15a86bfa8f00ed6e8209ee36d156f6eb83222becb5ad5140c60e0ae310066b2f3d2dc0e9a899067c15f45e30cd0a1234bfa0504737fae325e36bcd2a908402d945d37214427bc4c955ce69ae7661bb6b8ef8ba273ce177d else (if i < 22 then 0x1df46b48126c45e7a8ba23db306b9f598b7d24220b94896729e0eb19f4adcb5613b6ce1dcc9a448a64e52db70fd65863c0e522de01d727f4cee1f7202d28039eef54e39190569a24555a83293e679ba6524a6aec044a40a326e68a9662f5376145215b41c809a500521efd4c2285bef407a025bb9925695fb7dc61ca27e04efe8f219977f4eb705d5b73665b31632935ea213d510dc027a2e048780a9bfd4f226ce2a1e168f58ce8dcad237f6c991855e7f0e3f48318e6262ef8d1024d8c47a650862e49874b44aa6a else 0x2b47a5f247aedaa923a8d4e95769f18e1e7e2cbdf44649ddd414a76504d5954bcadbafa160c5283a2c3dd19d440f2a0a95ae6933f4664b2b3ae4203f336c2eb82b13b9ca88d29cff450f6c68b74af14d407e1c4a3745aec6c7a1cf2ba947884789298e8cb9068ec6bd5dbd7ceca7ef847f8f3498e7ff72fad82bc0c8cb39e1aaa41045566a4b75e87d148418a75bf45d4bac47aad9a3d38bd6c9a991ab709b86d707cc8380831e06f02beb664602175df71ae8629db1bf27dfe43721a3674846b8cda45ad48a5ef353)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok13 : tested cfg 23 offset 13 values r13 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r14 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x29065f089813839f78d394d1fd43f16a41f8ddb905222d6fe16b131d4eb1945c3cbfd4d685f8dc9b02cdbb923b9c78af292652178243f5932a3daae27f982f28bec8cb83327ab8e083cda37d1246dfdf718d4e7e885bb74cb690639cde289e85210b14793015b24c1a57a9d49580d71d91cd43b08d7cf13dd04f74794672b216b7ba684ce902c5b69d8bd99829ae0bedea2245dc1264dbd01122194c36f1acd2b97562a56154a370d4f05c4cff62c6bb7c2f58d0272d2b686cb1e148f0126141a055b3be43518690b3 else 0x3c9335408b396ee6098bb19c1445d49351466b1b79dc0ae40d9068ce8896d344fb4b3503c76a04d8af81936b9f4eaa4c0e86310dd0462dcfe3acb07b00309fca1d8d2057c24f79722380c1d227e6e4151f50db8c38ab5c3613295f503433cced00a060e47bf8af4127c58d251154626d9d366b2745414f2ed43165b8f1f11086180a5b81386a16c927bfbeea8e41ecfdce1e1c770b793b50d616e44b64b2213ffef64466ea0b9d456496bc020df6a43618746a2659c8863d63630ac293886657c09cf8eed64e7bf913) else (if i < 3 then 0x2ea27a50ee256d748dcc092bed9bbf711469cf271c124d92b1d33b84f3eb8d1a6c4c81d8bb131e18da05852be8c40099a04b50323854da58d193a34a961dd66066b326c8ca7f0eeffc35a7f37a409a225da6c946ceb23723848a2f6c8ac7e10b359c7d6232bb0a281990fe36c01a1327c3a685b376c9d9c776c2c337099227167eabde54928e7ee01a972b7655fda03db4d7b4f0c27e72bda66c807776bd176f921638d12b083f875ec4cfa796a74f75a1272c9460638c506461bb8e83bdc6ba40a9a913f8669df6e7 else (if i < 4 then 0x2a528c04c00236ad5cd910268e98dc98fa2960f38db0ed8a330a10ce5049e5f1c8a233e7633bbcef1b4f9ad1c7db420b55ed6586b3fc3e94b4f2ca27d1154629f023b0d7a7bf1aa5c8a73e5f8061814d9c2ef00ab4bce7f7fdd6f1a9e16e695c5688c4428140c5e3c515667eb782138b4d1c5ba671d2bede015f1a714a3e36cb2a72321e0a114028ad528f651c0532ebf8d0f2f40b5974f072596e8aa8b37f01a4bd19c9fd23fc0460fe38ae7ae4f02925cb7798e305471fbf21981e9f2050342fec2d449b8e510b44 else 0x3111190cccd7af3efd5bf9b27fb471f5a851c3f31960a5c90c3f8bce55b57f54d4e273adeb012ba4ccfa182a919c3d451bd05f59b22621fc663a9a7baff4623870dc9a49acbdd190af7d8cfbe96abcf19fc3db105b7e1b4c5787a73776afc8adde0146d157b6517a7d38938993b3f4333c69972e492dfd144c57a09d5a0fb999d3d6c66c1d6005b4700a3bee23084dae56f3030486e8e094cc63de8d09c3416ff81095f7a80b3be93c025c4fedd742b948a1ed7dcffe38ff0b7a05e62e9b1acd561652d543fda76b0c))) else (if i < 8 then (if i < 6 then 0x2b7af6dbe591115e1bedbbb13fc2a020930c5fb106d1ade4a67ca0edf4544b89bf869c870c81bc0553348ca96b31dd4aaa10ae0039bf4613e718b59a3c45b67eb969e887bbfbfe46cdd70a421ee3e74c2ee074f2b6819adba32b143f49e05c2cda5407bb78d24a25f77c606c66e8712487fcfcfba9ae885828179864afab1409e98451dceb6d52feb495840b4160761138844b9b1ef03a479a20fd707c802ab09da8a2092e9e1248e699ad405ea101a13fb047615e212f88a2c68d6a2d28bccc4aefe5413cf10579df else (if i < 7 then 0x30c742f48fa4c55a6fc9ab9d3d63900a7a70c8c82567ae41cd0d418af30a5ced3e43a963585b090b546e7c396119a69cf11a9752b8e965f5fbe37ade6234a534dc5db7e8e1e09b2aab4f0bd05aaf029680c0369ded4a44e471cdd52badc60677957f91aafdd8a5f74b401e29f911eba14e178d16c03954e8ebb66783d516d70ae78e27e23acdcf706ba07c869652f717c5438dd52ed71571e90923b5cf36b29a28e389685bfe7ede5de01e3e21f9354d2b175637cdf660755566e3e0acd039169dbe0aef09921e89ae else 0x2e2c8adffd96020aa08fe0b1ba42c8c958ecd4c8bee6b6db4a7142163cf36c4a46e92c751736c34ed1fd5ff8f5a0ce597d095fdbd5321559ef435f15eaf43d40c25fa86c0ba39be7eb2dab2b0e08517ea33e95b6be0c792d41469f5aa0b4f7e3b296e3f341a3ae20dbd673e07c7bab22328c55cb4ed8de8d92d24c302871d59cf0f73331a2b757659deebb3286870c15f77c3febb6eb1931ea8871ea83156a93b171608b6f542e89f15d7ec70816aed7f13da87159412ff195e8b386232619e3c5b86186cdb684820e)) else (if i < 9 then 0x3ad9ea9a3d9b04b2968879fee61af8f8aa63b7e1a826b6542edb79363e38e88fb1889461a5431d6bd590c050da4d0727deb32aca0dcbce3bc91b3d5e1e2b2f0c4b91c0df2e5bd91eea1aec318c63025f1b1727bc95f54525ece81745a6055d1dd89e208e981c9d56eda008936aa2609c909a308031fc5aad6310745dc61db3fbfda8d284608ab41c6a374b86e9fe6857656d2e332cc74caae4aa22d2b3de6c4514f3d99d3877fc18837d929a77ebe45a90b61a1b7d24c55bda4c94e45151da22f345ff3f2e012d2aa4 else (if i < 10 then 0x2eead8be98134d9d8a5265bcfe9889ce7b6a1559577b0d911df0eaf0e69583679e81f2a0af2176748c61d1f750b1ba477649ce23239b600ac6ce5670dfc249c21930ca18dc1bd4b5c27fc55fc6783510ff3ccc0c46f359a29c8d1a64e19aca03d9d0e66f67d1b6646a44c6766fefe78fc8225914a84f55b78ca98c7dbcaa028fc9459b4bb596a93c375916c07960836f990c810ce1baf9fa71f566c26d6175cb9ca1d7b5ed76844b1a547a1d0bc5ab1943e631c87506d74bcaff9a1229cd36330f20ec461491332039 else 0x2b8c87285c40f030d09cdfadf5c691cb9de084b098d528868235b3f317406b9485ad65969fb7cd4e5e48abbe3a0fc366b55ea4174dd0ba090b278b21db3dc26f1a56371382c85b89c3067f64587e3025b3022a2f669009daecf0fcd76296603affc03bedaa532bff1b5d66039281b67bd8605bdbe91307c353c2b50b3b4833ff58db5820758382a6b9534ee7074e0428ca42815d5971c4dd63da8be8dfb75a567d6cb71b43f7aa34a5b97bd09f13c25063ee4ec8c40ad0c7a35c1a68fe6d4ee9bd132d559b56e88491)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x28aaf5242229c84972c633564455e3d664f40c2487086f298a170f367a31dbe6ee6c3b3963fea1aa011f16d912c4ce30e754752a945c134705fddb852aa090b187165a750554825c9c9b9457773828602c2e5fd4a50a4ec8f865ed961fe8a487993f0354a9d31aaf59e87dc55850061ad477bb371b2a925b36da4fa8aebcc24958fc8b542f36ab2876dbdb7de26da003c3a7cae20a799767c30892020f87ed616d8d2a3a842a49a3b23e9990aad8b352e34e95866466ad373257d779c15c6a309c41538ff2e88b9114 else (if i < 13 then 0x30d773d7649c9360e945b818a9e52f437d1197913c5117d370286f186fbf18513f3bc79452e9acdb57caf85f6a54f298cb8915212a52be445fa74c322c926b6c4c0fbcaf5b1dd5cc046ed47601476cd4e10e4327289c955709645c3784332200a68bb68ddd14c79e332e09e7482b07749104feaa47aaf01da15c65747268cdb9735d5a33c567dd2c165ac0910b9912db1212701102f51d0b9b118971041ad401ddf2b8dd3a730b7f1d408b5c290801e9fd73f71f14f6fc799e5323e2370a841395f81423f662c16db2 else 0x3aafea712ed5e21d40599e55c4855e6e1d012ee319db4f7e1bea9c5a8253f59f42a6458e7dba2d96195e2d3a58e0743aca097ef0f9abbaacad856d58116537a82d8a12eefb72b0eef15727d9700cea0a4d2e9f8f45c83311f84ff935ac75fb091f8f54c1ea50198ca9d6bdaa3ec6ab757808f224dfdec35fb976fd8962b7f9d1e31ac313252ded4d6dd220cdd79f1ed116ef47afa44246d44af6ad586d4f146bb1b122f32fc40d4dcdf3c5693d4fb7a86565d80dab897ca677de19f72251e05ad467e93fbacdb4648d)) else (if i < 15 then 0x26ec9fe34dad28b665f93064c68d343bd04ba6e6b0245ee75047095bc19c614cd6e036bca2cb8c6f40d308ecd04c03d38f9fc5ccc7cd2118377cd03509377cd1c7149cfaea046e302082663d0878f4f46c26a70fb88aeb886edd14e5f4c16df3a67dc4613053018b5e4da8865f1b64a13eec2e7318d41dc3cf265fd0953ad3b4cc15efe8fb006d734496a100ad2a0942e6db5a37cf47a47b7f98be8787065d0a775953f613ac347259ae2a7c57119729654b3e2ed724ee36e0256ce8bbac62691014b8e22ea9fb2380 else (if i < 16 then 0x2d81f76972670de470a55f90ba6c3bc85f970242f6efe89dd28afcf2e17d6356d3690bf4ca3547a0f18860a2b3712173307d1899b9a55557c57a5e275a332ff541bac607a896ed6cd91ff3dabf7493b9ad62021903b28bc4e33191dd2c8253be80fab094b4369c4a12eaedc3d40c71567a6a76ccd0eaeb63737929e4784d4539bb2ba8bbf4b7b4e3aefe4e1d5e596d58d78667460d35ef1f392c9f9691d34069b03f2fc4758ffcf54f152a7dce35841d10801810d15cf28fb38dad85741a95e6724618afb88cfa7fef else 0x27f4847ad649db65f7b7a838e389ffc0dc488865e9edba5bb30ae978255485d93471918ac24cc922666a2749832bd4dcc1b0a2170c7a5d865d6855da46abef3c4741792cadd02911e82f7157b96be27c1ddce349eebc230c3329dd803d1582f9c661b2ecf24a22baf39b63a3f445ff9f0e91d62702d9158601aeeee0bd93f426e5171ee6b2c7be9fd66d6f556a7ce38679cb58e4a82814f902b0f62018918437126c2fba674c9c058566b5c9a20e44f995f9f621183bbd7c8c1b2fe3ab3676a04a5614d80fb8c40550))) else (if i < 20 then (if i < 18 then 0x2764b376223d488ea352609bf4fa9fc90b66a11c0f59e3319f3123fea743c977fdf09d6b266124f5afb591f6e7d9ba80d9d7dc1a7b44437578582a476561436df19fd479810bb18d68addaf5a0122122ea727125cbf5a13b685d8e072ebf1fe0af64098efa197e244810477bdb3ed2e81410bf5b3f59c392c799e4dd2ee92a5911d33c1deaa38ee9767dc11ea7cd705528e6fd17a1c1ea05df565e06c2493e926f132dcf17428d12d29ad7a541288ae9014dfa893a27b86984f93b771dec8fe0e0ff15e150b6246eb1 else (if i < 19 then 0x3d94bd06cb896d1f8a17800cce2fddf7535aa81354588e8c66e56a417e30d5068172b5220770f70894bba171104a701e3f75e6e219d3358b414d0ec70988c19c1e685105d126ec340c5bb3d445cb022d79fd7c999bd3b5ae8447b100abd8e67d81d4992745b95c4eebf8c032c28703dc6d399f30353262f643645af208e4b43d7237b47bbb4df96808543eaba65d5a40cb227d3a454b9ed3c86509ed9b58626b35c293273e08293962671390cf87a72779d02b22a2f5858e3324e534d1a1d7c06eda29239d0c3bbaeb else 0x30fa59ec7294a1706eb1aec15a2b1511b3c80e2d6960e282bdff3f45bc974f6a17e34679a472c4c865d29cf21743f3f63c55e37f8e95945ad92aa59424b692365f34bb39b8c31f6dbd3e0661af59b3cc099a6ccf51fc71de60f41ed303f2f3baada06619744577f7cafad7ef9c36e08e1ddc0a6b0b5a7ffc9bb3ec42cbcb05aeb9d03844b5f448c8e8f02b627a277fffb455a5ae1794f40c550c7b461d65408445fe9e446b3e4d4f1b0c615c5aa598d084575788fbcee98462f215ac09bc39e5dd31b3ec09116701b6)) else (if i < 21 then 0x2c27a9092f2c4f640c2b439377847064bfae825c7e9da141051ef25e9775b144766dff1401e2dc17707fd02707700b6b705254be2212c5ff77ad34f7363a1388f63221a9085c3f0ba8e23db436ac99aa6e8de0ceb9d3b5d4ae2e79e41dca7d4d274fa598f3f0f66c0cc773df82b6531f91e689e403c5b7ebdd44b2c52c16ea97ee41920ba7ee6bcc4794ca871404faff9cc9f37baab503a58964f7fcae9e66b529edf521d7c60e7d05b05f5b3ee9b9afe7d7b92d862123205de444b9529ee1c03258a0ca0fdbb665a9 else (if i < 22 then 0x1b2f2dfb0ef204a3ef6a717d85794f1d329424339323d094fca4db9258a1277268d5b10a5f35b68f9831a913cd33de0b86b5f404b93413023928ca236610ccdfaaad6ab3be5518253b451fe290f81d5c5af0fb6f0b0aa110b33e9a00a4fb3f142359dc1ba80cc46c66cb932ff094d1e1dc51c9ca06f19a10de3eaa794e99cadfaea97a15a0232a19be4a97ac4b476a2c9e716c761c21d326dde45657a975caec318eebc855e1644c264ef21d18abf1be5c1809b4c98e21c8120db8a0323204115dc2af1fb8722c1ce5 else 0x25c04054a5bf225ac60db2c7bacfc220709177ede9d7f9f6321c0bdd416d2860a2ccf9720cbc7e0086051f087e8afc8d2465517d2e5701448a6b0a846b7701649f00a2e26e3f67d4f16365dc16dee6ed2b78ffda47be97cde099c6e85b3e6d22053953534dd82631b902ca9c724757450266803a5eeef48e152a5f89ba3aa268d6a7a545558397a1a81ec551b01e3714dc0ccc06b7b474baf91005f6d286151aac40c12f70e02c45557d3f327fbdd7f211c51a6281ec53a18874bc68dd4803089f59ab5f492a408f83)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok14 : tested cfg 23 offset 14 values r14 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r15 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x2f0e0eb24677628c1306bcd89d1bd1776e2cf2c08ef0e381547d3edf5af9e16d86dfa70b03ee7096fa471cba07a7ecce1a850e4054c245f964a75aaa1e876682d0ca75370b96ab2b03fa368bce9c7bee413968b8ba0578c7664ab0b0180f03578ef98d63c7fb0f9460101b8e73f8b1331b8348e28b47114b08ee38c71f07482fc5a53498f6e05aa147605762fe7eddbe83151d7197656cfd0fb809a5bdc6070fcf4a3d4bc770b9f69a85359fbf4a4e230159f1d6082b8e06af0e1c31a023c90787a93dbcc38559c3e9 else 0x3128816c22f735f33bd645982d79582885d1a9ea614f3dd01a9a2f6115e29b7a746c3436f3ed01bdef865bfdb19ea9e487e1bd152d33e76ed6a7f4be93ce50750bb036ea0afbe0f5b79410eadbf9fac19cc03cf0261ceee3a87f2e82cbb27b80ce44129e4a81c3e068f6e30aa329547ed874f308061a79f423f4f06f4eefa10d4e739718ba0f99a33b64b956fc8f918f540a0a351e1e8c3488deedff21f621166ba40696844b117de3e04c5c2924b0c95f28a76d622a01dec920c91b67f3d779024550e4ac96f0e100) else (if i < 3 then 0x1d854c83f728570ebcf7f4d74ac218750296756c9ab0d249fbc59c3ac5977208b4b99c2976bc10316602d1830f6c9f418bf4ec1192280a98f489b78256ee056c2fa889adf083ad38105a1c0f13abafab77631aa1190d63f6d1ede2d20bdca8d8ad9fd47fcbc157b579672f16491dd1e2e4619c22df055af4ae2bc8bd92a9cbc8cf7b8c252f80fd3c00473ac7675f284c09ebf539e5785249a1b477a2779c98e6faf62c810517b041812b03cd5b7694183ca4e95cc9466f0d13cd15a5e691cf923a0abb73f98da34f06 else (if i < 4 then 0x28312e75fa02a78c73b04b45ac7af34bb440813d096cc6e918d5cbcf9a45166b9d4e78acf2dc3df880621203474499326e3540e07b5f020f364184ce0c98bf3370f497eccd7527690702206db2fbadf36eccd28180dc8ccc6dd6441557b9153e999671005a514a60dc5a275bd1075c1fd20b8d18fa2d597a1cd073682c5d0178088deead9de09da30ba3e08a0ca2a73bbb887813e41ef01f58192fdc499cdc2faf9a9e842d7ddd3f633ec790b9ae3aa7688381e6baf5f412872a3355757dccf2c563da08d9f7e53c3b else 0x364546b571544a8949bcbb6bae16dabd365d29c7ae5daf46f86fc6d346b942c41dc7063c948be0f5a696aaf538c2cab5bc3e9a1a48a6b741bd5c0cb03bc920c85fa723008dc1c98b7374b8ad0e6af2ca8841ba7a492fb7e987966fa019d6242c508a75317b6655f002dbe809fcb8b43f267775294eb213b675c9fedf1f1862ef9587a8cc266e767908fd9dce7c2ba17d767cb116bf6263623f9cbdad8b59d5009b78ce8c91683ee0c8ce02caa43947c645ab82194e28ff4bc9fecf9d85217b5d80e4452129818cdcd1))) else (if i < 8 then (if i < 6 then 0x2f480cb28e75c34761d7f83f1158b14e58c59a3b5dbc39f0ef301da6c81ad318336e8bdb683e99e37f2d20ca2cc7ddc1414e1a424df23309e2f7f33dee8cfbe9477e66abadb82dd6287fdfaf3febe1ec305866457a80eb64cfcf6feefa1e36ca291e0be705d1cbe9cbf5416c42cb205ec75f00073f85654a5724188cd29bbf886c0113e594049a6a4569b254595ba85661ac09c538a9b379f08061cdbc1b8d62448b40832933830a8f9f0fd877b30be34c328d7b2493208db1c1243c2fb2b667ee83def48b49ae5103 else (if i < 7 then 0x2ba565ba243f0fbb5135ca09ffc675e77f996b9caae5ef44e97e23740b3b92ac45afdaf1850c6621efb78a482f9f66efce69d1fcaf026e01efae1364eef3647f83d221bbe0018dd2abeac73f014ceff5d4ec49ad36e7106d41364da1d1a77b2e390fd2d12dff413ac4d7bb07dd13bcdd1ced91794e0ac4ee7b6318ec26720d07197e5a511ccb62cdf3d293325c671ac72018ba439d92bff08d92ae35d437a1b2937e9e9c064a6bb421bcf87eafc799fbdfe8aa5755d09ae4650df9ce978ddfee88e60c0d42febc96c5 else 0x31b68218cbb9e9babc549e366a4afd7432ea9bd086223d4abfcac022aeb6041f25c7c5bfbc01547a6a772a9013926546bab50a2debc7288ec5ca2a9671fe91157116dbb11ac3cfcf2b963014049f2935c6a4717887c9e6161a926e8a7b31c620696d1ca8f6a852b0e0ae786a3d4e1a1b23d398cc079bb5908281718807b419220885db8a13fe4925f3a1bcccd28319c8ed3451f3ccf7355a983ce6db874db55e7674c4a60565d3f9becc84dcf1f636f7b287b8336a47aa800caf0f2e4e9c0f6e11d6e6e141c329726d)) else (if i < 9 then 0x2713f77b5f8b75dbfb379f4e63fcef199c1b33d66e66fff6cc1d3cf8e9109593354a3532161320d3fe02b8dca8321f7c7a5ab7333e61e7b3aaff6450c37332f6566373f84e7a63928b7fc0d599d9276e4a2f20084dfc3ff6e1bf78b95988eaebd23c1f4fddd310a26521c478fbea38433d1bfe82f3b788e113bbb38736d0731ee8e338c870d07e53553f5c0603c52a7352aba2e6256c52a220d5a1716c7962f2743f7bcf8c46f178437aea952add12153945862ebb898a746e95b8826357d1e95a92b934dc3271ab4e else (if i < 10 then 0x2d5829acd27c7b17ff040ad1864e40c77aafd1989c33e9b5ac34446e06ffda833019a04228b6e1b598983820f7ce05f5bac5f150eaa05d46712f74c0a0c716cfe2976f93feb9874cdb70df009ec573ba045f30fd21a907639582f64c28e9690f55e63107a6b6177659946d80c2e445f2ac3fc114d239f47761d8e12ad58ab94b0314bbc7a7b541108a1a958632740247184746a6849afd2bd725065c473cd1f1d324cf1bc6388f85cb5c544c044ac33c1f5125453562ea20c8dd66e224c01d12cbf338ead96ec18738 else 0x261b8a9a488024b3cdcfa1a31692ffb5a9eb8334c865e24c6ba8782e869af26cd7e8bd72ad4e7e9e4692bbae0d58ed6f9761bc45b6c8c91fa4aada5b9cfe24ac2f19a5d0697979b2f09ab786b2aff61570330f06047617ea4bc636df45810af1a2dfb822d1b61bad53b00f9c1a7b42784a6ec29b4f19f62446a81ffd0d00f4e0473db4c53ce878badd94be8ecf8f2384bd30d25c2b643a26b0a3089d5c1cfd1aef0418f3838829c813d36b7653526958952b9ee6977ebe6fa364d43feb407f92231c3c5f4b9305d82f)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2e2923955a10c90a204f88c2c6ad35adf7f5b9398db67e77fa7c11124fa582047a18446051ebdd79ac50eda23e6d266480864e826325bd725d39ac2f27be445c283cd330e07e3cb1ee5f125845291bedf7b26ad5ea2f18a19e91fea69ce9662044af5d8d2ddc4c56b12c20f1c0591f068d336d9cfec16c18521b35f5b50194896f107181444b78346142bb1c1cb2062c55c5c2576dbb7c18028ee1196c07b02b026ab64585554f84e203b20dd17f8346c77e98df428cce409008ad15a8e40a741612eab2a8bd37ca59 else (if i < 13 then 0x278640ce8e09c1367daa2277f106a873211b4df96fa0e135bc5afc9a36374737fdb3defb3dc643890c8a6ae7f324efbc6b03348e11814b7c7e3b0953f85b4f8ff49d129b51b5d227f37e74eab62bc4ae7ff69d92177bfaca5b0433034b02b731833ba8acda1e0ef9c7c4a230b7ab83352a571192bb266032b6817de0559f34108adf4ae7a780ce47ddef933d4e5ba0cc19f617c5a0a6525bef100403e202eef624c0a9a4d79f4af0749919ad450987fb62be59169c5090cec4184bdf2ad703646717fedb15ff284c59 else 0x2dea0ba922bce567e2866cf6a9142c25593990e3974fe2330749a9a76153882e2ba750566a951a3ec3da4516f1ab76005486d03c481bb1b5812945e36aa9a8548bf823d169eaff8bcf2c2bb197f81549e90fd44c33557a9f3cc64f00098ec70ccbc41c211d17eed18c672d17475da01b0a13377f2bb6f01a3362d036a7deda6ebda1f2ddcaa2ff754fa228a70517dff5a67096ad8dd8cfaff5fb79520716ca20c62b9d63a8b590df68b7a0c9e63a692e44733f7f548462938e0290c5945453186c600132df067bde03)) else (if i < 15 then 0x2a9ec44640ffe1c30a15f82413ec268dbd47b772c54f37022fdba40924c5b19a14c81ff96492cc935a6fe199549e7b07a1ab82e99751a1925d5dbd91ef8ed558b6ce3c1415e56effb2ba7bd65769832a49a87ce6f4769fe049a9751f655d4d31a0c1af7db14fc62a2e0f24f477368f2799052d945bd02b31446defdb70838e83aa8863c98e3727c44c3d75bf1b6b00f20ed83236f032c2c059c82bcc76001a2587553dbcbdf0eee8842d0171488f24fed286e35bb4607eba07d626ef7cee54af11a582a6a73a43b119 else (if i < 16 then 0x33f68436a8cfdcbf5671152e85c296deb8524e715e4e31292a4a7bb6861f85cbee495422c5f8cea578d873a4fa8624b7f6750de8f74211d3ff5bf1fba81d2bc3519874cd391ab0de0e2e5b1333e48891cc1297894090dc3ee4e4c59dbaa9565c4fb1a20fdcac8d2a45ae461ff4c01169d8c66859f06d6ebe317beae54c2e5b511db9f824c8ab949948aa786e66f40d18d6540a734c472456912b70034aa7bfb83fad60f4649d8b1c365cefcf381b79b4dd11ce89e67b3471f2d72af4d104423a7eba1573fd4f6a36c8 else 0x3762c1ae7a45a71ec3fcd6804e7d052f700b882a3fc9a1261dc4fd7ef98509bd5bd138891e97549af449f67f1b8cde8195f1decf7c9ea3e145bf2e3c8b8ff68b5b8c7a3a06e215a7a1564a85f5a90dd943e1eb7bea104aa9913a39f20ec09dfc303416cdd86ccbc6ac7cfc7d0b1a68e35ccc7595714cef499484ca7da78f82e5a1943c5fb4125fd860883d74d2451bfef5141aecafc88c72b722e9ad217bbcb1bdbce1e4abe404325ab1b86ff56385d5169cc7b2e3e5833f1a0534607c44aab62f111bea4d1c5658de))) else (if i < 20 then (if i < 18 then 0x2104fd69ffb7e1a73665882fcccba1604c4a5416664d79e0a0d27884fcee4a67ba395497d922713dcf216d4eb450c0362f485545397f121f653e88def87e2217e1eb3a74659574e950cd9492ab54344937e33eefc90e846dd7ed180dc84db3ae0ac28c4b255016373cb2221362b6cc3f0021d3de4012193492771ab83d889ac3fe467d38824397b77b57f4ff4d74a6e533d080778d7481b8a58edc6c03d3223bcb32bbdae118b84156111da8f913cced0a2767ddefdb8a3eea48478ed9b783b93b19decbbdfd067bb2 else (if i < 19 then 0x2c0bc6f7e49e292c10d91b5c32eb6a9020080294a8a7ac511bfae599e99bd92c9ef79f3d4a2aeb22fe38af153b1fc09b7b389e91266d014836e83fe56b1c321ad29ce684d58bb1ed48535cbacb20753bfa4e3efe7360868473c6a9d004923137b19511e7f99c432b9e7aa4adeaa895369aaf1a8d5a35d949831083e0cf810efdc2b791155c5b5c4798cc2dc6a74318e17ec1ea17d1c5a8aa415a95e2824738ca3ef27817cff8f847380aed7cb6698b878427d351e17c36d0b0375c145b37c015e937115f97843030e6 else 0x2c67a6eaebf4562e1372cb13a24615149ad87eae999078882d63d2cba62cf08b496479693d283588dfb811e0485d7437dcd79ca0c431f8857d998d401e5e2813e653a4d129ae590a0c50de59f30594a4414ad7d7cb16549e30466aef0bca5e78e25cfd2f2ddf4c5bd41b190d469185926cdccd3b0aa633f51d6dfcc1ad6276c82d991243f56733987a6db39adb55f1edad60da3dd8f25dd42d9599b0f58782824629d52929e40e34bade7ce3b7a8cc19a0fc12b2305d6c2c7b170237a774e91aa75cabdb5d7383022a)) else (if i < 21 then 0x31171fbef1c3e7162a6b2eeeb8abccd660886bf99c2af91cac9c8a8e390f2f7beb343c1633260cfc7096ef3232a7e580ce1c10c37f8c774787f2dba721e787712cb7d1541aa4a89f2393ef30e88d3de5659e23ca0a900d5becfcdde282659f034d30b21b86c1c8d75b698597789b75c41715101110ce2004d8a22c6a19cc717f2e11b2f69d7d04d33e12f176136e166ebb8154fd6d60448fff3a5d2c2a2f9925c14f2fdab32bd65478ea3f4bb558cb71b4d2f596fd48240853016f8bebbea59b1431dcc302c5475822 else (if i < 22 then 0x3c4999ae250af1f666e48a2882f7a4bd49fe081c58f3bf07b7581dbbf7e1e5c588cea64ca96517c8022ce595517c74522fc55facb6de0dafd02279a76f275f69c7410b7d5cc92971384acdde0c01de2c2e59f85f5bdba8ecfb6735a423f8fec3d0e88d1d9762db415935ab72644cc68be09a786cfde8dd7a7ee5746e5e27991541f915ab2a3758921894198d7a0bfa4ce4dd4a113c235db2c5084b0c59db4b0640af7524a43e5684f81a7c094f9db11e5cf908e5b53ecc95ade1ba7a5b63426d2c7d7be9ca384f1a49 else 0x3d052452034e8456c75c71bcb6fcdd84c7679839a402ab6cd661099efbd4ad60411454643834877d571fc1e4612613ca66e7e58461f77b749ccebeb9408aea9159354051bf85bdfa7ba8551bdaf369f0eec2438f53ba0545cdf576574d44a43c70ca3ddf1d8cbadfc98355161ff6a66a296779f4d318945cf3e09633f8a5530b35caa2c7e2909f8d85682f966fcc6404ba6965e272a4d961c3260178c1c4067ae64179e70219180c860dadd6feca3d40ff35bfc94ea60a3425205ba11342d8b65de97e92ded22b74fd)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok15 : tested cfg 23 offset 15 values r15 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r16 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3020637f92b2eb6df36c36319442bd522831fc0088f0905c21870cbbdd1b809b7a67ddada846a0e39987193c6b1fb6f0e1cf099784bd8246b704ce5ba91e454db76259399919fd4a39d8f1587996cdc8228d53907f8526d6a4c5a9eea7234d83db13d543c25794830f07696e6d7e9b92f118e3663fd9526492226c81a10afd525372bfa4a49d5d61607338e5860fc6ce97edc802301d8aadc24c3fb4d9ee0e03b71bc0df3a8fd7a644bbeb49cb5e7f2d4ebdee313669ba8ae5cd472e61a33b46460dff94bbc9a9b437 else 0x2d6741927d487671ada292e1c4f7440e0efadf53ca0fe35df1ab757dd3abd15219eb9f3f9fcb39a1e95d652b40bf69ff9bd69df4f05890dac7ce59b18214d7c3520b021fc45815e11f2999d0369db1684a24036578fa790f37d61f39ec9a73aa9807a801592c378b44e8e7c2d79e8c048f835493229537f2651850f9548e290f6cb015cdbc8f854c17e463a33f42cef6a7bf0ba8388486e55c118ce757a6e21c55e171a09d42689801a995db2c35d75a4aa4897171794ba172cd65ccfd331b827c8879f86c35fc54f1) else (if i < 3 then 0x26631b22f817912c0a64acb9112d890fe2334fd1eca3b6e1e1f8d923d8495d2687ee9949de2f7ff96c6072960ec0cc299c61ebd79dd6d19dc4ce76de94c55e90f3493f96ee7c19a245cdb52171e0e35566efc89ac585effd39af430af0e7dc4d724f98b6b897a6a41da6b130e36198cffc06e1ac2d125fdeaba0ec9f96c7bb69aaceb4579c48cef551729152f360fd0b0c0f7589179f80d0d45c0296d31d4b5a4a1f4cc6416ff58c4d8dc88db38128618e7300f6ed7792c820b29ab597fffca93a1eb0a7703edd4da8 else (if i < 4 then 0x35e034f98c499bc04044403ea38bc72b0744ccf6dade77b0b9804a1ea2e3fca22a5995f205dfbafbec2cf3712c204e9b1c5e85eb7944347670532e47e8751d842f4d04b68dc5bb771a807eb218994e0b9a007ed51f353b75400abe1e8f829b551435bafb82fcdbc72b0160239efb3813bae4e9ef460b226e26d00f402947f2acbe5b140882e7fb3d7f6e0e802f839c30bd905f2ed6ecbc4b533494c8dae26d5dc8eee130e20dc05818649cd4bda70cbabe28215d0a353e24e81847220ae52c1f8e423d28d3dcfa40b7 else 0x277f41490729750dbf054ec1bf0ae54c74df4af4e33910a32239339d28f97051184d0ba8b30d974bf8aabfea41877d694ccdba5762ed7f924cc709d6a73c1432deca74b59bef25fae801a5f47e19a055cc9384558cc3b9e80cfcbf15dff491ce0116a972ed0727d0d8e9ee41decd7989b04b0c7e905c1e3fb99d1b68d875ce088fffaa5ce69624bec087c9a3e2492f3304dbf050d580b117df26bf88ac239bce5dfc6bef40528b7db7e73be9b556abda20cdb670bf7a016dc581722fcb58fca1b1a3ec02bd23d3be5a))) else (if i < 8 then (if i < 6 then 0x2e099a3a48a88b6f1e090889af377edfffcca81432bbb722358e7d0300911e511827a5f31490f744d272a9638e7149c57980e74cf07502d47cddeee033c2e5f40c64586b795dfaa6063d7e060d523a19b469aec626c185b5d3dcf2b32573de567fb53a620dcb22293721511c2d4e9bcfdc6a04c5f5e5ddc8eb7e6194b0d69f7448167b319448f9d50091d9fd5edc8ea6de3fab5fd746f5b5db8a52bc6dc78afd836261ec88c44f9637a3cb01813587561404c28f7fde936d97c3dd0e16d57170e6826a54dbb0fb94c4 else (if i < 7 then 0x29277c57135570d7ab6e69dcccd12056f2201b1c1cca0294e5feafa88cb5565d3ddae4dbf01bc6872e4d3bc2c87f363d46044b74667b620167435ad2e56c00985fc981027778b84e22769c5799dd4e0bf42d2d5e6fc76898c441e2de92728056d08fe8a8c2d9c951cbd78803dc2e831ebf1f0176369f23c6e979c3d56477f3be6f2153d82052eb1b5d5eb8889ef254717fd38908daa3ca666f3b9deff33f528fa0b5c70f76fa1c5d829d9febe175f6356226317d77ef4d856ceb5655931b21e2a299570c6798ea8bbd else 0x2d462739faad68ca1955f86397ab427c4594d8c8eb6bfa11a24540ddbf6c9d95cdfc2fd47fdd0dcee6096036ded156f98df851700e3cf6abe3d056df1d300e127e1460fd84805508ff5bc901028c905a8d9ae27240852f310402dafb1d7054471da6e610977fe999355e4f1ecb1c72bce4ae04fa940b482b348d0b4273b7efc6862f63d3e2945064673f9b62c049156ec84371146ce3a0869009aa9222d2b52ca1a3d057be296de3f986d4616d8df4c90e3c388db3fadcd1fddf2b6efa59b5919ee8e748bf4daee8bb)) else (if i < 9 then 0x259ef0b2d919d7649ced8c035bc8204bb08b32c717b5234de3b1cccc281b0a5f5f5de86c0cc0d6db7f291bf71fe72f6a69ecb5ecdfd08a5e3786f07315c9b7155942be482ce3661080ad81410c7959b606078f45cac7bbca5a8709451964cd8e6de7f4c6d493eb3f048e58eace6c0d631e5179cb0f3754876e0bd63e243a9381656bffc90f78a27e9b7b4a0ae73cc9b155ad6076f2273741daabfa476ed10b3603ca291a94127810850c6d00910c0a041c1a891c42ce6a8fa285b0daeec75df595bfe9c0410ced7985 else (if i < 10 then 0x237eca5c6333e0e7547fa1ac20a12d9b85372afe3746a5411b4ebf3e494fa983f7488278f21998c821a58d2becac8071c085fa539ed50abd44a7fc056f92e75fea2a641c8d103a8243184f32506711cff16e75a2fa525f1974af50801be466571f647631d3ab483e487436ca65d032ceea7eb995f5233a02c723a56e0db10602683b11ee8060b665fcf2fc7d5e92f5c1d92e8a92a87db4ec7300d4b1f63d339ca65ac19e7874c68fe0079d59062beb0ecd8a5fa4d23ee0e38f68533b6a122fd73da2c603bb0740b951 else 0x2841c95eda01697294632423eaec59c3c3a9b4a7141f9be1bfb4ccdcbc3cddc8ed8223699bd66833d91a1dcfdba112ca685e14e9e8e8174746c793bbb68bdee9c5e9ad0ff056c57a1f0918c3fd91d6078f5ca5456660f6ebf1b982b6d1532819dff710f6d3d720ded5eb8aa1f460386157eea2e63f292c30a21a9d7b5f8ba96534341f900497fc4f03571ed7eeadf2e9448c1a2319f3703a0d3645e06cf59984202ab6be1acfc720ec990e648fbcc940a6f70e0797b303ec77ebf7ac0623ef2325c03b0b35c1f509af)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2f17ed55581aa0a79a9b363e8306bc5787440840f174ac163ba9a137f6fe618127c53d0dedce2dc3b9b40b6edb82a8ae6215bc5d556821f7708e5f0291c8ebb7ac539bde1ec70f716b294639c00e94437d95be5fce9226aa0ae50bc02531af045f5fcbe578c53ad446517e212272dcd97a9d46d349937ac1799ad70a431f04986d6e2451d23c3f42593ce9e3a93d0394375d2b2541af50483124bfca000b0294f8be95b2e11f9a93221c51563215fa1a9958ab956423ee6bbfa249fd89999c81d3002ae96990d16a3d else (if i < 13 then 0x2960406dac7660b9e2b9fc8b926397210368bffd5f1e8af7315b9767801751800a41be578b336d73195d5c2aba4658b984b7d1cbde62d0219cd24227a1f1de2f9f1aeaac0682fb06494dc2f764ce13c7090d2178748d23cedbf58a22bdba1950fcdff1a59266693ef2212bbb076d67cdd339f94a702bd427e5d66ac5f61d1fc3bcaa9d2085fa8f82324e3aeac168e415501f548f52a028ef7acef5a177475f813681ed484bd54bb315ae114710dd57d8851b9331cd2e424afbab381f913e3a7ddb9acfc16e463ff235 else 0x3987f85ca829d5de97a3f005049701dcf030f0b891e7dddcb3433e0ecf0afe4729f2b5669f091e47473c7244f2107e5c3e99b539dca626384b11a0fba98a92bef9409c57723214bb0bcfc305b263fc6d9f91290c4bb4aa2c248e468a774bcccd96c3ff448e8dfb01945855085cdfc9f1f1fbf5fe3480adfb5b8ffc6712de5be414759370d52162488aecf0726123e5f29500965687ef3baf3dbd2cce041ba0c6d6be83efc67b0dd99a0d921d63039e2342829ef741bc6138ca848fac9f4e30d8a73c9652b52a9c282c)) else (if i < 15 then 0x29e985b77c7d89bb32ba6a0bbd72c57c152f44cc0c3aa1701e7280395d3d92f9a08169e78f8bc32b9e764542b20ab6faff7141efd73a5411b5764459af5bf8d91a4e64004c6c2ae5cb357e8d25a38e88054438460d6772b80ea4dbf98a2ae7e4a3410767a0cb097cdfdd6f7f356700c7f6602ed7927cbfdb0d7504ec13be33bf8f21f4e9f19d8816a78754397976df56529af2302ff6fb5dd6f6c1a93ca18dd42241426ffcefd04d1c82099f416e18a6d764ed56f3d9d366c48cb4cc6f7a74dba0ed1ad73164595084 else (if i < 16 then 0x32e865608edfc95e8f52fbc94e1559587121f8720443e0be9ed25a875c25ab6776af71c50289189960fe326079f8d510143b442775c34572baecfd6371f761ae4694382c9d4c7e0a173dfb4ed4c144443aef56e53c147041b47dd88a82cbc28e9a043c18d546a70aeeef5445dae35e9663b9792e3b3ab516446df459237438de23be2bd03d7c462df02c7a777d1a1b9a6ecb99ead8054af8814f17c409dc775362dc2ac9ce0145ec1217f423c7bcc524d2d0a7229cd497286b591a4fa55898d2b30fd1c5d2cf7a1545 else 0x283112585c0c661f5a035f03736a5c948ba9e1632f3054f49a817be4e23c73ebe9359f019f584ca038296539829477745c07ce29aa1295371a3884056e377a9b0434b013a346f0979a736a1e0098948d2b41b854d7282e4d1c503ba3545f1d92f9e0406e3af31a12e9e1b62f60705cdec303822a263c26e1914c8c4aceed28f7fed658e3a073ab39c6eb9af6a449fb19aa4b60a1b94407d309d3475c6dfcb789bf6d53925142d21810be110725bff5ffb906f9e6f1279bf888214903623bdee5e1de6d05cd223af270))) else (if i < 20 then (if i < 18 then 0x2ad65f489771bd0ea589e19998f2d58867734429b29761a1a43e530274c60fa0f01eb43f64a8dfc5dcbfa2d71640ab556cd752eadc875b548bccaf0d47e083a7a4726685d9929db1c3dda6f921a6f9bb2418d2cd76c7d6d509d8897eca9e3567a3ac881b1122a81e3d0a62db2ac590f8cfd86e053572910b94a3960098d34acd9fed62a625e96b6fccb62f175af465132d8c6ee19842c9cebf300812f6aa6f7c02c12fbdb511c5a88965d96c8e53b8fb38c8a9b9ab0284aa21e390652e97fd54f20d8219b717120584 else (if i < 19 then 0x3c20dce3441f36908f5bf60f565bc6fb0314f26d9e3ead62c5f0f8dc43d611bb50eae24410d9c9669fde558680dbbdecc6970b19736fdd3ddd2b8317e8b98faffcc07da4eb0de2b92341426345203cf38eea0c98a94bada392473abda70dc56c69bd4ce22a97d4de814b7b7674b045dadfdaf6d1df8bc8e0213e5c7e7629bf9e6c0b8f6474c6007c903e128cf4defc5cb2daec1fea42db8da49d54e9895aaaa1d34825ae6c0122f38d065d2f84067c6ceab0cd64eee839406a904be851f8ee20a9abe5520e3e5225e6 else 0x294d12f28fda1f1185e82130f7e11ec177a91da9a12496ed5fd2da18e84818ea09afd1323a95192d45ae5b73b622fb11bdb6a2beaa2e4b919665d56844383aabe215acd1c1ef469a03e605b15061c961e2883c3f08ced277061705c104874a99f15bdb75d6103a0105e11d5cf7887ec66bc8869a385c17851a9db7176e81bc85ed6e7d5501f18ff69b334799f3541ad22eba7702f7a832e783bb9c413563db28b146bf3166dfa7eea56f6efb24cfcc85d0a4d1bba529cb5c2898178eda958539733f6cac43d805f801)) else (if i < 21 then 0x296ae2626fac9d886ffd34660b6f0c3300a2c6b0bdc3258a0f7225250f4845c4b5f7cb21fc31cf150e9578dcf5759ffd496fc7bb22407b7d5f62a84715284321affc1c2368d74cf7abc1cc4786ec755acf29d57852cf512c79c9b690d727d4ffefb2971a6fb0e2021296c7b9d502c08b6273544a64aad2d1e35d595f2f532d191bec08ca12a5b20293435d439f95662fab6270eedab19463e55c88c7fcaef14541a00779dd288c4ab276115f57264f1babdc15944b499736c67512289fcedff034bb63ffa4f403a33d else (if i < 22 then 0x39ec42e19c02d3fdfec45c2610406460c1bc0cc4d7a8cfdc75616dd09705a39366a3f060ceb3ecc2266b409854f9b999cc34097e2c9676a5c9b983df94900728367da9397d1afc5a215dc55980ae6fa56193a43d95613deb5f2357de855978337d0f583ba9e381c929422c36993dc0aca21c799a14ea4453ea25064ecc155a937773144de9956a5f2693fca747e0b706d114fcc5d754849395d3e5c85289d6cd7f1bc0b85c1e136ae6f228bbaf294e2f63218e0cb073e0c40ee57924eef310a3b95ffcd4e8c7e52bfc else 0x33730f3124243c7fdd874dc55ac2add0648caf101868a3f3c84cbab1dce98f4318ba32aa8b7dc6859517789d5bb76048b6754af154b47ce00a20a14ca5b668c7d660cdb6d4a0a1a3bd6ccdfce4bc44264462e331d0b2f141c4ade3fad37655605e4fc670a157bf74914bed6b68313de5de2820d3e85d3c030931b6b32a2e4f3f176b144ce9b0f94ca28a6809a0de3020f1e091e711d008f921bc70f2d70a682e74884d19401bcd98b96b08ece1448324efd963f7b2f54311870f94a4e535e7db15579dcd81099f66f8)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok16 : tested cfg 23 offset 16 values r16 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r17 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x3844d547f776336861695fe66e925c8d4c5be07c216c40e95e2ecc1b3dc81193b7bd547fd13f5d03f69a7556f53a8ff1119b56032e60efd3e6d622033b5acf82521afe8e7c2b093d49535fed21c70ae3ea5ba52e86f6d915267017cf65f5b6270e5042e8ef03682254d9078f48a5003308c484201a34a6b4a6f73babc79d500ed1f91bceef6ba13f66e3ad1cd800a5a944d0f5f21adc5d7dd611529d50e32ce5759ba21e7f362f2bc707ddbd97b21915963925566e315b99b594045b40eb60eb69e67dff739270fb94 else 0x2854199dc90e947cba602b8abf60b60b0e2b2c9e0c9c47c765b2e43e18e75a4c462fc62d2f77700b4820de67550cd250aca2fac37df07a94ba2bb722f1aa3048ae77d4bf731b94b5f33d9a6d14a4225d7e9d28bb083d2fdb1cc121356abd1a977a3a15d5a66b457874dc2fb1f28feffe978dce53f4aa49712e34f9c96bca3a7046e2ca4febb57aacdf732deafb1918bd8f4cea7696665638ae8ded603894451e8bd207594ad55c4b507b20578419a301f6a0de2d2a756aef697e0690f7046aaa1b0e12e4a9656176c8) else (if i < 3 then 0x32e4269381363b68e0f7d0e748abef2c8cfc77e51bfa20a1d6fcee75dd65c7eabf4371fe87b00b7a7dd7bc46b0c7ecbb50b3a51f93e2baf7b35aa67475c60590f2156bebd15d9226989025cd6c582dadedbe231b799df3dad5ad1d1a250f6cb201ab31ea7949bce033d01ae958f910406d2c650d3e803de56fe4ad748da100be4adc2a838ec67a8f08e33a8d26ecb4752ec35c6256e7a3ec7bdd79b45d0c64ffcef6e5a45a35ee1c09b93e85f89aeab57c13964637c29ae06d53b3e4101dfc7b8b54995a24cbed82c6 else (if i < 4 then 0x30e8f292bbb4c7effc00411a4e72f17c6f030a87a93a98ab9112fa00e1508488b607ac1eb1e9308f364c3634cb3ef2e456ffc90d8011c526b3abc8d42e731a7f3498485fecb38a502c9876e339fbceb5c298db00cb211ae2cb66395012bee3583d30c34e9cab1aaddfd84130341a2ae8b6e0dac1065bb7bf1678bf5e0c7e2bd05f1a142c55435d11843f836f42dfc34215d3e5accc0e01548e18cf804dd147b2257fe4a86247dacd78330812ac3dd546399769a15eb145a7caa1f8b8a9f3a40903a9683d847114694d else 0x2b7bd6a920627925970464c955034ce141b0c0b55458e5d83be6577fe47fa9f8cd68ed1a25ff432aaee496273abdaf850cc2922ebc570792a61a17e8b3693410b85aae8bbd472dd2aff9f8dc05b76a9703433a1b5683bc26670215887de719e8a81ab6fcccf303674f60c2920b36c6eb6fa59118709419bb2d0e80a156902a3c5112daf4ac1b69c8327bc7688fc24c82ea7f43bcab9fa457b5d957722733d005f3984b2795608c915778ebabfc8eb867ff20eb5e8af76ef86893b4e0908691ec7871c135ca752b1c92))) else (if i < 8 then (if i < 6 then 0x3a09ecb04e49ee1837a3057600c1878b4930d3eb8e065e8e97f2785569461db288d17af278c4b67d301cdab933b90cd236ca8d452e9dbc5064686bbb8ad123fb0098e405c9f0f8509408ce3debf45f78bf7c826d83ba316b7e07ea943ad6119cefabcd73f76fc072a3798e2a293b13809119d91de3a6c627fafa498bf6d80cbf9148fbf57a5e0571f4d7705b5ce6dc2ff12fe3ce709e725e83713fcf446d6067d5bf88040145747f7c31e08f8cf4b58955e939000771fe107023b67b4a677036c567dc68ae35b1986b else (if i < 7 then 0x40ee1bf1b2d9fe50a3220343730ff08b151bd214c799545db3167fdd9bc1a7c7d0d65cca4b22e3acde4832acbf303db1105175b14731e9bce65999c71ff96d3f0569b965c278255b539275bd82c793d87ca01eed2bd422a250dbcbcf35504cb9eb5f32996d5df55f425eecddbf4ca3c26ffafcb801a62be967cfb4e02369d09b9affcf6dc4e7f0433a45ee2de00a085f5128d2eb7126acda4998735e93aeb1731b7ef1ff8b3e0dcb53b5e04073dbb259e7edbadbdc353fa1bcc36920b9e2fb0ac3d67805893a30a49e else 0x376acc18b00f3979295bbd14725c49f231b6362a60ff795359861bbfab5937f0dc6220f202da018a9dddf404146e14dcf838f6dfd8aca6a637b5f8c34d072c1f171cc00408c2c26713b8f4e507f41a56c71cdda596b8c465ff97d201f6370d5cff471f468f01061a64199900dd6583dcf52c6d18f5f9ea766cd0f9bc5686242c8f3edb51f7d598c35472c4586b16b3d39cc7a2a856af87975535198230a0786192980f0289b867ebe231512b06d62e9e9dafb62b688c5d437f1b808f1ebfa1210aaa3ea6fb905d7b53)) else (if i < 9 then 0x2bfb6d62b9dcf17877ac541798f3cfaa4ac688d8e482e506fcb19f3f0464505a5744d0d185eb5fcd8bad2c4a3abd85072a3686145fe53f2871671bfabf9ee530925cea99c4cb237a952809a14c7aa65202a5cd81cc1b635950630e750778301ee08da976735d207fc988627be6ac8882fb41baa6c78e388403fe060905d20e9f52f74eeae002214445c027de67723a6827d242be448625a14eb4ad60664cac63b4ced738696a17c4dac658161991ad051247b245294437ce92877ca67b4e1296cc60d312a59bef233f else (if i < 10 then 0x2d1b913361c69b9177afaa36872c317cf2ed59d9d9df9d97698acb1570580d0b734b69174a1c49588fca5ee42433398fe54d0da967cbeee0fe2e12f9b20e5e8d55005bffb9cab0e2f7dab8d38db4562ee10c6a647c493cb23a2c092d9d1467c622dc54d1d1025b5377c22a0299287e6c7b9e8ccfd5b79ff4d589d8b1e6e0e0b7a3849c9b5991112e49b28d5428ab827638957f168cc564841e6eb4aa338a98aeba8a8e95b30618d5c9cb02c7715331ea07fcb0f97ba5d29d53c410017613802a31a7a630e4dab7d461 else 0x35ac509d03207909b66d9fedc5ecdad0db67b7dee2517f8176fd82d6b392872d7028d8cf5afc65777183907b886a3dd5f93b52d606312860a1186bd7a5ce847767f72545eca8040ac677b86d4959e4d92247dce368d20f8ee1e9bde0e5d57604b2d08fa158b96b54e8daf0ffb376dc128f9c7327f3f0b949a1f04aa1ea50f82ccb7d23f981f63699938c8795523dcbbf6bf7e2b854f38f928a0bd30c185bc138e9917ada241eb1dd4efd5958222c55b4041de80bda393533b9b16f2e34b52918311b43cfaddbbcef7c)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x3326770fdea7a9f81d3ed0731fee448b60511287894189d8b74d0e3eceabc2a088e7ff8ec21cb929e11f9c66bc19781509fd906495efcb29a24ab95e556a8763418a2142f1699c60c98922abe1f01febd174734b13f4ff2fd7f7d4caabc6d1700792311dea6108d10f672e08147f71fbea9eb2c756ab4557f984c7fab8358ce3f785b5c65c665543b5da09e7ff77536a9a364de9e673c39c6d19127a61aca5d77e0bab09cb8b0d37d25f3d4457aabbd355e99761498a422ad8c78293ddc1449c775b6116b68bf8cfb2 else (if i < 13 then 0x34e45586d70e5047aafbe134fea286315a2abf5d34897df85adc99c4f1dbbacc1620acba9a3c5612149c6a374b2f6b438ef55573d984bffc88be71dbd84fc7a6ec871791087510888c216319121cce1ba1ee8a06c244492410216c34cddf795ae8880b99d8021e734889da02ea31b9be12a7e40840649f9340cb062b2b7ab00066a6b6c4df3c7edd386d017934e54c2710dcfcf903fcd9c338b130da4527cb4991813124a6c28fce473edc9342b93058a9c74c2406e696259fcdda22018d72c8bfe5c81a62eab29bf3 else 0x2aa5aead885256768a1a6b4a29c6acb635294b88fdbdc4e8ae799c3b45b4c52f9b7d8f9659ad2ae08ea7866f229e7929d8b31a08133d50e2bafb13500328307cc95f0968719a129718e5722dadbbc4b02f7dda8473142dbdb59221854b3bf387bd82774d85ab9040e859c471bfff1feb505abad5fc1b38aa3f7a29bb04e6bfdbc18ef814f0aec2f9561590d441fc9a2fbd0263810ca6326e3e9037d744bbac9fe72b9a74323bff51380269abe1a911086f769268e3354ac5f3b661f0941bfa09ad3cb0532ddea31e5b)) else (if i < 15 then 0x33a37eeb27b352663e2e6e7868b4ce84081b49a37375dd1e4d4034a71e95bcd867b201e9c200e04251088fc9874bd8e495251effac847de6f65f4a551cb9e2de64ce37ee56f399a04445dfaea65665c53b85879dafebf14a164d49943d010e4857a46388c5ae32fab646101617c1cc531eed8ffd723fe83ec3f67a47aa909fa97ff8380b20940cbf715202ae5adce4e789320b502479373269c9fb6dab3f00362b6b108de39c0f05d0d380effe8b3ca8f3c509818daaed8112e6fdc7b7f512746d7b87d93f94897cfe else (if i < 16 then 0x25a3bbb636caa6d802b198141e5b814524d744f3bbc01512718a7886f78f68893d8bc3ee6769186ab1901a3a9055a8f2168181f2b082a7785254ec0dd346a18f54eb40c00ceffac23e0e3bb0516851db1eb3761aa16a8122eca97d71242798dc150bad0466a1b057bd72d1b91982fa6914e37012c618ed5b71df51b2bb9f5bd32f1a99d0b1eddff0b757e98757af9110c2035cbb75270d133e9e92ad5c37e12fd81c5eb29329dc411e0dcc9c0d1b99fc04b9e32213c7a7e84c89047baf830c910ddad978004479b67a else 0x2f80ee90d31de12bc3845e22f5a552092d27eaaefa81114e2abf9f476890f002308803cfcb6d0143b2bb5180c7c2435cc85cf6ca8cfa75a73d6e765e5fc24dfb9ef5b427f2d1bd66aa4181669fc7c32f0d0e89378f2c4d64a80201bf52df390782ea08b13328f52af1559dbd206032d22346128ea6d753971f8c90009ff4d1d491a8bed05c1a1b35308d7921f31c895328374c774c44494f8f098e93f34c936cf27a3a2c0c39a77e782354bae6549085c41648094bdad8eda6d0f576fba9bd847e378a1eb67224a74c))) else (if i < 20 then (if i < 18 then 0x4aa9aac7cdef52ee036bc0efcfe893b98d00f60b308cb3b2dd62f6f06fa6119dc268736c5ad32d6f22d7a34e3060cfa068fe4f83b618d44796f15812476a365321bb9e6ed2bacd969876c824a2d5b3a8e4db24815ca8ffc386f5fb54aa8bbb533a543123c9c06781dffb6faa09fa447f5bb6d3029797cf5c0cce785e8568188c2e37670b1d00e2928e2fa6f71f1fcbd6835835d6bc7134bc9bd11e98c2148ee7c96ee43374bfe6cff667cd0a3cd7349c846edf22ae5ffc8d218a4879e420bc302de645c4048baddb8a else (if i < 19 then 0x27c7cc286149bc54a8f0f1bd5cc507b3d3329396883f9ba485e9a47bd427c7c0b4fbbfb1c86d8be0a6d94bf9ec7372bed63c6e0ea167fc031cb54a803eb98d3ca389edb723e020d41f5a00b339cee3be163f5a6b190a5fb9a39e70501bbc306b631227b483859e9c721856e7bb049d36a5f975160771185cca813d7afc5832837dea056420c9c87a46bbe6ba2b0f51d581406b6ca3fff6a948293022713dc68bc0d6e82fe272640c6d744e45a3f747efc486e2b941de50ae43d2b17cc047249c9a8c301b6baa819af6 else 0x2f9aea0be99491a8bb4b5056c214f695ed54ae3a72ded5b6feae48e2facbff9fc9cbafb5bdfb15dda8b877097e630bf60f585ac2144dc61e47a4ab0c19da109b1fd22b6ae2e41ba80c4f9a49a94530da091817969c89239af2893c7bf54f7fd3ce441d85a8c4b396228bdf50e815b621a3122fb5cb206d93f863c07d1820001315c62e1fd229df5f13ed359c0895c149ef194e6edcc6eadb7c63b597523abbb17a1a0162ce21364a37e5ad8205650f157669d5cc9cea4accc2ebdbff3cbee2dfcaf611475c8f2fed86)) else (if i < 21 then 0x2b30d923c8033fae8e10fdf7cc81875d5ebebef96707f8b542fffa66a7bdb2357b0838c50e1e53a8efdf2b8b8362364d88222606defc66a051d59cb26d7f787b4bbb1dedafdf9982e53aa69776fcafe7c2edd915d724f5dd79ed1f4f4238b494577add480cf12d36279567667a7509fb60e162550f8eebd195b287f44e16d76581e092790ca44900ebf75222d0f40b11968f340055f495d20259083eab9e650b8435b0209182d8f1673ee5aea8c70f6d23fd936c5043586da8e26e8a1078a1612662b540e994564bd9 else (if i < 22 then 0x2792f2b4d199759dee929918e25aaf3967ae52ecb34c52fa822c6171e5e1c6eefa22c3d390bd6d7145570d9be7537d4b6659ef130f89d58c5a3eadf6fc0c506c951adf035e7ad55115a7b6c4ac3a88cd72517d866f00909c25afc549611f7c7f5aaf9af3e67ccfe86e5595a4e23770f102217cdd28b77a67ded727b075227d848e7e7392adc664bc3563b9017a0c318d2840ea2ac76ff86023cb72d3f926d71348e0920a4fbbd2e3088b8e5c955eb352873a50cb3835e6eade723b3e51307719cdbb80897bf8ff8579 else 0x243c08510f7d3f9f5eb56c20b4b5eb1bbd051f6443d54be97980a0a4039134dd3306597a1c1e68bedc074e6b7df56f3ce99b573ceefbbe76f2acd48bc4beb76017909399e287034ac3d5182bfa6cd0e3580dbc0446cbcd75c4890a9611e56437eb5d90ecd34ab2e4564ecde0b65ab8275e1d56097f7e16e28d6f0b0890507146fb3df797c2549136377d06c715500669de3e442367b34574cf332cbc0f85bba70cf33d73c5e5aef1f3475cdb6dfb66b4d2e398a9d8d43dcba3cbc96b93657fa98cad57766a1585e106)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok17 : tested cfg 23 offset 17 values r17 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r18 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x27d37e3d252a540e7bd449a2d6cccc445d1f64cc1d14a73f764a4246659edc8e85c8870dfa3490a90f4745770e1d3ee0fc647bd79087c41b014b2c58f3b81d1529a10b9920271dabb0c3ccf1c7cdfec37297bc392ae3962af4609f9b13af68463484e62df886ec7f5a2299914f38c083df22b0341bf73ee887f2d661c9253e0bfd729ac6502cd6508c6d1e6996b2a3991e3b7d1f6903926a4bd620a51f96bab1f05ab33e45d53b106273e340ebab086dbd6f98ed9d76feeda30100d1203a2d5cba7ec35b1302775530 else 0x3fc4c0c05a887eaa17da2f8373f266692220190cf46003af0daf246c60c2e246a88250e2e7f1f80475ca5a18818f74ea3fe2d0dfb8a8f51275c096592c4938a58a5a9baf950a582210ea2bf6291ed0f6be5228a729a6bdcd414eba5477d252ee99a97b2f81ff1f56e892c82641f3b54ff82c63e3fe6a165bbb9fe8f6f6b57e173ddf22178354858f8460bb1d64d76510f3510b8514e64ed763a787938b9e4e0c61a8711a824bb9640be1b05bac19f706a60afb7e7bcd5ffa3afdaf69a58aa37fe8bc18569552d34032) else (if i < 3 then 0x2ee8002b5b0dc4410cb265fc01dde6532fd2c6c0180b6cc4efc0077491e56e1eb970d597e5f856167283d3dc711bf6ea47e8df6a3a7cf00d06f821beb257535df7659577aa30d07605aeb56603d5f3f432ca704f1dae8dd79202c42e4825d458ce8e3d3eaa30287f66a5d9f5283f67a05423a34f9611fc4e0fd8bb8d657e91ed38dceb3431dea735bb8f7845e95e5243ddb4bebc478627372e8f4b9deaa8ca52b0c56d97a51c618abf5feef1ce06450751df745b889c4e0f4fe430e7a566b3e9eb28098c76594af942 else (if i < 4 then 0x2988517616cf96fc120620be180f4d238db7a5db1b8ccaf72a224b08b35404352cb1e0890c5f18ca6fac13be909734e875a61ccab511bf5cbb550a293b60cad9f1d8c9da92197065066ffbef758355b230dc4902f6fd743a1586a1b34059885b465bcb2d0e92e02b33d9bb1ad02ca75e3cf5a52701d288db10d9da0847d673ed425118dd16380328d52ce3fe9a69a9c54d9a136b967e6c365b8339abbbdfdd46b8cc989c1c52abdbba567d73fbc98d5ab232af3fd4ce8f80de2b115cc585a2bb2158bf741345e3bf77 else 0x31b587ce7fedeacda868b1e21d750a9b1f8f38d94120bae2b4fd703fd4f0e8ad76d29308df425b47978553590fc9b33efc822f1cf2d45eabcd4aa195ac0c5202a726a39dcd0508f79c0c319156727950af58dcf18e0a1f984a578806727a3edcf147bf184ef4d123299436fb0d4255f85fe06e48f09ba21f7a84f7236002c0bc56a899a404d250bab24e33b0a0771c12a13b47105593709e02b5f1262f30a8a83c5cf838b9dc94cdc3306ffcf5100f76b864a30eb784a35518616e9fc293254701e07d5f8436c7d38f))) else (if i < 8 then (if i < 6 then 0x2ca1324f38fbc4ba9514eb6a648b7e802d415aa0655f69995b94e5c035c48d7b6c15ba8ea639fa984a04a3daa20f9915543e9f7f6bd6c9d2ed80cc623fc542bb56f2d33c59f7d1b55f4b7c4310c00a156ba8caa6a1048abd099cd92a5bd0269e303395074b46ab1d0b517ffccae664414c16f34b29477d1a4077613b719f841ce8e22e3b18cd9f3cb2d76472989ec39560e2631e49d7209904185b6bcba557806a149876dea3025b1332374beb866e4d8693a602add4ea53046b36fcdd8d6dbd89e156a86e6ea6195f else (if i < 7 then 0x25196ba4a9f496b0d026614ecbc174d5f6785be324a3ac9411d84a7d234838d68da97f55dd1efab87daf086b0466f8ba0998f5aea34e2ab74b3d4419605b3c5c3b2bf07ef0f85c46baaa991bcd08a4a6d8f77a2b9b02d3d99e1201d7db1d53539a1d38dc4add4740e7422bde7433383c71d084241fe45c2eab83224d557a4a33b905e152d2b7d426da025e145f033b563c9429d0d5c6d7dde61d782ccc7f089a1bbc470c492dbc8742822870d306f803b992e143fec094f1f73729d75e986348a0936cff6b66255cf2 else 0x376efa549b4c8e9c76e13c80c6e345be3ea639e24933ca7bbd641b610e81ec3d92280d5a783582dbf3c0c5f221f165362ad00ee80deb08fff697d8fca39e9933c32d3a56e81e77f1f83bbe906bbef58c2f73b54925461814a6bf27ec447a62a013dbad826d44533198e807847e0a4765bda82ab5321f4db54d17cd09875286eb6a36fce3cdafcd93c54463a6b091d5cbafd7face5f00b557959667a09073f7df0000aa79d18a6212713f2742809c906784b4486f1a727f6ea660d1990f8dd674b99dc39d65b28312f6)) else (if i < 9 then 0x2be9ea6b3f604275be5aca3a8ea55c37cb54f0a8073eeea18f3acad20ab7a04e94965cfe4b958faddff9198ccaa3162c89e3ddee5f676965eddfb5984bbd222f237dce4d2328e25ef269891c22842ee991ceab68848e593a7704547bb6d6ed37837c51cd7037adae8f55d691e205d72ca0c19c3bc8d85d03151740fecaf8c692363f89f8eb2cc746aa152f9cf0c07f474503e8d708cc38c8f20b250c1dfe2c1edfc64ec1fdf990df2f7b467adba86199cb2e7d9c40aa064d8ae3edb00d28d6b8e770dbf074b98d6362 else (if i < 10 then 0x2545612782e4823a11e02510b2a31b12e272408a0254161704fc861a77a3ac54706d0a081321f5f01f0e2a3152315f9b653a29a17cdbce962b6b76b064ab30999d0d110196e81be407fe5aec31245556c9c943aca88d97006daa721b3459f18c7c9c7d0fac816daf44b19a007c56956668affcb5f31424f7993ab71b9ee6e2598aaeed481bc690f9295b021706497c1739e9cfaa279d90ea25f0e4ab8ca2d0b94d5920581cf390c4b3579b821c1300ae701805e45a341078982f9d872e43b9fdaed14d0b4200d9128a else 0x22bce5aeaef8c1fd84ed611bf1017486d756b8e242ab288f844d1c8425ebd3811f6e4e8f09cfaa7980e43f1c9cfffefc0f4d039fb67d6addd3cbb7f4c0759c763d4517bb2505b99de667413c86187e022fa7c1666412d07010916df107adf1fa6282a2cc4c6175617c20238169a3aeab948262938874287f971892555bf4a7204e5cded4e33acb4fab765adc10939c8ebd582ebac3fb75bc4154232d08f8ff7c2f0762243d93da2f78a7b699599713df77d69fb7651d4e23223ff1a4cfe8d0182aab23c3fa26a9229a)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x35e20fd01dfdddf90328cf2112b0887923d1476c489bf114257bb2c0221e3af17cd93801af5f1d2d261628bc2f58ca94772738e3d8f4f17f8a679c2ae71f82875f3ece1abe8e3a66a377d1bbea2bcef59b2f130a77d0addb74eae21400a71b5db4ecb014e9c64385d2dbc02c196cdae9a39e0bc6cc330d142470fde2a71d5c6a3ca7b4365909d208d6df1ac9e7aaf1e29959f0baab61c98fb616f1fde341a31017d080302d621dccdde01eb2bb9094f7a1666df7ed12f2db8a85dbc926729d17a1cf6dcd1583c65ff5 else (if i < 13 then 0x317e739abfd7046fe9374125126fe0706f05f6ce64c354347175bd14580c6d49377082b964f5ebd5030dbfda558e3edd763e3e4a9f4a1cb1b9076a030f91382c2f58ae4e148542705dc458bb309cecd1b215b1aa958c3febae4f3bd2056bfcb856af01f73d5cf6fffdc0215b94dbde1a3a9ae7fc748e0c1f3b27e5b89493075b1e1a073c5e57f37b7940d1655b31b4682a8761307255b4bb857eed672c435099f3764070316cfcceea1832b3f4f8770da84b27b7eb100bb562e0e851a1391ba8537f13efa08c3482b8 else 0x2f7cb8771bc1f12edf59cd3c85522f99870b4df932e288dbacc97582b426432f4267ed5f2840530a084e8d8d330be403298464774734754c897da994135924e69aaa526874fc0a6e7a961c1de827d6a98def52ac1df35e8a64e7cfb28bb02c49fd72adf2d1246dcc8457ce6481baa5ada4ffc7c69ec21104f946f4619684983118649747b9d1dc2b91376095c411931d12d2a6101bced960346c215a10c3c9d01ab19d1e4d3f33aef1cb05d62f29ad0907779757ef2eceac1c836ed6aba63c6eae089fcc4a679d8d38)) else (if i < 15 then 0x24008bb39fa64f73af968b8a0e59cacc73da262da0e36b52f795bf79a23f290a623cd43b2ca3fa504e50d8ab34c6bbac7c2826859630bab6c81cb8cc63545990dbb697b7375e0df9b520f0b3955e14e523be40760ebf5635fb8651dc641d722fb522bcf850de76477d7fbaa742dbfbe281a881427a158d2dedeaac1a2610ac520a6d66000b80f625a19ac5e84e7c7b99ad3d47548a1038f1c301054421c96f0d082793c43156aa9ca6365a1a053bffb88ed713a1e2e7e8bea52a3d78c8b83f46377c127cfa01476297 else (if i < 16 then 0x378df5a65ac59005616e71522548df8b99440b1df61d8541a4f1417370c2b434950a1faecb3e47905643e6f82dbe2e3e5f00d385fab97743b862efcf807df9e667e59bdea57bc3b878699674b712eeb880ac45d09215af6901c347520c972ae585906fe89ea7341624e5b22a585f0b14f9fcfb854341da909a6eab71b7ecf6f9ff99341b3b40797b9a689e5f034165021e5b25a9d7d4720aa0e7da668f6585d52a7a09f26e493ffbf00a532e15612dc8e8d2001194e877e3631ceda4254ca4820a7a98197e459a4ad8 else 0x2b0703d5849c47458af93fa3c275a116ad5442cfa8ca7760649e5719a885d8330784daa1f85685b77749a4de8fac152ed38f6830472f6762dea98ca8be8d500d14c2744bc6efab3dc2878e66e39f5d008ca53e66d00d5e9397618b1421d05202635b3343ede7935e2d8bde2559136b1d870ef117b38df11e4a2745eac633498c0e961335a8343b0184b6503ab7dbbb823e72bf264ad9c531962457e64898565bafc984d5bdc08942d1c8d3d74fed22a006701e88e852ffafa9e2429c186c447e89aeb0174c5f3c0994))) else (if i < 20 then (if i < 18 then 0x132005f1a87ad317b06fb6f19a23d531f6a855eb0ab9831c6f0fd533729c6870d8307bb006efcd1c53d976b11338cd73a92a5bec7e67e42a529af96c965bdd30ec77bac800c05bbb47e8e1d392dd4c42742808a4688e2b7ff99862ae344da008294d0f0af442b122f91fac55317c54e5d477f6c93c843168d805c548359066a01f7f4960681741aa54aa344ed795de9644331136945c4df447d058d58fd189d8d1eff664f109d811be6e17fec7e1832bcafa957d21ae8d14a91b23a61ad00eaec9126a1e145f62d975 else (if i < 19 then 0x404ee67fe08f5e4b3dc18696980ddc93abc79831d341921c9ced8072e42415d2b9a3641192fd8149921ff2942cce2ebdae9e26a663cd9bb33d29db1e6539a1fc5d1ce669bc572b40482d2f42dfc722d0634bb4f36229db4bee24ccecaa27c9a169ba1ea071578792cb739eebedfa83df75b118bb8f53ec328303994a658cff53f88fd4c72ada168e31d2a2e71aab4cae1171db45b0afd6cff3549f1429caf1e64cd9fd90e998d893fddeda21737951b36b65e3158cef3b412e54fcbdca5af696c80e2667865bba38d9 else 0x360e1bdca1a967f3052f18898964aba91c7713405626629d03bc633979a5f3ce3700bb99816c01692bc6605fb1ad7990a2819573ce8c326080cfd06f90d7fc392d76fb93c3036755bf9a84f1df0551c65540b9d11eae7871f3acf6969b442463c14f55b2f0f4e67fa9d528f9085159d01cd59882d541dbdbecb2b430c659b7d041043cde6ac46e17d808b0e45e5eb0c42d50ffe5e4926bb364a43f0229034c9d2290f0a1731b443b3b8b041315b1c419ea7ef9d83fdd22a4166bc265c845a8960a2328f6a491fc2ce1)) else (if i < 21 then 0x2536f8bf8d221f36fad341f272504ea37d48f0a446b6c3fde72f51aa0a341edcd7080c312213eb7f820a0a28e3525df723ec395e795b959f2058900f14e7c704527c1f99e08bfeed492aa9eca53210cb6317adc43c65d102be7bc02034a79a092b8a7be249e57421e8fcfdb22e73ba50ef09d1de401cfa406c18a7c105ca8b0f75707ea3a0c92a32feabe5bdcf8e64b6bc68a9efd216e48c64197b009c95c528e7ae2591049356e095b482789e9fef420a98d31f865aa083d59d84289104c7555db337af3f4ab99fdc else (if i < 22 then 0x269de8ce77a8adbed7fbffade3a84da13bce4dc7627a58fa42aea5c045d7c771ab7bbf4d9d21863cb82757bebaa0eb8311d143298116d2be90f0763314b92efd7378fe2ae2183552cb4d1a51caa4cd96c106174870621a1cdb7ff0dd04c8e53ba47380e5556db982ca51f6aed6ad3fc19087f50f01fc23195160353dc56f1d8d6c670be799df7394482992ca83c7a151dd280b3b1e3bdd0829f3aa561b7a87ace84938e3846f7a27a2bfb36f60fe3b53587387f1be2458900666a7365015c64341784d7d34be2aec8a else 0x26b6024f9ee8b1aa3bf3b475ff1c492cf5397ff4f6be2a5f6854bd6ad5e32396896fa69743fa4142b170d8ba7b6ff604e7a6a9d0d3a009268574690d56a90e28107b98681d82283ddf915971b14fd6f4da480451cf0a95ea5cfa450e57b6be4ee58f53cebed15b45525e5220b7c03202000e784ec347b58cb12adca95b0eeea9b2ede75463c36600064ad108980b2c023c725eeb8eaa82a3378071ffd6a9bb549d5f11c6774b4020b9ffd1a19145733fe18cc26f8c100c694dde771e722ef9e950c70a8db27663137b)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok18 : tested cfg 23 offset 18 values r18 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r19 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x32d54e04773e7ff9d9ab80d3d2d6d8db5cf6c228c548cb0250bebba39382fe8821b22de54d668f0104b257696f55f8dd6ad07f44f6e60f9448e327ab293ecd191dd67466b0607d4be249bd2d865a638b98264a93dfa8d9063e5e1d2da548a6178a3f1630cc1ee94033ea039fddf2b724d0280d02e5f4c88922f94642d02596f1031375037bc98f0470dabe7266bfa8f8d73ed33fed8f5a3d8e309f107cf906059431104ff0638e6bab3f312a5cfdb0e5f2219093f3be648da326b97d01b118631aefb96bd8cde14d91 else 0x2b516622695fe184e09914a3e46308803a83b3a114757204ad7275faa200ff8237edd9b6b77b6ac1e79f5296716f75b6dc670ea900b593eae77831ca2020f438eab8d46e10a1f2622f8ac3b810b346c223ea5920448305449936aa66a02948ad57528a5b23e27dc26642c3ae050a97253d4b4fa8226691eb76788eee34c3a8a08f725bf5adebe5ca2cd282f9ce9441110b5f1c052a4fafce64c523581daf3433032b4ba938fa0258eb551d412f3b7bbab49e52d7166e33e7f8bb3241e0bad2eb4f6864a00068989d82) else (if i < 3 then 0x27d609d2a580a3c85e36c8158fd05f143fb0553f3ac3c909d6336da59ab077e893dfc061f578126a17044166bff5ab9fc9aadc78906439cadad144f814cb563286baef0c18e526c4a1d0c404d2409110ac805f8a1e12ac6f1785884903a90df4eaa3702233c1c816a73fc489e53c8de8ca362ea274c37cacfa3d272f4170d90f5fe0ee04f56535af7b0181c047c7475c0b5c57afd2be1c1cba23324887c83eb875e3692e5afcfe9b57099040160bbaad05d8e31daaad2869a073d6814b4df575bd6042630dec43e6c8 else (if i < 4 then 0x3e880210728987deac5af798a28293fa6420bd9ba3023ccb2b5f46c71f466c96a425502e81e401c902dfb7c9302f98a415a58c0cf449f5e0167ac2b50d358f1d3d545937a5308153993ca6f9683705af90c9353dbc318bfc5389f9f67eef81972b24e19c98ec17d20239ed5da325ddef064fc5ea36b4da3a63f158745d328b0fcf9d3b606ecb2f36e77ca47f965a01e035af9e0faf36282f8e9a15dde5ab4c6e3c3042ff09c07edcbca03cc3c829a876f9c128385f291fb162e03c6cecd36711c6c29dfef71729d150 else 0x23fbc2d70baaa3119b8fdaebd501ddccab0c353d2633d74a17404b190082ea81beed4d940c1a4c05d8c440908f15f5ba79c2201232e18e69250b4592bfd6c5834f592c2794b483a46b77b77396977970a33789fcc56e6fa665dfd11a30d79c434dee736a9fed63c2e9372b89e9127f93524e91475922c4f8a046e8095fedcc30e26fa4798ed86956b0bce1b05cf3878daae295fe75f7fec314a7f35670ed1d5aea9c3ade3b83c487c3543743725baab0f8619f94649b5e440c9a0068f3c892a921e513dfa2a8b0260b))) else (if i < 8 then (if i < 6 then 0x3c75da703d9b7e77a3a5776f4471eb894665faaa6915d13a9854fc68784b04ff4789ff9a1148fb98926cf29e5e5c1ba5cacd5ec9e680bb7e8e77c86816c7a8e9cd268894979878359fa09c01110a382451ed33314f095272afebf885a4b62a5d1f3792d448a36de5e62888db4aa7f5bbf2103632248f0b58ec9360773d77758f624e332eef8ad582e1fe5cb009f067e133cecf53fccfd5cc80d61cd55a1ebc070a0b5f90e1af2875a0b1561b0296ba30ee870f2af8f764633f74943f3582c5887723068b2ffffcfe84 else (if i < 7 then 0x3004bdea5ae1d88467cf6a9fc6c4cfba669216ac50f79d99231415b4b9af12bdb394360dac3e860dc05a82c787d5b0574892c8435b783b872db3d45112f7bd859c071da5f39a9f5e3c3c78f1d197281a10be42b1974ab14f5b8974e64ab7006aadeb51eb326dfdd03fa913f7957f08cc267916d1b8614c9f8a581b54fb6c29d053214a21ac093720ae26da2609b0a7f4847fe5800760fadf99bd93452aed466853a94349ed5501b8dba88edf974c4493672955d25c2e5c9a9fcfb273c7f6f8c87ba68c0e389fdb6ae6 else 0x3f589b173ff6d09ef9aa0f82777a2509e0447cef52b7c601f3f00a1773dba228f963a0957ca1742d01235972807cfcb1b9073efad4a84f5d1b14f57585e31f879efe4b1254cbce41ac67186cd199c78d3a2a7a0cb52b65972ec26a62fa24ae9dd0a7bd5c3f64313f4112ba8078b6a99c6b71d5b57331ba61d2d08325e740aef52bdb835e8faf468a794d7c1f17ef80fb3576a4901135e7280239736971d14ca634a0fbe66b386acdc2c49ff50dc0599256397ebfc18b08cb020b0b119a5e277c61e2d4be63ca8f75ce)) else (if i < 9 then 0x3091462059e778b94a06882064bafd7662394555bd9202e195144cb8ef717e42dc7341d422a4823a39cc1d0a008727ba59518df60285a4e561993f4c8ddeb7f61458a966b12b3fa0aa5e6fec88781522232310ba47bc6ffe03db9850f183cee4c69fd8d938e9f69986c1e41a3fbbbdf53387796aad915a92c8923957ccce2c82ded5db95884a629e2cbf53ad5e418087da5fbacf7810f1e1a92d8453066e9486687315b252fd859d4201d7a59d9de389a39a5de3e0f76f7bf0bcc2de0fdefe5d962f795f3bdfb89feb else (if i < 10 then 0x39a3c5631d4c13c0275694b7b234e27bfaa84def9bf1d8c0db887704e5b1ade6e75737ff74d25d05d33ed4d5dd9fdbe0e1295de62953233ae5704cee7690c872286267c6c3deb98cff33cdcbead436efc7ed54d7b7b872c18599a2dd84b67863ea9753861ca5edf3e4f8ceab4acbb6e9d5aa7f2d42fda1301a304cd9791cea3c0e5832c7c275ef6e408ad0b732d43212c401b036f6b3a10511e034d8bb487d78d51d3e233f389460e12408803bf6651ad9d966ba0c9a8ae2bfafd4d0c77d98072637af03fa081bbf6b else 0x2c958bcdc4ef7111e2d401c8e62b77a9e2849a1d57de7aef31b34fe5cade0fb35e9eb1fe4bc985aa6539e1fed08cc839962b99955e4c94cd7780ef0e484b02ebae622085f32d32005e559ee8a8c3cac9b62ea700cab4872c7167cb22435e143ac504e153ee84fb71cde4ab86c5fc51ddd27840bf6677c28a9bda42a7107492279acca4f06a6122cb6e75b349529527121a6bb310b34bd19654c38235fcd6a47cb4aad14e849754a9abd8fceb0e1ef776b20c37bcbbcb7cfed2d16d5057768db2da8a8edfed0546f703)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2faf31ec45d18c3356106883046a345a1d43483bb386f30e8447440cc8d9c03d1e6f0c23fc18372c7fc07eb2a7841bfc10dac66299bee136c7dd52d65f4fc95dc6a11d082a313195677e3a004c75b7ed938154793f9e7028d3ed83161ea9ca26b43da6b86f0915fa49ed86d3d49fd06a85ebeef9b488d24b0043d13a5fb3baf9bbbbbf20719e12f326ee4754ae2c7614deef169e05b49ac299efd173ebe30ade28a4c44c9fa505938ade13c14597b634d25231a38481fedc6b0a40fe3c0cdf79f984841786f2255f5c else (if i < 13 then 0x2ffc0fcc5c53de8463cf6df015bea3948792131cb70fa42846484b97daad63cce3c7e28cd453b4cc91e263298f2d2467c2a554067e1e7c970c12c8d074400f5746fdb39a497e776b093ca479dd4ddd08cd46e1ca3a90af5914810ade513eb33acf68955c6674cc039117da26290a6425011547ac341a298a79f2ccda9123cbde5bc69839d997398b565556cfb5883eff92f66cbae5f3655988e3df2fdb76ddd786a7cddac372cd60775c86cd16ff9a651d18dc314eb4fd5e65ad0442470b5ac6265c32a72d9ad315aa else 0x2591a629bde80ca43742239af8cd73b13b8b64baf468ba55956a63b6d75887d4057651a6949cabee663e575b3770753c173377df16cce174eeab01622c5fc178f090917377ad05858eabba4d5cb22f0db629370569732b5b3f8668adc536d1823faf7738397e41962646efcafc4f577c9354c459ded850273d79ff4941393162c3ef46d76e05aaff1980febb8eea26cfd8b3c337bd146340df29df822706de8726a2fe534d56cae804d1d79f0cf0086b8da7ce706feef2b1caf10b66a52f4fd82d21c3a75abc354235)) else (if i < 15 then 0x357a9f92b2e3bf8c06e66d819b6f72465b286fdeba45543d24057895ec6131f1c1f676f522ecb8d982ec7e9fa04c12ab274310e0e05a6b5281b695824dc059452f72704c4f624746b59dee734a7827cf202af986aecd0c66574f5d842e374162b8be1216c563f1a24b9fa46d15d023c7d787ed4a2a323cb171a19a64d382f64d7ced47874f43071b7f732dff1cce185d01ba92def47ddc66e8ee1d8f637e240cab2f185ae33d8663e1b024266703d5cbe9b03dd53ec144e4c3c9c1c78e7b7b9fa6ee47e12a77c66a83 else (if i < 16 then 0x2770b9382c5fbcb487763e2387580a5b18140a0e9d26ee856eaa23f261f64eca0bd27a9b26932058d74910cd7d0e66f071adc3c9364e9c47b7a44c79394d61d4c195ecd86c8a60b13e73bacd33ab218fd18772d8727120c2237afc3fa932011ae783e6bbddc3033ebf821ed1d53985d5fa3ac5e72b2856feff914befbfe83893d0e538c4ece6b9ba0d8c4f4d843d636e24c78ca5de922a3684eea9c8b11dfb5096baa80a3642ec89607d8ff4a9619fa7f0c631333498a240387206a88079e560cee6ed762cb5e3e14f else 0x2d4f519494a7f88415adc703d7cb2b3de5f5bb9511c94768a6ba5a7c1ec89a83430b64c81d4436f19779bc9a6ecdb7f7c12ac91f978195211d8d30d879f923356ad42307672492db53db5ccff874fdc4922934994e70599139e2bb1beeaac45d402d7194c760f149783befb4f38de4ff551bdd0d099db5f3311aafe7cb94d3dfa0c1b997184cc093900cc215cc4594abe837038a61135f34e2d280c6262cde497335826ee2606af9e2edfc58e27a2163fae8bcbbc82cd45ad4827652b63936f99bd349b290c673a768))) else (if i < 20 then (if i < 18 then 0x3a20a48833d4d30ac5dbcd227a475228815e0ce35e78c8d46e2ca02e3f41b356da5e7951f0dc75fbe07b6b17c0be40ec95c0e3a70d18fcbba8b429b54d9552797dc35d8b0e47a6e49b5c834e4ac4fc9442a5633e821d8ffa93136c475964697eaec05c8c637c2c359878056e15def45b05f95bcfe03d0ded0fd2682c52c1ba759b4ec2acdc0f759040bfd5891a92f6f797e27e39ed9f24f58c22e279687f74a62ee5da407a24f90e0c82084e7322565c54cbe9ca9cc8765007adafd5cce6a656fa326e94d164a4dce4 else (if i < 19 then 0x33c9f8615786c8e66a1c823bad2077716ab25dd9f20363f1ccee2ad6e110c01f5b1991deb0bfc58d5d8d003e46faeaa6c9ac31bc23176c195635c98d723ba73c54ce5c9a11cf2ef6a2fcb1957e97ed5e502218c3d576abadd86dafe40bc5820bf3f5cc630f2798f4cf5bada95e9b98958b21851028975ef069c20ab437f528b8db9b93cc354dec0e7ea9259d947bee00ff84ebfebfef402f43972a7e3da2cc711ab7b735af4d893244988b70b2da1a84fe42a6e91ebced4d7efdc3a873fd5c24c067e362c335ada8c6 else 0x40d8fd8aba0915d27d7f00a87e53da9690bd2d6cd244f7329dc698960f466325cae9bb286519a5fb9774f7e763159b61bd344731be2c93ee863623cf6ca2ed9025a390a749be105038e9b9fb0d1b219a3b7271e1d78acca809e242e0c51c9e3ee71bfdc018b81b3a2b0f5f3a50258e46b4815111ea3ec48699e1f9bfcbb5be4b895133a1339e4cdb9b1e2043bc415969c11ead35778904774c31e8dc9c6547e5b3ff7c969f62e056f4f15a6c2d0f3e1b5dacb28571d7c13200f79fcdd8cdb1a8b134029b34f435b9c3)) else (if i < 21 then 0x3719257e1c43c422b0ded61c06bf2203c85db65296782f4a522c73cbd8d8fc04cad4cded1a6a63d8cbdda63cc258f749a353ba816ca2313becc1c55bfd04dc58e8e4b7ae7b6012bab4418ff36947bd070801a3b1de91120d06e382546c90e158f5d5849cbba9ea36cc6f5d8bf2b2a28e8bd1bab94fe8875133ed5d4a889570f4aef71f485390fe0fc1e1e79265114b49030c97cb75b2101c13f511ce0f2f0185a390e3322ccb67e2016e440d5f5c4e779e541dbbaebbd3306fcd7ebfea21ec5c21a193fa26ef28708c else (if i < 22 then 0x2c7b2adeb708698fa7c2424876f2c26b27ca738f822f91816b3b8226398f2179c2bd3e50b86a98bacde281909be0c25647ef523a3a744cad04952585ee111ff74574aabbf9f53e3177afe073e831e62f0c2acc848c0f82abd350ad1d186d169374be4590aa422612b5f0567f8da906685708d6515beb18e36679c7e5eab783601afe25c14a11a8e3023f25926d12be565772e7a3285560b3d13f8c6ed6f9205c2b7de2d6e25df7ed068c63973d63ad9beb97834f8de791d33219f04b207ebc4fbdd46dd0e8e7a5fc0a else 0x3a67fa483e5c4b1bee5db01e640927443461ec405db80f5dc4d678b349eaf691ac217451d63b236f13cc640b6a4b3506f7fa068bb0f8ecd51020b3cef17ff67075993b435b0ccb1904d8c50ce37af42be5867a6be40ff87dd4eeed879b2823ce0b87f42f5813089192ca48d35c26d9363e189bbaff32518d5262f143757ef1844b410174b0defed6765c264cf8632e00e44befc8d72e7d6f008e3516d0c0b7e8bb9d511f88de36d9710b372c169579e6b90b2da0c10e9b521556dec7926f65b0e69a55ba170b4fbe28)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok19 : tested cfg 23 offset 19 values r19 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r20 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x24fb757e2f39540d1d7bcc5acb6d72e85d70e258178001896df1941c37ff372768494f68e70a4a236aa854818343d55956331021ac279095eba7bdc8e4cf3fa9f0f97b5a45e5f47fa80881367c94c9c682aff173f501646b29e3073e34b465af8999b88de30548481897919c66b4e843a7c5965f8c0219c969fe3a9cbc9601e6c57ce664a038132b096e69ee00c339d51788039705e33fb881881ec21f1a5ccd27085a2b3c7516914f95c65974359044755adb31bb885286ec8fa6997ded1229d5eda82482b8af14e2 else 0x31224f5e9a0db3744a584f065c3f96bdd09f6c9bb30b9af2672b8b67bb0a80c231c63a959a2e89d51a9ca584c32b04dc8f9b2d2536a18d8468dca6854d63ab6debbc2166011331503721a45461e3f78b6a9f779841416a3e1d6403351c13c0ce697fd3b96370bc6a0a7019b887b22581c2672bd558b75a7c6fc2142168c2f0decc257543ca313b11dea111ff8d3e2efe29e7afdc58957ba9077e393a9e6e285ffbdc8886fadbfb81175f0c867691b323c4f145dba28dadbe8b0fa444dff78c47de49aae0fd6d517605) else (if i < 3 then 0x22c30747f163a2e3fa06a404d71a5ff90973cf6503181cf9caec6e9a00ba0e61084ef4dc7234927baed12440ddb59685a497fb29a2abeb4b4d5f8602be7e5a6753a0fde2ad4d55b639a1d6274d114fa952c404f525108fe2b656efd84b857e947992d4708a8ec4efbbc377e85bd2e5237a7efdb37b24566a30001393d3ab49be56f46df00ce5a8615640c73ba4247ecb5996b1a22e193ff4a2bd4d108bef70cf813b6851f1f5ee226cbc3acdf90f1ea690ddc5f2a624c8d8880b36808f9271f7ac18e190e1b4f9b667 else (if i < 4 then 0x35510e76cf29cd6f1a0d369d0f5e083053ae52c960793998af9c695da439c99d33c1f6907b65ded047007e1eacbf1de61076e1c0ae224af070c9e81aaef80bc15b4ce5696d829a40ab449bec5fc52ac3d8dabc4d0535d89718d9b3004fd242854c46ebe7f3c8ae8f664a707ca474c4a8b4ec44416647df63739fcc6d31585d2107386d6a315a7f7a1f041d97865ef7da433f27b7b0383255e29d328283d375bbdbc63035866ab3e205f34512c83ec12c62610a0c1a69fb408e5c915b620c121682bc1cdd00cbdd1cec else 0x217ad783f7c3bf0be41d587658038804ddf777b6610fa1db3549d8398dab4b0b5e6672ca756f1e580aa3bea244eeb5b9368c635e50903fa9ba00f6773a2c4fde98c0754d1d0261e881e32a7dbc6fd2da5398f4507970bec9b9589d3eb53e60fc66e169486905d8c490f81d8e32eef7a05e8a9ffdbc2ad67fe7574b9821b1a3e9cf77ab9264953607afbdaae853002d102db45ed4c79062f54a878500c3edf8c76a87122f6c4bead522f905417a7f3ed63a9d2810a126b5b6a4a9dc421603d5b21fcd950276761b102f))) else (if i < 8 then (if i < 6 then 0x39355ee282f2993b270b1fd4f3f0b910da8ad1a6d8bffd4b8cbcc8fb6dc7e035a9b0cabdb55bb57ede18daa6bc111d474602d5f9e99ac77628c4e12d9420e035ed41da45ad60b6e2b5a69b6a2e49db8ade9755550258f66127d9b5e7e2165316239097677160196f96adf3473bf52c7c42d4496c4c54a16f357c11418a62228cc7973ac3e05ab52c6c240b4e1d264ed7c97f2ecf42212e4c43f0ba2374bdfe00916d6e12c6b9d6364bb032ceb9aebfb2d1f56931a23f12994fb7f3b0227ee5c7071ecbff12c6eb2bf9 else (if i < 7 then 0x33356a6c0e16e0d4359cf8011af7b6e8c929c079b664a32aa74df610b6fc6fb889e730a8f6d2e8b650b6079e94605cac7b9f8d0a6eadb22f103a741db231599c0505f472ff3030540e14cab105bbc3262a91acae5ecb4ce2a8060c38c5a2571570b554b07d79ca85674fc43660fe11eb7a19567053ab895535cd6e8937b935897ebb4545f30773c824a67bbfd783d783ba2ff068e92335e491bdf8a0cf3e5f74f61dce371fe56b25bb57e3556cc82e897e94c7debd9c005be3a2dc32515fa875006df539e5f2064696 else 0x3ae9e5a92c60d4b8ed45ae5f1ce3405e4be062d1bada976acfefc459b32aff4da1d640a849fe06f67d0a4ea4948ee6c30bca1404a1acf55193f0c3aa351d04010278646c090006e7657dc0fac83d761ea82a71de8639563525ca65657a8adf9532dcbfa0214e30b6223f7eea1bd73aa972826f96fe25d5f94efd0c2ae0a8cd07edd9f98cbcefe8f2e465bffbc25ba69b425cff9b590c2e4ad276df82b1e34a1a02c3b8fdd542ee9bbc37816ed957af89280ed38e541cfb7cd4e24a3ac7dcff1c8f2c1955eefd3dc090)) else (if i < 9 then 0x3d6f63c22293403bfb6b231f71e80d25a9163fad5a7a5eddebd4d7e388e461b555fd34f7b78761872a415608b2485c1e54bf321a40ebd827bdd8c959131130127de03c82675868b7a535107faddddf76ab24432d9c1dc277f81c6ca7bc80eeefc660a8cb81dcd753ba8e5a6f930f9fdae05048bdf4dcc51bef12f413992d3ad512288f404f05d55f76f5eb66abc138b265b768d3461421224d0641689cbfb72c84e4375232a729d0c1f8e0a3d83958177644b31d5158968596c76d3b295fd234c73317b21f370daa7e else (if i < 10 then 0x41e7949d75285510ddf7745a8cbaf04e3486457d80a0b3eab3c8168602ca1c36a9dac5fd12484d3a8ceb1d4400e206e6821d067f0512aebfeb3bf7b2a742c4b0d0b508d5131258e3aa22f72337254e450e8ebd030420d6f70c2a08e69c0a70df594c249376e009e1678beb714a91d922fb79d2f43c9acd158e1b5afe26f18af97800e6fb9cd36883577fbee112f3aa3e213b25c7a3ff451122a93a6750cb58354a401b82be8b8e307e3bc2eff682d57f4a65883413f771b893b97193cd61865873215d37bc7f4b2d60 else 0x26fd1145ad6b7d7328e47f32f5784d2e341e6c0cd7122aa6d4538a82a75c294c1e9e2774090f9435b680708a2817d9416bdbd825e29222444acec69f79c7b7ad80cc4383f6975b3088181fcc3a7e2bca9fa1fbb898809a1a96f0b881f2d7b148b94ef02a63ad23b4f422f2cfc3056ac3894473cecc80cb76ce0c91dcfea7dcd037738131001f5f303e54f1472483e68ff5ce9a579e4ba7b78022c8c3a9f6b5e48ac06a3cada5f684fcc0f5e1021dd31b3aa3a9db08716e1d1cda3706aca0054f48083d5ad8516ed4b8)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2b6b8822d944e2360d62ab7cfc1f4f934cb1b3ba5f4fa3c40367a36ac60a5c223a7e088db0c084cf02d6eef9c72be387b426cad88b5ea65252866173b196ac67cc88814029f706df8fa4f9be16c623a547ea24528033d4d0612e2ecb7953af93d523ad7e24c8441f7b3e419dcc8e26ea8ef1563c8c6877356130b4a02523a9c47a7f3a31d7f72a719dc6178dd87f808a8c8ad31a2777128ecff5fb6efbf24ff9182ddd65a9f9ed3e635ecd3291033959d2ce9b3e70cf208ab62eedd1f667b263e1abd88b7783dd2b4c else (if i < 13 then 0x2ab9a5a26cfb31585be1940d6b010f0c3b45ac0cb5aefbbdd7c3d91eed1381989819b9c3fa0fe3835553eade5622ee0a3febc3c85a6bc10a32f582b91b56b081c6d443f4c167a2cadf06b3f0033f2286185e2ca948e03e85602dd78566428da9b67c6aa14fa0943125f4a5e6eaeb89b598c3ed3fdd6882625adaa38fc685760641b94f19570f2f3a073675a311e8695bdba6987758bc8c2932c52c1a6872183d0ba27bede4d9db787c2132f229394f9dd577f3e261d71148e7a485a3948fc06b6f93985c7717e2024e else 0x2ae4e6584617419c340f17ef8b41444f933c593c10efcb252002c70991d6c632738b1568fac4dbe5b94541f1cabbf24a77a4faff5b51506c069e1832375165eb379b0fadbba48a7c96d5ab639dde2c89d382b37f29eff7ce899ee9fd8e64d96fd216d5f5886a29464594059c672dfbd64485ec7d579f52b65c542d1d5dc23b188c559ed2f0ce594251f3ad04e238e1338018ba13597fc56913600413e41336bb777962884e0e75e24e1eaf2a29ff01e2d4c77b86e193fae7c6d0e17ceda347774740c64ebf0fceaa6d)) else (if i < 15 then 0x2ad127ad7e4e2aa3896fa732bd3924811ffc67ebb973973d31b6cb5f0f93323a48fa265b9df41efdb646e8124cc8d69ef8ef02c8f98ff3d7c7a047d4e293a488be39a87afee6437718457a40d89cea3ee5871e0383719c45563f46a48d736611b42d37cee54173fdf57cb3eb04ef660579e5b7fa7415444dc96a715c3c582484f994ccf76aecb61a0d5f37d23dddb600066f97e1ed776bba5ff1a2adf6373d30a9adfbf103fb2a64a109404852d47408e01c6c5d6eadbcd7d310b2370f2689611cc6b9a32f550d593a else (if i < 16 then 0x2c0a6f0bb86d1cfd66e30fd4afcf493728308b3ea3fe62026f3c003cafc101ca6c0416cdad26c08816109cdfb9c68c1133d6271473a4255c3cd1292dffb9a4e420fda7654d26fc0efd95f7cf27d12c5db5567f8a062598f1913f1c7ef3cf10c4ba02910948f92e91c31d3b5375822cc3f61aecba242bc54d60ff3df3effa87c7f7d82812a8a6d487ccc07bbd2fee10cdb616b07b8d21655650216030b83b79e155dd4be884a225ae58557ce892983fb1b779a093a0a94a5416f7484fb16518b551f275054d17630131 else 0x30a653427cd1ba0f9d00496c7248acc0593e4b743d2a4ce0927c2ab0a927f3ed4230887ee343427e562257bf9f31c30b68da1c21f3cb69d0c612b1ec42c1ecd761544e8e99e43e30689055ff70530efa286cfc56f6c48ee57307531bd899308cb277b92e6a47965bf3245a562a92d271ab76a40cb506498f842551be1a018691cc6e9895c03cb88a11fa1febce1c6bda4f123be6e61d5caeb79f45b6fd8f8cb4d83fcee9d6c834adb8a49d42c08931abb2d53ef8df4ee169ea68fdf88a7271882a46dd1fce884f12ec))) else (if i < 20 then (if i < 18 then 0x41fcf153845dcab36f18ff70906f3c144577125530b127da3b3ab936791ab35781392cb239cc82f2f0d854fe32622cbc60fa86e54840d2edb43a30a775949667f90a6fc7c0cb699941e86c9d06ee19944c6c5c1786caf2f9adc22e5ccbc7f0c897368b057f81d37c8edeeee6dd697bd6eb876a2a6182c448ade91d7735c25021dfbbf3396641ae6cc6f6790990f66e0c13294a9657d8d9ce785f867f652ee0003e50adaf204b9c9fc01508f56cdf791444d9277fd678b0d9738d76dd74c1af9eb85cec9ce1d1865eb5 else (if i < 19 then 0x2f37003117ebd231a69034919dfbefd574b945c24cd1c5de8ada73ac644546766604b86a772553f06bbdb7f626ecde5109a3f79c3e8f8d25748fe0a009066a5c2d2935b77281ebefad1bd8b677d005f434dcac616ed711fe42a9a0345d16f0796694c3ae482e6c79e44aaf1b919040f944154b037da649b13883bbf5386df191b06118444b87f42bc90507baa082824221c6ff42be0c601e5126d07da377f405cef3c747e98bd144a7ce087b5ed26024f5bd8f91abb7a4d681f0dcd9b14160a56de5a625a52c80a3b9 else 0x48c2d6c2ab77a5fc2ac359ec140d980e688f5ad90a98f46b538fe8538a2f6f950b0fabc84bd84fe48066b0dc89cc0eca5a3d249465693505f9c651c19418a77e3fc1f7622dbf053c08f4b62ae5a85391a1098791009d13ac4be49be1f32d690355e3c683e803958215f861abb0ac5bbfa4845b69c98e72a9293fb2b4a036c2c67dca9697b389aacdf7d432ea19cd0012ad688fb3974e85f797045e8e08a55a71d7428931c140d856488e7be2e0d34f0e568b75490085b44e2b4880391fdcb0fd3ec35a0cee81d189c9)) else (if i < 21 then 0x251b1982a64dd46e53c29c2a3efa4926ddd78eea826eeb01f516e964876b552c370fbe0e85bc32e51d850621c76baf6a08f79753068db64727d67283361fdc4541a5f26860dc2ef212b6f2b16113ee9618690f06baf9cb02350bf71cbcf5a0be2e940b11f7be257d3f0f0bb709c3d62270f44210bfe38113263640556dff4f249c878cd06b158e20655017e6e7d61c7a560abe8fbe6d4ed1cc88f1483c623ef202089651d8561555d48f3c225e93cc9a00a9a33b5c33c763ab72fdd5e862ebd0cda65cc5ef6284f9b1 else (if i < 22 then 0x2446794f5623f22e8c311f832f9401de872dc5f6cca9aa2977deb8e9bfe05cf2881b43c6a421fab68d26b77c527250fd88c61c32b44a75273fbcd1764dcf290b9dbca94773111145c2f5f6352036f54e3339a73fbac0475737763a5c3f69c04b32ec6717033bc811d64cf0db6b3a10cf3a45ff01b18643f7eefc2c304db33d076b550e2a66e2abb01552ba5cece7ccade21f52ace16767753158f5838e13754c17e5c096057dd33e82320174fddea05c3e60c8727319f3366cfa0f7abab8475bb7315c51c873ec1f36 else 0x391ff6b0b195b2966da66ead01ca49615399b2ae3af56e140e161f42354bab5c98e2fc0891ab9aaa824f3151b5681f00cadc1dad9c5f15ca2c3a594362bfd5592db412cbe309c6fec41bcb33300ee6afc282a8a61491d25ab9111549a390cb9218045a6816736bdd3d867b279adc988f628924d44aaf8353e844c516233e15cc58212ae3b1b4b4ce7fa41e38b059b6769ad1fb502e6e067f5f26cb0adfd6b354a63539326064026c9d6ffcd879838938df2b410810417d7d8d68fb9bbf923d47fc039698c79f46a8c6)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok20 : tested cfg 23 offset 20 values r20 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r21 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x33f3c61e21dde523858aee1a82873ba6b0a7f4b65e6b9e7c06bff16ca8d87459220459d8e88a80c5736db8f409f13552315fbee4604be298ea826c91f241d07d677055242b54e71459de05983ba1afa101c68525bf5f87f4dd3889677cae39390f5469968aec35d5493a6c5da21d93ea9a76502e50d8912e91e549a6466e538339da62b96cf67a4cd3a94aee90cad5b02c81e52d7faf7b292186d86f91bd731ffe0b6ba1a61c8282286d9244d166d02f3ffd2d5fca6a3fe840c27bae745c9b4117f8287268f62f11cd else 0x2e10a3fbb1a52bcc72c4ecdda86c84a44076aaf922a128921b246fbcd0dddb7f1975cca66d78b598e16b4f5e266df1fd639405ce9dfa4048f81a876b1dbf6a530dc71ac69556043616c4eeca47f4968f047f6e0089b3d745125efdc11f05fe7f6b3bbbc1466a40f1256903ed82f5e7a79e75414e9cb8b625ed885049af6331d1c4a5f077ec30226c7e70258b760ec8816089e35eddd97b66298e32100200440a1c6708f71544ce49923bdcac8c61224891b3d6d6251992db95ea63a43d84870d565bc84de3b1e14cdf) else (if i < 3 then 0x329bc6e99959b01697aa4e7f8bf308ccb6962c1f58b9c319ac151aaf717944371cc66af0395eb3f55c645dc12be58ea37d95636cf7d9a97e5b54be6a4d88f56d72ed323029dfd6ea6feec5d300f60b730d376a0cc75b54737298001718279200a8b069d6171e2e77b6b22366893bbe1fe3cb7b46d287e94084252ef2a454181857287cfd568d625f32a718d52985279b38399103041689ea53b4fb56a96602f6907efd0f0d2d053a7f7cca192ca0b4e639a4fe7f8b975a2d451a3c08237a82ce599c0703033423e87a else (if i < 4 then 0x2445005d372684bd9d10d9497c6385c1da2abab24acb5864530a9000a20255b888a72a22b41a37dc1a2b6fd3d062363e6a15bfa58d946b776b78c7d39eb362b5c4684e4aa8c90af337d07a05edce9b9859278585cf0eeb16c78324b1df6f9ba8e372ebb0bb0bbd39bb37fd9d6c2016d2f630be8a052a691c7381851111d899e6114ceb2d5b3bb632ad05d60e1e686158c18f8a18ae1a37883d872f9ce83ba6f7223cd7cadc537ef41311049cbf8091e3eb7d42327a1b02103940df2916f7d964861bc5260621977b89 else 0x2b0d5239a15deaa767048683d800417ae62ba6021d87d478feeb5e2bd561394ce7277370c593ff12869f3e8fe160c1895125d7c1b188460422b52cbd3fe6b8868e4d1c07503fdc2c5d05562b8387147895d68684205bebb405fd047e8f5e164c63d490b5caf674a3e26d21dc527eb1536dff57b1d28c43b9a0c7b883e721862dbb2f348967daf3a38c9017b8cc50bf5c46ebf2a53834366fcb405fccc6caf1910342c6498de2a2edd2c13d40e434f21068233e37f3c21669d5375128657aa1034dd4856cc44e3f65f7))) else (if i < 8 then (if i < 6 then 0x2d507292048bb1d77311f45ddec6e114aeb0242c97ef9bb0809de1063461f12439d31973771ca39afa4c4f4b5449f706052960398028c5c468de3462cbf9974bc221fa67b683a6df9970d324168d9036a724c9042d13060061bda40a8bd6f665aecddd53e8f6733ccff3000da7bc898bdb99173a5ea87bc165631279c54436d886b694c9862baee80fd777f4c4574c3c6a37dfc0774dd25ce7cd1bdfb3f7763fa24948df1aacb77647911a18a04adb2eced5e12d764cbf61b80833c1c840e483a1a64fdad30391c4e2 else (if i < 7 then 0x37172ff96923fffda5386f70f9c8d1415858fd20eb25ebdb47594b23ff9f6df3e4bbf5b75565af00673507450557416240d07a193d8a3fcd62d691c55da67ac81741f82017365749de8be45f0d885a44461e467a766163435245bbe106aed665e36fe12f9dd65abb620fa1a27cb03715a2aa4522e0f2fad9f7930126a2124ef92b681f16ffce7722c7d612f16a61cac51fdb11e3d103f53374014f97a688875793a458821f905348beb49b2c3b6b9c447271c48e2c4c989a89793c72d779cfd2e11d16e11b9957e7c2 else 0x2efaa22033c3e13dbd51d5159f6557af99016cd6e97a33d50eaa655a01b0823017330a246e6298e35c93bb68900d88dbd65a0549bb15056fb7296b3e7c8c189c4326e25c03fef247e9573ec1abba88d048cb5459c73fd62296e18f27f43b7b9349f1aa676df609d3f6908cc023c245ed369a3c46004578c17d112c313d1b33f0cde83bb997b214a20346537ff7e6238153df0fe9f9e8615427e38eda2b3b47201a43b9fb9035ec9b6a3c0a2ebc55965b71de7e8839e5d2298f3f3948f93f5aa779438c94f7b1611e3a)) else (if i < 9 then 0x2cde02df91d038eb8fe680e15a6ff006005816410ebef8258dcdc7068af7184e3ecf3c499d839fe860a4934980fd3bcc93234af46784ac6a8d339250666947ed3bc2b7881c22157a6df5c079d495d57d71b7b677541e4398f2dd70b6c59f392e1dd11b4b84e28d5197781e17816b2c4cfde331d06963dc054bc87df116d328e4ef79a7838a27b657061c382af9bffc7bbd617411b66dafa8454d4ff7c89fa1fd5cf9de9fdf2997e324b8ece9ef6ba072e5102d0e4e7b5451d141fc3262baaeee99c7a6557b3ec15161 else (if i < 10 then 0x36f1c77316685cf285c46550303adbd407c999ca0b1767f52030a1278138812aec58c43a45e77f6a70ea8da49f04f97712c394ee1f780563d994dad4326b227f7fc6f335de4e35e1ecf02884d7350088316a213a8666364896721b60aff02ba94800445d6bc05344cd69e9002096e6a92cfe900e6ede742ff896ff8d20efea0e5c9d51ea0ca1a83f0a8bcfda850fb27ad6f03005749f5f0aea3be28c9de98465cb618f9323f54069c4db9e0ae58b76782a3a8313c4b00cb53cfe34e04a60ad0036a822290e3db29a16 else 0x39ec22b87c6bb7085ef397dfcc9342d627cb2c35c5b6c0ee4ac9976fec9737480bfaee031d7fc2015e6a5ef38c3057a2006adad68e2df5d06564098e61517af4080de9b87a307ff63fed80005b654290d3c1fc556c4c67810b3be043d8080f66bef9b4ffc4af413b0b15922f138b10c68d4024cf933df6ddda8dfed1996384e24a422d71677ee5dcef809cb321a9b8c576bb498003cf85340ec31334a5a039f4f0deba65fa76f5eb0e65aa99c8a60d8df93bcf8e771678cfd157a40d271482bafde2b999c62210d6e5)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x2e2ab286aa33c74e56eba993be2916e61c2e758477fb1f2ee1e7ab079aa292adbf3ff224c237384a902c2030a1074e2ca88134145fb927e5b858e03751687746e23363321a5e2848d2e6c39d5e9ec493bc1dafb3c7f14cd57af1155b1e703543b670dccc52256fdcbf26672744c93df80e6c8664d282a4443c91b80061d5e05b490771ab2bf3af49ce523197147312ebca79e975e8203dfa8950b112b5988a6b320e1978ee7fe7a0ddc82c452d1f0d8ea71679ec78f97c5fbd44d4666e146db5591d4b49387803c020 else (if i < 13 then 0x3bd2e55d5e5b4df5925b1c4f6517909dee479cb66fe62e9cbc581609bff8585efcec4b3afa886e63fbde4c44f6e15511d510fe9aea7d0fffb63874fdde846a3b71ab578a45a4d598bd190aca40381dda8d7c883936ebfd9708a40194017eec673b520ca1e92b04212efef1895df64b834c113941864553f70395464f4f7fc59f5e0443b942f39be646735ddef1969843ec799cf518f9001a7c6c32da279881bd96ff902722c55f831453095fe8291bdb99f29d882c1f193507c3b61088469e0131ad443f1ef00bc2e4 else 0x34639672d7f21725b7f009ea4fad318b21bd87eb02f806370b34aa8c2a4a411ca1cb2a60250d9f0aa02d45ac692ff12b438e6687ce60cacf0ad11ab21b9e8c3fb0c75f1a99faccb6a56a51bb3aa1b2172e58bcb69c0a89eeddc006b99de3ec2b67c0cce94a9f1a719f63af10f9582cc549388aa7916f63fc25fa5bbe47fa2b4c1a728a7838a983c7523945e6462bde5bbd9af37917ba5b6161e9b79a9197994057eb7a46d31c3acea67707a8ccf75f3f72021fe67b5b2519763bc382e29e24f71f436fd1e9eaec49bf)) else (if i < 15 then 0x2f9a3508d939a84ff58f0d0f1c50d5468db32d54819e728ac1b223ddb0c33c07bdb98747bc125e8b0edfe31237874d17edc9ff2bb4baf7de1aace97d451c3c931b49b0caab6de3215cff3b664cf9d55193e79440b65575c3a5d47a5ba907f59651d4d8f9940fcd507e1ccae9be98b784600ec839c597f1bb10d34e08c17704d551542a5f51201c242b4babc2d4d374ff42b5eeeebb32ca7ec58d4af91852020a4a61aa5f43cafb67211375a585d9729784535ef901ae49adca5e557e1cbf4970cc292904ad11d855c2 else (if i < 16 then 0x25d30bd1094175ce94430d1b4bdee475291455a264e1f5c14738c0c1f7cbff8950a7382bcc7797a86e977979b7481cdee75b7ac4ee29459b505a57a6a4c634f7de7654f8d473adebaf34b5f9ad60cd34f27e7e23e0442bb2ffd1d6b800e1f69085171d53c4a453090d93b1831e71a9b7500d724c2ac3d25e6101fe2f41182abdcdf5f3be56f8d3bc2eb13c80364a96f67e8bd439552a2828ae2514ba8be9897a220a0d7eb383b14a942616d6c9ee8a2f132520c5438a0efb94a8f880b0c87c3b36630e6dcf75684c7c else 0x36003b3f5e405c041fef6f3edb40bbef940dd6da6fbb1d3e2cb5bed59af99f5e3dae91b8411f100de723d9682a8f72cc8b6c35e086d7097fcdc8287ac5b700aa72ebb65ff0d6a43ebe2d55688c0f12ec6b4fff88e24dfc75d023d27972436b13c87785a478c1af9f0c3682241676a14812237e027ae214d81ac0ee6720b8870b22251fb67c4624b9804c82897d15e560356b743312ede9db37c9e51f7f1f21de81ddf9abfd487bb9093426b0010970075ee9c7aa16239dd76f667abccba26d0c58b63445f7a0b3b485))) else (if i < 20 then (if i < 18 then 0x3014f0083355869facafc1ba75ba1afc91d307276330c103ad75e9df2ecd52744ebb2d50aab1bc6397d9a675875232ccf88363a5209021c370ab64f88b67eee01b0e4ebded4980e27a49c9e0bce9a007889a7ddc7d46c020ea2cd67ac55cb163a8fcc8c598772777406f291da2e6e3907f544571415544c6293a0b4f078dcdc616b6936b737c2e129db83d652203c99a93cb6fbcd2297be8d8d5cd4e4ce7ae46ab0eb3a05d7a4a1244cf5d01718a683b9f3e876f72148cc68ea84613521d0da49dc0999471fcc69c5c else (if i < 19 then 0x31924240e6c8d60b8d23d61158414f2f3d8b4c96bcb6500c21e08900f328c38d1e9cc7ee6b06e79b720f993e87bcd2e0aa714db66e0158296a82d65cdcf3c75428df1f692b81a4e7c298a62dd8fe0e29596e29e1f3f7a8b26de306d14f9d51a2c1a150685c7ae1cf11bbc360c88d177ea6b9f0cbd57c9358bcbdf2a59b99aa6e45bc4c7114f6a26026739a1ad5ae5379d4cb63e973d4a2a01b80ecd26e4050cd9679d6fd2d0f879e1d8e3ca1f9518dff4061bb8e218fc3b34b082c35792e15edceb93d940e41fdd54c else 0x279048acc3b6e20c54b90c266971867349fe05ce1691f7eebaf41473d947a793cfbb9952edb49329a6d97ff61e36c6ccca153bf33441d4e221e29947b51b5352446bd2659c4cca72272296b3bb11f333db392458d8d7dec0e72340cc5181bebe3b7c49dbe69207777c7f662bc7e7438f3e0c3c33a73a6524948c6da597d69033f3a807985e9722a9e26ed3bdd280d435c0e4547c29f98fbdda3891eef02f9ea98107d8cba471ca7eee8956108a11331534f8f49668cf1f1b2ed97d137db797d5833a293d6d4616be21)) else (if i < 21 then 0x3434671aa680f758c7bf57c539b92225b19729ed2bdd95e793f8afedf3c76bebda7ba24884e07b57505ceb8d72e7f1580417af8d557196b72adceb7ff796cc13e2b27a6ead20f400e559eb0c0a6389a893ab92971b97762f931e4052ce38a9092ef1307f41a13c7ce6a2adfadcd08947616a7507deaf11a0cf045ead796782b2192ee3f292adfd88f0aa04c32e9788691e003a16be38c9ec5361595861bf3a2ddb08e81bca2e145d5704c8150e416a554afa4ada54abf3b390a30c39fe8b2f2cdc68a1d5459ca60fb8 else (if i < 22 then 0x2b59d27337db1dd5838b9e7b12f630795c99c204a8958402bee32e97b0f1c776536fd3da9fd013e7edabe763a4235671b6dd5fdb521514cbd921b41ed6c83c91d640de30e7cd7d3078b5d358614f09bd9c4de9a1953cce0ec43d3275ff4d989db7d0edfebc15aa0257e0e5169c005b26742c4a42ab49cd64e77f5119e930670ce46aec4c696cfd5b247f98ec28dc3eecb75b9860ea1facafd2ecf5deb805b6b28e761ecc2890e4dbbef5ae645cd5816e62f129fe57c694af7e5400f168a1a0fc9311af8823696c62fb else 0x268272ccb4c9fc0bce64dcd92f0c20121eb50e53c70061d1d9b12daf8dc3bc9482dd46370cd47e0bbc91bd777a16998e394cfd822aac54e78f3172722817942f8f56e144dda62dda9d6f65123bdf3a2f070100138d63f0af3d0960bf4eb1e7c677cbd361aa5af0fe1306ff1869a78caf9e1c3b70f4673bbd608318ac5335057eea0f67bf8e7b9c4fd266799f1756bf551a11c154e2516d550a0fbfdf463a81e7ec4552039422fa391db75cf4f24f279d9708011312207576acf020d671d08c032591f25874b7477755)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok21 : tested cfg 23 offset 21 values r21 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r22 (i : ℕ) : ℕ :=
  (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x2c31a6da6071260cd1bf46d74c20511b98601865a82cb4190735478bfcdc06267b0475825f2f2743093e31b0885ee8f9866eedd9a874ba1ea32d34bbbbb302c9d96d3108ec3b645d9727d626ade21dabdcf76deec94b8708cd64004ab3a7153b31a7b2c37c17db1c97ede48c803fc9e9bd1a59e5521f72b214c0bcb571568330357c058af865707a63c01ea0bec67acccaa44990c86c11cb14c665642bfd115a2b8431175ceb1341bde3833bb15e4d66888346cec4b0609ab23546d08c9ea23e3fee797dcc36dbd445 else 0x2ea576bb8a906a48d63efc7fff72c38504d739639cad43fda6d8cccf88b96b760a64eda901a041fea8e740b3dac6111b778da31fdfd887d43b5fad0960579e48c30b921dc8d79e9b38efdc3d0cd09eb537e8488a01207b710ff2856fa2be66a1ceb4b4d642418dc90ebbecd45f7063e6c0f215c19eae1bbfd000b211937ca8c986519edf3121a56b43b64ecd6db28ca2fc634b0dee3a20454cf9ab31933c3f7b9ad6e910bc56db7a1688bb65fcad5d405cf25d0864dce581cefbeb1f3db5c6a233d56c4494274a26ae) else (if i < 3 then 0x3276556fdb0bdcead011619c0db3ee83a88792179bc681abc76431cc7320ccbabcecc59ee4e867a7e47645e43d55b695047b78374dbb54875830e1410fa06386fe87fda9a8ffbd7484246894310520cd51e416c5d831baf0f071bb3c14d89f92cd0323f856ead8168c0113a6a882955ef0edeb38968dfff98ffb30828e1f35994f7cf3bd4c812518862308d62f08f7a5442463608c60c1fe084fe454fb743b190d5695a063cfa785b9290c8fb1527da8f61c5989f547cc98d78f62d7723f43535dbbe6bdc3c2f6b085 else (if i < 4 then 0x29e276034ace30f889b97bff7ae90fc9b35dcc13e4b1816430447e5974c46a4504d692231f334442cc3a796493b71a4434fda213510e900ce10547c629bfc2c4d1eaab876afa7afbcc3a938cee21d0311dc45bdb0262d237b3b874df087144c8350a6d96ee6f3c3acf51d66f6397b99172a9ce971865e471617aae9aa9629fe78c340ca17257bc41357c321cdb8c761ce7445968a78d09cc0764cdda0d8c9027b7708373135e67e011be5d36c9220b0756a44ff6810037fd36fda2f4063abd092170c719332542a1f6 else 0x348340167009b1f3198c09ce13d860a413893bae1ad4ffa21a0e978dc3e55d58c4e60a4406de4c45490fd7292c9a7688eb6b2bd77f31d04e32038d7a4a92a1d922bcca4c53bd0b850be11fd40ff98ed15324cf31b4ec35ef6976e2115b5cf2f53dfc0347279d2ae1c9e6cd5efacad825f5c6f0500643af59dd8e7d9e258116f2e4ddee94ab4ce75e76413a09c82ec2b572ac1bc04b6218fbcf71ab1e238ee404c548501eec8e59fe6e8dc0340bac7ff3c82784f8392e128e049812c536da62d60c6ed416bcbaa784fb))) else (if i < 8 then (if i < 6 then 0x2f2b15d1d0440763727fc13a9f3d85eb8b577c3845b945bc783870124109967905805bda661c93f586f7ffa12956066dad653e905d69d1f8bae177a16c37ca646a88e9986b06744f376f43e214f19a7b04db1185030e395a4150921c3f8aea5e0b2c882f49ef437d1558dc1cc4ae8ea291ffb291319d1f67098baf21ab10177b17b9ee3977742e58bcd732e9171a0551d211f9ab8ecfee2fa1f1be5001a4965eb7648af01b01a3b9564ae3a9d53cc493ab10e252ea6f99753a2125063d82f46790e23874e2224178c4 else (if i < 7 then 0x342a09c6745b58aaa097fe00fa411a38c0e0cef88fc656b124de54e5f39ee190c5941bd93dd333fcc5c6a1e05a270af2a8419db9fb0199e8360b20cc3dea72bc76d246792f66b26eba66115cb789612855073c1ac245eda2c32f46fa33abea53def0ac1b2ea08cd0e82bfd0c02a2171a1ef3553188db0006069608bea5348e874f5a1693d6cd9c3ef5f9488bf1068f8739898c55982d557297258c95da8c9d60a4f1a2d4fe3bf916f2758e3d747c4dc7743656ae47d253f4b5110b58486b178c0c4359ab338d2f9c98 else 0x2921914d8963a4400dc5d36aab3f706f7a34bd8e6d6ff7d81a7472a1112399890068c98933a5863286435c8ad6261b0da0b5cad02a075060bb6322d0f6a5633d16f35861381ed31e4154f723ec9d9f4e7c815348aa2f8c6892f6d663bce9f2e57ca2b1e7b36bd02e65bf141876cf81692b0b72cd6262a903773cbe1574911c7efcd9e965650a19c6f599464f12af43c8e8f875098a07ae22c1bd9186b2f509e74162b59307833b2e9aca4050f69b3180169addb0bfa98ab5d2bea137bb60742b51423a80be4c69e0b6)) else (if i < 9 then 0x38452bb53e5ad9be30e02c470c7ce97de297be8434b1ead3b1a1a48741faaea64b07931fb7c8582c85309cb2258ba153c5931543b5642232229fb7fee46eaa7ded6f8414bea91b6d0dec5456c97b01a14c49a0e99fb28cfcc8657efd665476b13191aa95f6e5fe916b7d9eba83e0af67ab6cfd5a01155600e3a542415ec42af5e092a9f91bee75f1531d3c166b23dd60fd97fbe993d769a3ad8538f4bd0f8c19b8b5070fcff5765cfd589112d83f9e8a68d472c8f5c0282019f41701cccafd3ab9c7f5dcfa59dbc0e9 else (if i < 10 then 0x301c44cd3b5896a17c2bea91f6d532f9a6318ca2a51c2ecf04c6aa3de0938da6a644c01bbbecc6d6b65fd884348ddbdf453fff6d215501838c8ad8988274b02eb08e970ca421cf8031351c38de5b8830660a9cfb63b00c105662354797fefae3779605ecdc5007116b6d13497fb05938e0db55cd8bb1e554fd9a3b1479c8cea76b29fa737fb09670fcde5b5298422d0157a7ccdeef71287cc4e9a0328b2d919ef8aa5c021c5e13c8b31a47443da1f4652e3b2902df006a3d029213a7143e6df2a6b5b0b71d2ea39749 else 0x2fe26793c46bb06e932798f4dc9ba884b9f9bc4da65eff499b124eb40560e2a9efbd8942798ac024c371e389d1dcdf771623336fd70d55656f8a567dedfdff172f839a5077dd028e355c8e5f4e7c7afd9fc183bcad4dc4ca1d3810ca99db3a0a57af0949200c1a2c157cfed86df05e0f6a3c25ae27be789f801e468b9830343e6fb49fd3f42ec6ab4b9adcd84a89b69a66dd3bb128c6ffd58e107a559ee28f03dd166c90580f3eb2ac95ad22cd5026b375859bf23fea2d6c51f65cea25046ea3538506fb747aad30ff)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0x29368577ad86085c35dfef8e9ee14e1cf5ad0571e755ab7b6f07c248d8f66ce6074d483e18902ab4352392a33c1d9f72b227dcd0080099bef159a80a8a94a9f1cd4156c539f4f17d5644260d0bed6eaa53143938c5e53975262390426e83b460c52f38e27d045762cfcb76db02c37db7631be13496fa539f8561403629082861c2c8c68785a96d6eb7593d0315f4b413b5ba003651d68e235a43f5fc18d8f5506140166d798532627f62a1a2efada80f2fffb26fb471739ecae07bd041c0c91993b05f000039455365 else (if i < 13 then 0x2ba2e24fe5e2da20dccb7f494df80eace40baa3a2690e7bd00c9c1d77fc610162f377e3e82c2d4c03ba0a55055b5a8b77baaaf89b303e6b44e9606b3a68cf134b7a7a722a2e252fc5b858d0d339d0a1a0456e0c083921c1b8783016414d206b083284d8885b953c988779e1327623b2204ce64a61ff3e5ab9e163164586425eed5c6834d7b5bf9823d749f7cdbb514956fea307a474335f3311adaab6ff8e9642f7d0df45b1d23bef5e24d45e900b7d9c708ad7d5ca15f91aba2759be7af86cc8d676e2849807f55d7 else 0x330f0baa808ef60427503ec9c52010d2db9968c7a7f7e421a0b310ac409e0b881e93799065721a3b057d81cac6779bd4740194a76ced0e1ebabd14913763ed1d51cb30bb077fed677af8dba148dfe96e3e008eac5a3e5bd25b34a449512d1678e04da9afe3d5fde00989c95a4264ee36845642ba3aabf0ef836d77b106e92835865d999c46d1375d6e59895b86d1ba2fd449e2250625b15b8502dfda7ef92dccbc4d4daaf5bb3371fba800a00d4b069dcfd3e3751b636ff885344a1f5987bda09517f05f423ceb0d97)) else (if i < 15 then 0x3817cb9a8d1940c45877d767ae88c927a93b0279d9b0da8b2a15f289a5f3e55c5986e9e7eceaf0ec7a2087f30ed62b4109647905e9b5ac056b2c0b6c52382ccebff2cbe5823670028bbdc6aded833eb2986068ea41a4374e78160c5a9d5500d4ab377b6aa20168b910d77d4795db9208d1534391d7bba3993b21fde2283237bcd9ff5216399586eef8b371c178c78fa92ff6c7e107477c3f0287db062a10903cd8cb01be4ee04dba6f6276b151566fa85bcc16b689659048ba36cffaa344119aa26e308118047596b2 else (if i < 16 then 0x2ae8a071515ce9696e3001b6e4e317c69cad7f34596400eed9aeeebf03cd3259492dcc512d7c163eacd3b71b51d26e9ce51486170ee184123305e1ddf93cdc421adf1036f32318ab0c0f8e8b056add131999c7662afa07407dae8167c3eee5db7aaf28a5c5d435f3980f98795cd313b044fd9da0aa3317d14f9e10d724cb5de4b463937f00c408623fc8c9b163880211496dc188c5a5db74649110e8eac2009310f7ee2d5007d752a8a9dcb763722b62f5d8ee2db87e056be991e0d76bc1cf438263ef4cda5d6e17af else 0x3db6abec3dbcfd8bb2c25da7c0b4233185be8992d22b5b07d226336e106c4c2442f99cb6b83e0fb601c12c4ac46add876c30f380a32a18c5757189cad20ea75f598263ba9eb444937f5dc2d5d7bd0c23cb2ced479d5f8786e97a6aea07ea296ce91cbb43144328ec11b40cfd240a4ab3d1a9093eb5526214fc4ab83b91570c910a39c48038c8618b12afe44c5a804fd79463d73352f875ccd940c9d34084dd9f125b3ecbfdffba683d4fe9f0dc32f6fb95031c6a83724abb146dfc98a58abd037af7eb325ccd83f228))) else (if i < 20 then (if i < 18 then 0x3e71422389e805ea390f2d7100e3efa00080e0ca49c92379e3f5dc1fab6f48ced5f4a02d35a5c6f065f4ab299c5eca799440d8ab06153caae0e70fdc2c6183e5a988650ac02592d058e4a5ed044dafd6906de84273aadef64ba76aa82c42d062a375acb9f185c27b122b6dc40f3373cee3f50faeae0437d5848a5f2259bd5b72e50f75e7d293849a68c967ef52e229708c4346f2350478f214ffc748a1008abbeed539123ee97bc61a668f346dffd5b0a95213a2c6b784eb0d55453eb937137f7f60e578a13aba330c else (if i < 19 then 0x25476f211e123880bc9e1046df98e300aac0a739fec61481fbbfbf3d76823559c54f49d03a0286585af16deedf97b40836d4a8708708f78855443380cf46819944988ce29c86d789afb5ee67033a1da70ae17619a3981527fd1fb05b5f1baa56a34df7f19c09ef7f9ea61207446afee5866883b2ac431fcb72f331d0679e2c64e42971a6d27e7247d7462c09ca885dfcb1aa6b47df3809cc1f71be55d071dd3e25c56643c7bbefc3357d73a5db9c55be105bd74bdc4f28bfb7eb544d1a636be0c77c01f867055faeea else 0x2ccacf01d0a4c914b97f437c8135a61a5b2369c1bd3b3d186bae008bcba577733b85e95ec9d1c94119517a9148e77c840e7e45345b89b292ca4f49fd8da13a6f9587770831b955a8d68fc551950698fbd03e9421fe471b6ad7863022899367b6fb3508b8c7120afc6680be338583368b693230b81f51c864ce6baa39d8b051ea1474d5e098dda3bbd2599ee9d24a53585edc96fb117d3683b19aa2a6e07187815ae825808088c9a127ee87ac8b88b75370db98325c8b204af861138be599403f43de0c6615687c0b28)) else (if i < 21 then 0x2d5cd1fdafe54fb3160c193123a57236ac83d074008a8c34151ea974bbc1f7914fca04c40b8adf9d5ff105c55f2e22c3ef8df202d0f5761a6613addb03793089a96292367acec489dbfb1efa03fa215e7ef2846637175f13fc4c5d004b778e2986a9d96d8f06d36276de41840649b0e744542bc5990c4b5c1a8a55ab99fa23af8237898f4caf4c0f94eeb3fb9df1c50657cc5625169d376f59eb0e6bd7a928c8737db06ef1feb006853711e957c98d1cab18b487ee744a41bd034bf33f80da137197d94d4a8d228b7d else (if i < 22 then 0x2e89ad1014d75d9ad27fcfd0806902d75513be4a2947afe5b97f3899f6b20ed9cfa2a36f14f43768550ecf1143227cd29a317423bf8f58ac5b6cbd99899a0d9d232bfaa8d5b075d4f982d99296b47a994295094c732d1108725040d317ec1638dc25cdc5f6c1d898338aca3d27cc9e954b4fec50800c9c98f7eb88ffa9ba79fd0e9323567d8ee25a1ea9e2af3c816922f90b450c6f2c8e8454b70b4c5aa28bc1fa312307a99006307a5475d74950ada104f0d52fdfccd7c684152eb613a673ee43c969b23c67a359d0 else 0x3859de7869baf0f4a17d6915f113b1ca38af9547334ca68ee37f7f8a4ccdd412d6778a871ce0aaa49f2318954c42f4f71d58ae2e7ff63820c973cc968fd5e903fc5e62802b3b2423ad0b4663cd1f7980b5e2321ca51f3bbcd1d6bcb676528b6e12cd27a93030b780e100214e7043f9adf222044634c5509b0bf649474ffb7da811503958301fb75c63ee5d36a7d62601bbeea795c3b85040731fb8c5192f2f15c10878e36803baeb5a1ab8bd001ab04b657a47aa2358d9ff65b851e91beebdc726a4dcc3c631be1067)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok22 : tested cfg 23 offset 22 values r22 := by
  unfold tested
  constructor <;> decide +kernel


open Sun303516.RowTest

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem listed : Listed primeAt 23 96 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem volume : Nat.factorial 23 * (2^1365 * offset^(23-1)) < 2^36864 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem separation : Separated 96 36864 1365 := by
  apply enforce (t:=37594) (b:=36864) (K:=offset) (E:=1365) listed (Nat.dvd_mul_right 3 _ : 3 ∣ offset) (by decide) volume
  intro i
  fin_cases i
  · exact ⟨r0, certify ok0⟩
  · exact ⟨r1, certify ok1⟩
  · exact ⟨r2, certify ok2⟩
  · exact ⟨r3, certify ok3⟩
  · exact ⟨r4, certify ok4⟩
  · exact ⟨r5, certify ok5⟩
  · exact ⟨r6, certify ok6⟩
  · exact ⟨r7, certify ok7⟩
  · exact ⟨r8, certify ok8⟩
  · exact ⟨r9, certify ok9⟩
  · exact ⟨r10, certify ok10⟩
  · exact ⟨r11, certify ok11⟩
  · exact ⟨r12, certify ok12⟩
  · exact ⟨r13, certify ok13⟩
  · exact ⟨r14, certify ok14⟩
  · exact ⟨r15, certify ok15⟩
  · exact ⟨r16, certify ok16⟩
  · exact ⟨r17, certify ok17⟩
  · exact ⟨r18, certify ok18⟩
  · exact ⟨r19, certify ok19⟩
  · exact ⟨r20, certify ok20⟩
  · exact ⟨r21, certify ok21⟩
  · exact ⟨r22, certify ok22⟩

end Sun303516.LowCert


namespace Sun303516.HighCert
open Sun303516.RowTest Sun303516.Dyadic

def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
def primeAt (j : ℕ) : ℕ := ps.getD j 1
def offset : ℕ := 3 * 2^4162

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem listed : Listed primeAt 67 344 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem volume : Nat.factorial 67 * (2^3372 * offset^(67-1)) < 2^278528 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem separation (t : ℕ) (ht : 280377 ≤ t) (h : ∀ i : ℕ, 0 ≤ i → i < 67 →
    ∃ a : ℕ → ℕ, CertRow 67 offset t 278528 i primeAt a) :
    Separated 344 278528 3372 := by
  exact enforce (t:=t) (K:=offset) (b:=278528) (E:=3372) listed
    (Nat.dvd_mul_right 3 _) (by omega) volume (fun i => h i (Nat.zero_le _) i.isLt)

end Sun303516.HighCert

open Sun303516 Sun303516.Analytic Sun303516.StepAudit

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_mo_303516_R3_H3_R1.H1 := by
  intro rows
  have sep (t : ℕ) (ht : 280377 ≤ t) : Separated 344 278528 3372 := by
    have hrows := rows t ht
    apply HighCert.separation t ht
    dsimp only [Dyadic.CertRow,HighCert.offset,HighCert.primeAt,HighCert.ps,Dyadic.exactLog]
    dsimp only at hrows
    exact hrows
  have hsep := sep 280377 le_rfl
  intro x y hx hy hc _hyx hd hm hav hq hb
  have hs : CyclicSet x.primeFactors :=
    ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
      fun h => hx.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h), hav⟩
  have u : Frame x y := ⟨hx,hy,hs,hd,hm,
    fun {B} hB => ⟨hy,hx,hc,hd,hq B hB⟩,fun {B L} => hb B L⟩
  exact u.middle hsep LowCert.separation
