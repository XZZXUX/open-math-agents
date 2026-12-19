import OMAReductions.R_mo_303516_R3_H3_R1

/-!
MO 303516. A cyclic-prime sieve and two separation bounds. Apache-2.0.

The damped product controls the loss from deleting the last three
quarters of a logarithmic interval. Restricting the sieve weight to the
remaining quarter improves the product bound first to 90, then to 85.
A backwards comparison on a finite grid improves this to 55.5. Each
comparison uses only the earlier certified weight and a differential
bound for the damped Euler product between its downward jumps.
A 47-column certificate now suffices. Its last five rows, and the entire
10-column certificate used in the second step, are proved in this file.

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

end Sun303516
end
end


-- Moments
section
/-!
Explicit estimates for a finite set of primes. The factorial bound
keeps its linear term. The first four primes are treated separately
when estimating the tail of the first moment.
-/
noncomputable section
namespace Sun303516.Analytic
open Finset Real
variable {N : ℕ}

theorem fact_log_keep (hn : 1 ≤ N) :
    log N.factorial ≤ ((N:ℝ)+1)*log N - N + 1 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; norm_num
    have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
    have hn' : 0 < (n:ℝ)+1 := by linarith
    have hq := one_sub_inv_le_log_of_pos (div_pos hn' hp)
    rw [log_div hn'.ne' hp.ne', inv_div] at hq
    have h1 : 1 ≤ ((n:ℝ)+1)*(log ((n:ℝ)+1) - log n) := by
      have h2 := mul_le_mul_of_nonneg_left hq hn'.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hn'.ne'] at h2
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_succ,
      log_mul hn'.ne' (by positivity)]
    linarith only [ih (by omega),h1]

theorem fact_log_estimate (hN : 100 ≤ N) :
    log N.factorial ≤ N*log N - (9/10)*(N:ℝ) := by
  have he : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (10:ℝ) ≤ √(N:ℝ) := by
    exact (le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; linarith)
  nlinarith only [hs,sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),he,
    log_root _ (by linarith : (0:ℝ) < N),fact_log_keep (N:=N) (by omega),
    sq_nonneg (√(N:ℝ)-10)]

theorem prime_log_save (hN : 100 ≤ N) :
    ∑ p ∈ Nat.primesLE N, log p/(p:ℝ) ≤ log N + 1/2 := by
  have hn : 0 < N := by omega
  have hpos : (0:ℝ) < N := by positivity
  have hl : log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_sum]
  refine le_trans (b:= (N*log N - (9/10)*(N:ℝ)) + N * log 4) ?_
    (by nlinarith only [mul_le_mul_of_nonneg_left hl hpos.le])
  have hlog := fact_log_estimate hN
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


def momentTerm (n : ℕ) := log n / ((n:ℝ)*(n-1:ℝ))

theorem initial_moment : ∑ p ∈ Nat.primesLE 9, momentTerm p ≤ 5/6 := by
  have h4 : log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have h7 : log 7 ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have hh := exp_nat_lower 2
    norm_num at hh
    linarith
  have h3 := log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤4)
  have h5 := log_le_log (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ)≤7)
  rw [show Nat.primesLE 9 = {2,3,5,7} by decide +kernel]
  norm_num [momentTerm,Finset.sum_insert]
  linarith [Real.log_two_lt_d9]

theorem upper_moment_tail (hn : 9 ≤ N) :
    ∑ n ∈ Icc 10 N, momentTerm n ≤ 2*(1/3-1/√(N:ℝ)) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with he|he
    · have : n = 8 := by omega
      subst n
      norm_num [show √(9:ℝ)=3 by norm_num]
    · rw [sum_Icc_succ_top (by omega)]
      have hh := log_tail_step (x:=↑(n+1:ℕ)) (by exact_mod_cast (by omega : 2 ≤ n+1))
      unfold momentTerm
      unfold momentTerm at ih
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh ⊢
      linarith only [ih (by omega),hh]

theorem moment_save (hN : 100 ≤ N) : moment (Nat.primesLE N) ≤ log N + 2 := by
  have ha : Nat.primesLE N ⊆ Nat.primesLE 9 ∪ Icc 10 N := by
    intro p hp
    obtain ⟨hn,hp⟩ := Nat.mem_primesLE.mp hp
    rw [mem_union,mem_Icc,Nat.mem_primesLE]
    by_cases h : p ≤ 9
    · exact Or.inl ⟨h,hp⟩
    · exact Or.inr ⟨by omega,hn⟩
  have hd : Disjoint (Nat.primesLE 9) (Icc 10 N) := by
    rw [disjoint_left]
    intro p hp hq
    have := (Nat.mem_primesLE.mp hp).1
    have := (mem_Icc.mp hq).1
    omega
  have ht : ∑ p ∈ Nat.primesLE N, momentTerm p ≤
      ∑ p ∈ Nat.primesLE 9 ∪ Icc 10 N, momentTerm p := by
    refine sum_le_sum_of_subset_of_nonneg ha ?_
    intro p hp _
    have hq : 2 ≤ p := by
      rcases mem_union.mp hp with h|h
      · exact (Nat.mem_primesLE.mp h).2.two_le
      · have := (mem_Icc.mp h).1; omega
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hq
    exact div_nonneg (log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  rw [sum_union hd] at ht
  have he : moment (Nat.primesLE N) = (∑ p ∈ Nat.primesLE N, log p/(p:ℝ)) +
      (∑ p ∈ Nat.primesLE N, momentTerm p) := by
    rw [moment, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h := prime_one (all_prime N p hp)
    have h1 : (p:ℝ) ≠ 0 := by linarith
    have h2 : (p:ℝ) - 1 ≠ 0 := by linarith
    unfold momentTerm
    field_simp
    ring
  have hr : 0 ≤ 1 / √(N:ℝ) := by positivity
  rw [he]
  linarith only [ht,initial_moment,upper_moment_tail (N:=N) (by omega),prime_log_save hN,hr]

theorem product_save (hN : 100 ≤ N) : D (Nat.primesLE N) ≤ 2*(log N + 3) := by
  linarith only [D_moment (all_prime N), moment_save hN]

end Sun303516.Analytic
end
end

-- Intervals
section
/-!
For a threshold s, truncate by log p ≤ s. The damped Euler product is
piecewise smooth with downward jumps. A lower bound at an earlier
threshold supplies a uniform sieve weight over an interval.
-/
noncomputable section
namespace Sun303516.Analytic
open Real Finset
variable {S U V : Finset ℕ} {a b t u g R : ℝ}

theorem cutoff_many (ht : 10 ≤ t) : 8192 ≤ cutoff t := by
  apply (Nat.le_floor_iff (exp_pos _).le).mpr
  refine le_trans ?_ (exp_le_exp.mpr (show (↑(10:ℕ):ℝ) ≤ t by norm_num; linarith))
  exact le_trans (by norm_num) (exp_nat_lower 10)

def cutPr (S : Finset ℕ) (a : ℝ) := S.filter fun p : ℕ => log p ≤ a
def curve (S : Finset ℕ) (a : ℝ) := damped (cutPr S a) a

theorem cut_subset (S : Finset ℕ) (a : ℝ) : cutPr S a ⊆ S := filter_subset .. 

theorem cut_log (S : Finset ℕ) (a : ℝ) : ∀ p ∈ cutPr S a, log p ≤ a :=
  fun _ hp => (mem_filter.mp hp).2

theorem cut_mono (S : Finset ℕ) (h : a ≤ b) : cutPr S a ⊆ cutPr S b := by
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (cut_log S _ _ hp).trans h⟩

theorem cut_self (h : ∀ p ∈ S, log p ≤ a) : cutPr S a = S := filter_true_of_mem h

theorem cut_cut (S : Finset ℕ) (h : a ≤ b) :
    cutPr (cutPr S b) a = cutPr S a := by
  ext p
  simp only [cutPr,mem_filter]
  exact ⟨fun hh => ⟨hh.1.1,hh.2⟩, fun hh => ⟨⟨hh.1,hh.2.trans h⟩,hh.2⟩⟩

theorem curve_le (hp : Primes S) (a : ℝ) : curve S a ≤ D (cutPr S a) := by
  have hd := D_pos (hp.sub (cut_subset S a))
  unfold curve damped
  exact sub_le_self _ (by positivity)

theorem fixed_interval (S : Finset ℕ) (hab : a ≤ b)
    (hs : ∀ t ∈ Set.Icc a b, (S.card:ℝ)*D S*exp (-t) ≤ R) :
    damped S b ≤ damped S a + (b-a)*R := by
  let f := fun u => u*R - damped S u
  let g' := fun u => R - (S.card:ℝ)*D S*exp (-u)
  have hd (u : ℝ) : HasDerivAt f (g' u) u := by
    convert (((hasDerivAt_id' u).mul_const R).sub (damped_deriv S u)) using 1
    all_goals first | rfl | simp [g']
  have hm : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g') (convex_Icc a b)
    · exact fun u _ => (hd u).continuousAt.continuousWithinAt
    · exact fun u _ => (hd u).hasDerivWithinAt
    · exact fun u hu => sub_nonneg.mpr (hs u (interior_subset hu))
  have ht := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  unfold f at ht
  linarith only [ht]

theorem finite_interval (h : Primes S) (hab : a ≤ b)
    (hs : ∀ p ∈ S, log p ≤ b)
    (hm : ∀ V ⊆ S, cutPr S a ⊆ V → ∀ t ∈ Set.Icc a b,
      (∀ p ∈ V, log p ≤ t) → (V.card:ℝ)*D V*exp (-t) ≤ R) :
    damped S b ≤ damped (cutPr S a) a + (b-a)*R := by
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    rw [cut_self (S:=∅) (a:=a) (by simp)]
    exact fixed_interval _ hab (fun t ht => hm _ (Subset.refl _) (cut_subset ..) t ht (by simp))
  | insert p S hmax ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hmax p he)
    have h0 := h p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hi : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1 q hq).pos)
        (by exact_mod_cast (hmax q hq).le)
    have hb : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hi q he
    by_cases hp : log p ≤ a
    · have hall := fun q hq => (hb q hq).trans hp
      rw [cut_self hall]
      exact fixed_interval _ hab (fun t ht =>
        hm _ (Subset.refl _) (cut_subset ..) t ht (fun q hq => (hall q hq).trans ht.1))
    · have hpa : a ≤ log p := le_of_not_ge hp
      have hpb := hs p (mem_insert_self ..)
      have he : cutPr (insert p S) a = cutPr S a := by
        unfold cutPr
        rw [filter_insert,if_neg hp]
      rw [he] at hm ⊢
      have hleft := ih h1 hpa hi (fun V hv hw t ht =>
        hm V (hv.trans (subset_insert ..)) hw t ⟨ht.1, ht.2.trans hpb⟩)
      have hright := fixed_interval (insert p S) hpb (R:=R) (fun t ht =>
        hm _ (Subset.refl _) ((cut_subset ..).trans (subset_insert ..))
          t ⟨hpa.trans ht.1,ht.2⟩ (fun q hq => (hb q hq).trans ht.1))
      linarith only [hright,hleft,no_up_jump h1 h0 hn]

theorem CyclicSet.drift (h : CyclicSet S) (hab : a ≤ b)
    (hm : ∀ V ⊆ cutPr S b, cutPr S a ⊆ V → ∀ t ∈ Set.Icc a b,
      (∀ p ∈ V, log p ≤ t) → (V.card:ℝ)*D V*exp (-t) ≤ R) :
    curve S b ≤ curve S a + (b-a)*R := by
  have hi := h.primes.sub (cut_subset S b)
  unfold curve
  have hh := finite_interval (R:=R) hi hab (cut_log S b)
  rw [cut_cut S hab] at hh
  exact hh hm

theorem coarse_decreasing (ha : 20 ≤ a) (ht : a ≤ t) :
    17*(t+5)/(t-5)^2 ≤ 17*(a+5)/(a-5)^2 := by
  have h1 : 0 < a-5 := by linarith
  have h2 : 0 < t-5 := by linarith
  have h3 : 1/(t-5) ≤ 1/(a-5) := one_div_le_one_div_of_le h1 (by linarith)
  have h4 : 1/(t-5)^2 ≤ 1/(a-5)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h1.le (by linarith) _)
  have split (x : ℝ) (hx : 0 < x-5) :
      17*(x+5)/(x-5)^2 = 17*(1/(x-5)) + 170*(1/(x-5)^2) := by
    field_simp
    ring
  rw [split a h1,split t h2]
  linarith only [h3,h4]

theorem CyclicSet.coarse (h : CyclicSet S) (ha : 20 ≤ a) (hab : a ≤ b) :
    curve S b ≤ curve S a + (b-a)*(17*(a+5)/(a-5)^2) := by
  apply h.drift hab
  intro V hv _ t ht hs
  exact ((h.sub (hv.trans (cut_subset ..))).count_neg_exp (ha.trans ht.1) hs).trans
    (coarse_decreasing ha ht.1)

def WeightFloor (S : Finset ℕ) (a b g : ℝ) : Prop :=
  ∀ V ⊆ cutPr S b, cutPr S a ⊆ V → ∀ z : ℕ, 0 < z → (z:ℝ) ≤ exp (b/2) →
    (a-5)/2 ≤ log z → g ≤ G V z

theorem CyclicSet.moment_floor (h : CyclicSet S) (ha : 40 ≤ u) (hu : u ≤ a)
    {p : ℝ} (_hp : 0 ≤ p) (hd : p ≤ curve S u) (hx : 0 ≤ (a-5)/2-u-2)
    (hg : g ≤ p*((a-5)/2-u-2)) : WeightFloor S a b g := by
  intro V hv hv' z hz _ hz1
  let U := cutPr S u
  have sub : U ⊆ V := (cut_mono S hu).trans hv'
  have hu' := h.primes.sub (cut_subset S u)
  have hi := (bounded_iff hu').mpr (cut_log S u)
  have hn := cutoff_many (show 10 ≤ u by linarith)
  have hM : moment U ≤ u+2 := by
    refine le_trans ?_ ((moment_save (show 100 ≤ cutoff u by omega)).trans
      (add_le_add_left (log_cutoff (show 0 ≤ u by linarith)) 2))
    unfold moment U
    apply sum_le_sum_of_subset_of_nonneg hi
    intro q hq _
    have hq1 := prime_one (Nat.mem_primesLE.mp hq).2
    exact div_nonneg (log_nonneg hq1.le) (by linarith)
  have hw := W_lower hu' (show log z ≤ log ((z:ℝ)+1) from
    log_le_log (by positivity) (by linarith))
  have hodd := (h.sub (hv.trans (cut_subset ..))).odd
  refine hg.trans (le_trans ?_ ((hw.trans (W_sub sub z)).trans (W_le_G hodd z)))
  exact mul_le_mul (hd.trans (curve_le h.primes u)) (by linarith) hx (D_pos hu').le

theorem CyclicSet.ratio_floor (h : CyclicSet S) (ha : 40 ≤ u) (hu : u ≤ a)
    (hb : b ≤ 2*u) {p : ℝ} (hp : 0 ≤ p) (hd : p ≤ curve S u)
    (hg : g * (16*(u+3)) ≤ p*(a-5)^2) : WeightFloor S a b g := by
  intro V hv hv' z hz hz2 hz1
  let U := cutPr S u
  have sub : U ⊆ V := (cut_mono S hu).trans hv'
  have hu' := h.primes.sub (cut_subset S u)
  have hi := (bounded_iff hu').mpr (cut_log S u)
  have hn := cutoff_many (show 10 ≤ u by linarith)
  have hc : z ≤ cutoff u := (Nat.le_floor_iff (exp_pos _).le).mpr
    (hz2.trans (exp_le_exp.mpr (by linarith)))
  have h0 := W_all_lower hc
  have h1 := W_ratio (N:=z) (all_prime (cutoff u)) hi le_rfl
  have hw := (W_sub sub z).trans (W_le_G (h.sub (hv.trans (cut_subset ..))).odd z)
  have h2 := (mul_le_mul_of_nonneg_right h0 (D_pos hu').le).trans (h1.trans
    (mul_le_mul_of_nonneg_right hw (D_pos (all_prime (cutoff u))).le))
  have hz0 : 0 ≤ G V z := nonneg_of_mul_nonneg_left
    (le_trans (mul_nonneg (by positivity) (D_pos hu').le) h2) (D_pos (all_prime _))
  have ht := (product_save (show 100 ≤ cutoff u by omega)).trans
    (show 2*(log (cutoff u)+3) ≤ 2*(u+3) by linarith [log_cutoff (show 0 ≤ u by linarith)])
  have h3 := h2.trans (mul_le_mul_of_nonneg_left ht hz0)
  have h4 := mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ (a-5)/2 by linarith) hz1 2) (by norm_num : (0:ℝ) ≤ 2))
    (hd.trans (curve_le h.primes u)) hp (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < 16*(u+3) by linarith)
  linarith only [hg,h4,h3]

end Sun303516.Analytic
end
end

-- PanelBase
section
noncomputable section
namespace Sun303516.Analytic
open Real Finset

/-! A short list of primes that need not be complete. For each assignment
of the first six odd primes, the product of the forced omissions is
at least 5.36. -/
def sample : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,101,103,109,113,127,131,137,139,151,157,163,181,191,193,197,199,211,223,229,239,241,251,271,277,281,283,307,311,313,331,337,349,353,367,373,379,397,401,409,419,421,431,433,439,443,449,457,461,463,487,491,499,521,523,541,547,571,577,599,601,607,613,617,619,631,641,643,647,659,661,673,677,683,691,701,709,727,733,739,743,751,757,761,769,787,811,821,823,827,829,853,859,877,881,883,907,911,919,937,941,947,953,967,971,991,997,1009,1013,1021,1031,1033,1039,1051,1061,1063,1069,1087,1091,1093,1117,1123,1129,1151,1153,1163,1171,1181,1201,1213,1223,1231,1237,1249,1259,1277,1279,1289,1291,1297,1301,1303,1321,1327,1361,1373,1381,1399,1409,1423,1429,1447,1451,1453,1459,1471,1481,1483,1489,1499,1511,1531,1543,1549,1567,1571,1579,1583,1597,1601,1607,1609,1613,1621,1627,1657,1663,1667,1669,1693,1699,1709,1721,1723,1741,1747,1753,1759,1777,1783,1789,1801,1811,1831,1847,1861,1867,1871,1873,1877,1879,1901,1931,1933,1951,1973,1987,1993,1999,2003,2011,2017,2029,2053,2069,2081,2083,2087,2089,2111,2113,2129,2131,2137,2141,2143,2161,2179,2203,2213,2221,2237,2239,2251,2267,2269,2281,2287,2293,2297,2311,2333,2339,2341,2347,2351,2371,2377,2381,2383,2389,2393,2399,2411,2423,2437,2441,2467,2473,2503,2521,2531,2539,2549,2551,2557,2591,2593,2617,2621,2633,2647,2659,2663,2671,2677,2683,2687,2689,2707,2711,2713,2719,2729,2731,2741,2749,2767,2789,2791,2797,2801,2803,2833,2843,2851,2857,2861,2887,2917,2927,2939,2953,2969,2971,3001,3011,3019,3037,3041,3049,3061,3067,3079,3109,3121,3137,3163,3169,3181,3187,3191,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3361,3371,3373,3389,3391,3407,3433,3457,3461,3463,3469,3491,3499,3511,3517,3529,3541,3547,3557,3559,3571,3581,3583,3607,3613,3631,3637,3643,3671,3673,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3793,3797,3821,3823,3847,3851,3853,3877,3881,3889,3907,3911,3917,3919,3931,3943,3967,4001,4003,4013,4019,4021,4027,4049,4051,4057,4091,4093,4099,4111,4129,4153,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4261,4271,4273,4297,4327,4339,4357,4363,4391,4397,4421,4423,4441,4447,4451,4481,4483,4507,4513,4519,4523,4549,4561,4567,4591,4597,4603,4621,4639,4643,4649,4651,4657,4663,4691,4721,4723,4729,4733,4751,4759,4783,4789,4801,4813,4817,4831,4861,4871,4889,4903,4909,4931,4933,4943,4951,4957,4967,4969,4973,4987,4993,4999,5011,5021,5023,5039,5051,5059,5077,5081,5101,5107,5113,5119,5153,5167,5171,5179,5197,5209,5227,5231,5233,5237,5261,5279,5281,5303,5323,5347,5351,5381,5407,5413,5419,5431,5437,5441,5443,5449,5471,5479,5501,5503,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5641,5647,5651,5653,5657,5659,5669,5683,5689,5701,5711,5737,5741,5743,5749,5779,5783,5791,5801,5821,5827,5839,5849,5851,5857,5861,5867,5869,5881,5897,5903,5923,5953,5981,6007,6011,6029,6037,6043,6053,6067,6073,6079,6091,6101,6121,6131,6133,6151,6163,6199,6203,6211,6217,6221,6229,6247,6257,6271,6277,6287,6301,6311,6329,6337,6343,6359,6361,6367,6373,6379,6397,6421,6427,6449,6451,6469,6481,6491,6521,6529,6547,6551,6553,6563,6571,6577,6581,6607,6619,6637,6661,6673,6679,6689,6691,6701,6703,6709,6733,6761,6763,6781,6791,6793,6823,6829,6833,6841,6869,6871,6883,6907,6911,6917,6949,6959,6961,6967,6971,6991,6997,7001,7019,7027,7039,7043,7057,7069,7121,7127,7129,7151,7159,7177,7207,7211,7213,7219,7229,7237,7243,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7451,7459,7477,7481,7489,7507,7537,7541,7547,7549,7561,7573,7583,7589,7591,7603,7621,7639,7669,7673,7681,7687,7691,7699,7717,7723,7741,7753,7757,7759,7789,7841,7853,7867,7873,7877,7879,7883,7901,7927,7933,7951,7963,7993,8009,8011,8017,8053,8059,8081,8087,8089,8093,8101,8111,8161,8167,8171,8179,8191]

def reject (a b c d e f : Bool) (q : ℕ) : Bool :=
  q == 2 || (if a then q % 3 == 1 else q == 3) ||
  (if b then q % 5 == 1 else q == 5) ||
  (if c then q % 7 == 1 else q == 7) ||
  (if d then q % 11 == 1 else q == 11) ||
  (if e then q % 13 == 1 else q == 13) ||
  (if f then q % 17 == 1 else q == 17)

def basePanel (a b c d e f : Bool) := sample.filter (reject a b c d e f)

def strongPanel (s : List ℕ) : Prop :=
  134 * (s.map (fun p => p-1)).prod ≤ 25 * s.prod

def after (k : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (k < x) && after x xs

theorem after_correct {k : ℕ} {s : List ℕ} (h : after k s = true) :
    s.Nodup ∧ ∀ x ∈ s, k < x := by
  induction s generalizing k with
  | nil => simp
  | cons a s ih =>
    simp only [after,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hd,he⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (he a ha),hd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h.1
    · exact h.1.trans (he x hx)

def sampleTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ 8192) &&
    (if p ≤ 91 then decide (Nat.Prime p) else Nat.gcd p (Nat.factorial 91) == 1)

theorem sampleTest_sound {p : ℕ} (he : sampleTest p = true) : Nat.Prime p ∧ p ≤ 8192 := by
  simp only [sampleTest,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨hlo,hhi⟩,hg⟩ := he
  refine ⟨?_,hhi⟩
  split at hg
  · exact of_decide_eq_true hg
  · have hc : Nat.gcd p (Nat.factorial 91) = 1 := eq_of_beq hg
    by_contra hn
    have hpr := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := (Nat.minFac_sq_le_self (by omega : 0 < p) hn).trans hhi
    have hh : p.minFac ≤ 91 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hpr.pos hh)
    rw [hc] at hd
    exact hpr.ne_one (Nat.eq_one_of_dvd_one hd)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem samplePr : ∀ p ∈ sample, Nat.Prime p ∧ p ≤ 8192 := by
  have he : sample.all sampleTest = true := by decide +kernel
  exact fun _ hp => sampleTest_sound ((List.all_eq_true.mp he) _ hp)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sampleND : sample.Nodup :=
  (after_correct (s:=sample) (k:=0) (by decide +kernel)).1


end Sun303516.Analytic
end
end

-- Panel
section
noncomputable section
namespace Sun303516.Analytic
open Real Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples000 : ∀ d e f : Bool, strongPanel (basePanel false false false d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples001 : ∀ d e f : Bool, strongPanel (basePanel false false true d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples010 : ∀ d e f : Bool, strongPanel (basePanel false true false d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples011 : ∀ d e f : Bool, strongPanel (basePanel false true true d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples100 : ∀ d e f : Bool, strongPanel (basePanel true false false d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples101 : ∀ d e f : Bool, strongPanel (basePanel true false true d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples110 : ∀ d e f : Bool, strongPanel (basePanel true true false d e f) := by
  unfold strongPanel
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem samples111 : ∀ d e f : Bool, strongPanel (basePanel true true true d e f) := by
  unfold strongPanel
  decide +kernel

theorem strongPanels : ∀ a b c d e f : Bool, strongPanel (basePanel a b c d e f) := by
  intro a b c
  cases a <;> cases b <;> cases c
  · exact samples000
  · exact samples001
  · exact samples010
  · exact samples011
  · exact samples100
  · exact samples101
  · exact samples110
  · exact samples111

theorem list_ratio {s : List ℕ} (hd : s.Nodup) (hp : ∀ p ∈ s, Nat.Prime p) :
    0 < ((s.map (fun p => p-1)).prod:ℕ) ∧
    D s.toFinset * ((s.map (fun p => p-1)).prod:ℕ) = (s.prod:ℝ) := by
  induction s with
  | nil => simp [D]
  | cons a s ih =>
    obtain ⟨hf,hd⟩ := List.nodup_cons.mp hd
    have h := (hp a (List.mem_cons_self ..)).one_lt
    have hm : (1:ℝ) < a := by exact_mod_cast h
    have hna : a ∉ s.toFinset := by simpa
    obtain ⟨hi,hq⟩ := ih hd (fun p ph => hp p (List.mem_cons_of_mem _ ph))
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Nat.cast_mul,
      Nat.cast_sub h.le,Nat.cast_one]
    refine ⟨Nat.mul_pos (by omega) hi,?_⟩
    rw [D,prod_insert hna, ← D, ← hq]
    have hn : (a:ℝ) - 1 ≠ 0 := by linarith
    field_simp

theorem panelBound (a b c d e f : Bool) :
    134/25 ≤ D (basePanel a b c d e f).toFinset := by
  have ha := strongPanels a b c d e f
  have h := list_ratio (s:=basePanel a b c d e f) (sampleND.filter _)
    (fun p hp => (samplePr p (List.mem_filter.mp hp).1).1)
  generalize basePanel a b c d e f = z at *
  have he : (0:ℝ) < ↑((z.map (fun p => p-1)).prod:ℕ) := by exact_mod_cast h.1
  apply le_of_mul_le_mul_right _ he
  rw [h.2]
  unfold strongPanel at ha
  have hx : (134:ℝ) * ↑((z.map (fun p => p-1)).prod:ℕ) ≤ 25 * (z.prod:ℝ) := by exact_mod_cast ha
  linarith

variable {S : Finset ℕ} {p q : ℕ} {t : ℝ}

theorem CyclicSet.forbid (h : CyclicSet S) (hq : q ∈ S) (p : ℕ) :
    (if decide (p ∈ S) then q % p == 1 else q == p) = false := by
  by_cases hp : p ∈ S
  · simp only [hp,decide_true,if_true,beq_eq_false_iff_ne]
    intro he
    have hd := Nat.mod_add_div q p
    exact h.avoids p hp q hq ⟨q/p,by omega⟩
  · have hne : q ≠ p := fun e => hp (e ▸ hq)
    simp [hp,hne]

theorem CyclicSet.lost (h : CyclicSet S) :
    ∃ U : Finset ℕ, Primes U ∧ (∀ q ∈ U, q ≤ 8192) ∧ Disjoint U S ∧ 134/25 ≤ D U := by
  let b := fun p => decide (p ∈ S)
  let s := basePanel (b 3) (b 5) (b 7) (b 11) (b 13) (b 17)
  refine ⟨s.toFinset, ?_, ?_, ?_, panelBound ..⟩
  · intro q hq
    exact (samplePr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).1
  · intro q hq
    exact (samplePr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).2
  · rw [disjoint_left]
    intro q he hq
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    have h2 : q ≠ 2 := fun e => h.odd (e ▸ hq)
    change reject (b 3) (b 5) (b 7) (b 11) (b 13) (b 17) q = true at h1
    simp only [reject,b,h.forbid hq, Bool.or_false, beq_iff_eq] at h1
    exact h2 h1

theorem CyclicSet.cheap (h : CyclicSet S) (ht : 10 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) :
    134 * D S ≤ 50 * (t+3) := by
  obtain ⟨U,hp,hu,hd,hl⟩ := h.lost
  have hn := cutoff_many ht
  have hm : U ⊆ Nat.primesLE (cutoff t) :=
    fun q hq => Nat.mem_primesLE.mpr ⟨(hu q hq).trans hn,hp q hq⟩
  have hsub := union_subset hm ((bounded_iff h.primes).mpr hs)
  have hb := (D_mono (all_prime _) hsub).trans
    (product_save (show 100 ≤ cutoff t by omega))
  rw [show D (U ∪ S) = D U * D S by rw [D,prod_union hd,D,D]] at hb
  linarith only [hb,log_cutoff (show 0 ≤ t by linarith),
    mul_le_mul_of_nonneg_right hl (D_pos h.primes).le]

end Sun303516.Analytic
end
end

-- Gain
section
noncomputable section
namespace Sun303516.Analytic
open Real Finset
variable {S V : Finset ℕ} {a b t g : ℝ}

theorem CyclicSet.local_mass (h : CyclicSet S) (ha : 40 ≤ a)
    (hg : 129/125 < g) (hmax : g ≤ 1000000) (hw : WeightFloor S a b g)
    (hv : V ⊆ cutPr S b) (hu : cutPr S a ⊆ V) (ht : t ∈ Set.Icc a b)
    (hs : ∀ p ∈ V, log p ≤ t) : (V.card:ℝ)*exp (-t) ≤ (129/125)/g := by
  have ht0 := ha.trans ht.1
  have ht1 : 20 ≤ t := by linarith
  have hV := h.sub (hv.trans (cut_subset ..))
  obtain ⟨z,hz,_,hz1,hz2⟩ := choose_z ht1
  have hn := (bounded_iff hV.primes).mpr hs
  have he : (cutoff t:ℝ) ≤ exp t := Nat.floor_le (exp_pos t).le
  have hE : exp (t/2) * exp (t/2) = exp t := by rw [← exp_add,add_halves]
  have hlow : 50000000 ≤ exp (t/2) := by
    refine le_trans ?_ (exp_le_exp.mpr (show (↑(20:ℕ):ℝ) ≤ t/2 by norm_num; linarith))
    exact le_trans (by norm_num) (exp_nat_lower 20)
  have hw' := hw V hv hu z hz (le_trans (show (z:ℝ) ≤ exp (t/2) by linarith)
    (exp_le_exp.mpr (by linarith [ht.2]))) (by linarith [ht.1])
  let B := V.filter fun n => z < n
  let C := V.filter fun n => ¬ z < n
  have hb : (B.card:ℝ)*g ≤ 103/100*exp t := by
    refine (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α:=ℝ) B.card)).trans
      ((hV.sift hn hz).trans ?_)
    nlinarith only [he,hE,pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) z) hz2 2]
  have hC : C.card ≤ z := by
    have hsub : C ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hV.primes p hp).one_le,le_of_not_gt hq⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hgp : 0 < g := by linarith
  have hc : (C.card:ℝ)*g ≤ exp t/500 := by
    have h1 : (C.card:ℝ) ≤ exp (t/2)/10 :=
      le_trans (by exact_mod_cast hC : (C.card:ℝ) ≤ z) hz2
    have h2 : g ≤ exp (t/2)/50 := by linarith
    refine (mul_le_mul h1 h2 hgp.le (by positivity)).trans ?_
    linarith only [hE]
  have hsplit : V.card = B.card + C.card := (card_filter_add_card_filter_not (fun n => z < n)).symm
  rw [hsplit,Nat.cast_add,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hgp]
  linarith only [hb,hc]

theorem CyclicSet.gain (h : CyclicSet S) (ha : 40 ≤ a) (hab : a ≤ b)
    (hg : 129/125 < g) (hmax : g ≤ 1000000) (hw : WeightFloor S a b g) :
    curve S b * (g - 129/125 - (b-a)*(129/125)) ≤ curve S a * (g-129/125) := by
  let B := cutPr S b
  have hB := h.primes.sub (cut_subset S b)
  have hpos := D_pos hB
  have hgp : 0 < g := by linarith
  have hdr : curve S b ≤ curve S a + (b-a)*((129/125)/g*D B) := by
    apply h.drift hab
    intro V hv hu t ht hs
    rw [mul_right_comm]
    exact mul_le_mul (h.local_mass ha hg hmax hw hv hu ht hs) (D_mono hB hv)
      (D_pos (hB.sub hv)).le (by positivity)
  have hend : (B.card:ℝ)*exp (-b) ≤ (129/125)/g :=
    h.local_mass ha hg hmax hw (Subset.refl _) (cut_mono S hab)
      ⟨hab,le_rfl⟩ (cut_log S b)
  have hle : D B * (g-129/125) ≤ curve S b * g := by
    have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ hgp).mp hend) hpos.le
    change D B * _ ≤ (D B - B.card*D B*exp (-b)) * g
    linarith only [he]
  have hlt : 0 < g-129/125 := by linarith
  have hm : (129/125)/g*D B ≤ (129/125)*curve S b/(g-129/125) := by
    apply (le_div_iff₀ hlt).mpr
    field_simp
    linarith only [hle]
  have hfinal := hdr.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hab)) (curve S a))
  rw [← mul_div_assoc, ← sub_le_iff_le_add'] at hfinal
  linarith only [(le_div_iff₀ hlt).mp hfinal]

end Sun303516.Analytic
end
end

-- Grid
section
/-!
The backwards comparison uses thresholds in hundredths, with a lower
bound on the damped product in units of 1/100000. Each interval either
uses the absolute derivative bound, or reads one certified point of a
previous pass to bound the sieve weight throughout the interval.
-/
noncomputable section
namespace Sun303516.Analytic.Backward
open Real

abbrev Pin := ℕ × ℕ

def Safe (S : Finset ℕ) (v : Pin) : Prop :=
  4000 ≤ v.1 ∧ (v.2:ℝ)/100000 ≤ curve S (v.1/100:ℝ)

def permitted (a b v w n d : ℕ) : Bool :=
  decide (0 < d ∧ 129*d < 125*n ∧ n ≤ 1000000*d ∧
    129*(b-a)*d ≤ 100*(125*n-129*d) ∧
    100*v*(125*n-129*d) + 129*w*(b-a)*d ≤ 100*w*(125*n-129*d))

def tile (a b v w u p : ℕ) : Bool :=
  decide (4000 ≤ a ∧ a ≤ b) &&
  (decide (v*(a-500)^2 + 1700000*(b-a)*(a+500) ≤ w*(a-500)^2) ||
    (decide (u ≤ a ∧ 2*u+900 ≤ a) &&
      permitted a b v w (p*(a-(2*u+900))) 20000000) ||
    (decide (u ≤ a ∧ b ≤ 2*u) &&
      permitted a b v w (p*(a-500)^2) (160000000*(u+300))))

variable {S : Finset ℕ} {a b v w n d u p : ℕ}

theorem raise_step (h : CyclicSet S)
    (ha : 4000 ≤ a) (hab : a ≤ b)
    (hw : (w:ℝ)/100000 ≤ curve S (b/100:ℝ))
    (hf : WeightFloor S (a/100:ℝ) (b/100:ℝ) ((n:ℝ)/d))
    (hc : permitted a b v w n d = true) :
    (v:ℝ)/100000 ≤ curve S (a/100:ℝ) := by
  unfold permitted at hc
  obtain ⟨hd,hn,hm,hstep,hprop⟩ := of_decide_eq_true hc
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn' : 129 * (d:ℝ) < 125*n := by exact_mod_cast hn
  have hg : (129:ℝ)/125 < n/d := by
    rw [div_lt_div_iff₀ (by norm_num) hd']
    linarith
  have he : (n:ℝ)/d ≤ 1000000 := (div_le_iff₀ hd').mpr (by exact_mod_cast hm)
  have h1 : (4000:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a:ℝ) ≤ b := by exact_mod_cast hab
  have h3 := h.gain (by linarith : (40:ℝ) ≤ a/100)
    (by linarith : (a:ℝ)/100 ≤ b/100) hg he hf
  have hl : 129*(↑(b-a:ℕ):ℝ)*d ≤ 100*↑(125*n-129*d:ℕ) := by exact_mod_cast hstep
  have ht : 100*(v:ℝ)*↑(125*n-129*d:ℕ)+129*w*↑(b-a:ℕ)*d ≤ 100*w*↑(125*n-129*d:ℕ) := by
    exact_mod_cast hprop
  push_cast [Nat.cast_sub hab,Nat.cast_sub hn.le] at hl ht
  have hnon : (0:ℝ) ≤ (n:ℝ)/d - 129/125 - ((b:ℝ)/100-a/100)*(129/125) := by
    field_simp
    linarith only [hl]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hg)
  apply le_trans _ ((mul_le_mul_of_nonneg_right hw hnon).trans h3)
  field_simp
  linarith only [ht]

theorem start_step (h : CyclicSet S)
    (ha : 4000 ≤ a) (hab : a ≤ b)
    (hw : (w:ℝ)/100000 ≤ curve S (b/100:ℝ))
    (hc : v*(a-500)^2 + 1700000*(b-a)*(a+500) ≤ w*(a-500)^2) :
    (v:ℝ)/100000 ≤ curve S (a/100:ℝ) := by
  have ha' : (4000:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have he : 500 ≤ a := by omega
  have ht : (v:ℝ)*↑(a-500:ℕ)^2 + 1700000*↑(b-a:ℕ)*((a:ℝ)+500) ≤ w*↑(a-500:ℕ)^2 := by
    exact_mod_cast hc
  push_cast [Nat.cast_sub hab,Nat.cast_sub he] at ht
  have hx : 0 < (a:ℝ)/100-5 := by linarith
  have hs := hw.trans (h.coarse (by linarith : (20:ℝ) ≤ a/100)
    (by linarith : (a:ℝ)/100 ≤ b/100))
  have h0 : (v:ℝ)/100000 + ((b:ℝ)/100-a/100)*
      (17*((a:ℝ)/100+5)/((a:ℝ)/100-5)^2) ≤ (w:ℝ)/100000 := by
    rw [← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (sq_pos_of_pos hx)]
    linarith only [ht]
  linarith only [h0,hs]

set_option maxHeartbeats 1500000 in
theorem tile_sound (h : CyclicSet S) (hb : Safe S (b,w))
    (hu : Safe S (u,p)) (hc : tile a b v w u p = true) : Safe S (a,v) := by
  simp only [tile,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨ha,hab⟩,hc⟩ := hc
  have hw : (w:ℝ)/100000 ≤ curve S (b/100:ℝ) := hb.2
  have hp : (p:ℝ)/100000 ≤ curve S (u/100:ℝ) := hu.2
  have hut : 4000 ≤ u := hu.1
  have hu' : (4000:ℝ) ≤ u := by exact_mod_cast hut
  have hu0 : (40:ℝ) ≤ u/100 := by linarith
  refine ⟨ha,?_⟩
  change (v:ℝ)/100000 ≤ curve S (a/100:ℝ)
  rcases hc with (hc|⟨⟨h1,h2⟩,h3⟩)|⟨⟨h1,h2⟩,h3⟩
  · exact start_step h ha hab hw hc
  · refine raise_step h ha hab hw ?_ h3
    have ht : (u:ℝ)/100 ≤ a/100 := by gcongr
    have hn : 2*(u:ℝ)+900 ≤ a := by exact_mod_cast h2
    refine h.moment_floor hu0 ht (by positivity) hp (by linarith) ?_
    push_cast [Nat.cast_sub h2]
    apply le_of_eq
    ring
  · refine raise_step h ha hab hw ?_ h3
    have ht : (u:ℝ)/100 ≤ a/100 := by gcongr
    have hn : (b:ℝ) ≤ 2*u := by exact_mod_cast h2
    refine h.ratio_floor hu0 ht (by linarith) (by positivity) hp ?_
    have he : 500 ≤ a := by omega
    push_cast [Nat.cast_sub he]
    have hp0 : 0 < (u:ℝ)+300 := by positivity
    apply le_of_eq
    field_simp
    ring

end Sun303516.Analytic.Backward
end
end

-- Sweep
section
/-! Each instruction records a proposed lower bound, followed by a
one-based index in the previous pass. Index zero uses the initial point.
At the next threshold, the checker evaluates only integer inequalities. -/
noncomputable section
namespace Sun303516.Analytic.Backward

def origin : Pin := (182000,5540000)
abbrev Guide := List (ℕ × ℕ)
def ahead (b : ℕ) := b*50/51
def pins : ℕ → Guide → List Pin
  | _, [] => []
  | b, (v,_)::xs => let a := ahead b; (a,v) :: pins a xs

def readPin (row : List Pin) (k : ℕ) :=
  if k = 0 then origin else row[k-1]?.getD origin

def passOK (prev : List Pin) : Pin → Guide → Bool
  | _, [] => true
  | (b,w),(v,k)::xs =>
    let a := ahead b
    let pt := readPin prev k
    tile a b v w pt.1 pt.2 && passOK prev (a,v) xs

def covers (S : Finset ℕ) (xs : List Pin) : Prop := ∀ r ∈ xs, Safe S r

variable {S : Finset ℕ} {prev : List Pin}

theorem covers.read (h : covers S prev) (h0 : Safe S origin) (k : ℕ) :
    Safe S (readPin prev k) := by
  unfold readPin
  split
  · exact h0
  · cases he : prev[k-1]? with
    | none => exact h0
    | some r => exact h r (List.mem_of_getElem? he)

theorem pass_sound (h : CyclicSet S) (h0 : Safe S origin)
    (hh : covers S prev) (xs : Guide) (q : Pin) (hs : Safe S q)
    (hc : passOK prev q xs = true) : covers S (pins q.1 xs) := by
  induction xs generalizing q with
  | nil => simp [covers,pins]
  | cons x xs ih =>
    obtain ⟨v,k⟩ := x
    obtain ⟨b,w⟩ := q
    rw [passOK,Bool.and_eq_true] at hc
    have hp := hh.read h0 k
    have hn : Safe S (ahead b,v) := tile_sound h hs hp hc.1
    intro q hq
    simp only [pins,List.mem_cons] at hq
    rcases hq with rfl|h'
    · exact hn
    · exact ih _ hn hc.2 q h'

theorem advance (h : CyclicSet S) (h0 : Safe S origin)
    (hh : covers S prev) (xs : Guide) (hc : passOK prev origin xs = true) :
    covers S (pins origin.1 xs) := pass_sound h h0 hh xs _ h0 hc

theorem impossible_pin (h : CyclicSet S) {p : Pin} (hs : Safe S p)
    (hc : 50000*(p.1+300) < 134*p.2) : False := by
  obtain ⟨t,v⟩ := p
  have ht : 4000 ≤ t := hs.1
  have ht1 : (4000:ℝ) ≤ t := by exact_mod_cast ht
  have hv : (v:ℝ)/100000 ≤ curve S (t/100:ℝ) := hs.2
  have ha := hv.trans (curve_le h.primes _)
  have hb := (h.sub (cut_subset S (t/100:ℝ))).cheap (t:=t/100) (by linarith) (cut_log S (t/100:ℝ))
  have h1 : 50000*((t:ℝ)+300) < 134*v := by
    exact_mod_cast (show 50000*(t+300)<134*v from hc)
  linarith only [ha,hb,h1]

end Sun303516.Analytic.Backward
end
end

-- VerifiedGrid
section
/-! Finite sieve comparison. The very last bound exceeds the maximum
allowed by the six small primes. The lists contain lower bounds and
references only, checked by the kernel in the following theorem. -/
noncomputable section
namespace Sun303516.Analytic.Backward

def pass1 : Guide :=
  [(5505709,0),(5471412,0),(5437103,0),(5402795,0),(5368482,0),(5334155,0),(5299829,0),(5265494,0),(5231154,0),(5196810,0),
  (5162453,0),(5128083,0),(5093715,0),(5059337,0),(5024950,0),(4990555,0),(4956152,0),(4921741,0),(4887322,0),(4852895,0),
  (4818458,0),(4784011,0),(4749553,0),(4715097,0),(4680625,0),(4646152,0),(4611659,0),(4577159,0),(4542649,0),(4508125,0),
  (4473601,0),(4439055,0),(4404500,0),(4369931,0),(4335362,0),(4300768,0),(4266162,0),(4231558,0),(4196929,0),(4162287,0),
  (4127647,0),(4092979,0),(4058295,0),(4023610,0),(3988914,0),(3954198,0),(3919474,0),(3884732,0),(3849960,0),(3815171,0),
  (3780379,0),(3745571,0),(3710733,0),(3675878,0),(3641019,0),(3606142,0),(3571261,0),(3536360,0),(3501421,0),(3466457,0),
  (3431481,0),(3396507,0),(3361483,0),(3326455,0),(3291402,0),(3256339,0),(3221242,0),(3186125,0),(3151002,0),(3115849,0),
  (3080678,0),(3045463,0),(3010217,0),(2974953,0),(2939686,0),(2904386,0),(2869066,0),(2833695,0),(2798285,0),(2762849,0),
  (2727401,0),(2691905,0),(2656374,0),(2620822,0),(2585264,0),(2549660,0),(2514023,0),(2478367,0),(2442648,0),(2406878,0),
  (2371071,0),(2335240,0),(2299400,0),(2263502,0),(2227558,0),(2191582,0),(2155588,0),(2119521,0),(2083393,0),(2047290,0),
  (2011080,0),(1974850,0),(1938615,0),(1902311,0),(1865952,0),(1829550,0),(1793120,0),(1756590,0),(1720059,0),(1683454,0),
  (1646788,0),(1610073,0),(1573324,0),(1536458,0),(1499585,0),(1462620,0),(1425574,0),(1388460,0),(1351291,0),(1314082,0),
  (1276733,0),(1239371,0),(1201893,0),(1164433,0),(1126885,0),(1089262,0),(1051577,0),(1013712,0),(975810,0),(937888,0),
  (899821,0),(861618,0),(823439,0),(785153,0),(746772,0),(708310,0),(669617,0),(630866,0),(592072,0),(553079,0),
  (514072,0),(474889,0),(435725,0),(396412,0),(356960,0),(317381,0),(277689,0),(237897,0),(198020,0),(157855,0),
  (117629,0),(77130,0),(36598,0)]

def pass2 : Guide :=
  [(5525671,82),(5511185,83),(5496536,84),(5481726,84),(5466750,85),(5451601,86),(5436280,87),(5420780,87),(5405099,88),(5389234,89),
  (5373175,89),(5356921,90),(5340472,91),(5323818,91),(5306957,92),(5289883,93),(5272590,93),(5255076,94),(5237334,95),(5219357,96),
  (5201142,96),(5182681,97),(5163966,98),(5145001,98),(5125769,99),(5106270,100),(5086488,100),(5066423,101),(5046064,102),(5025404,102),
  (5004442,103),(4983155,104),(4961545,104),(4939599,105),(4917314,106),(4894668,106),(4871658,107),(4848280,108),(4824510,108),(4800343,109),
  (4775773,109),(4750774,110),(4725338,111),(4699459,111),(4673124,112),(4646305,113),(4618997,113),(4591180,114),(4562821,115),(4533917,115),
  (4504463,116),(4474421,117),(4443768,117),(4412592,87),(4381185,88),(4349529,89),(4317630,90),(4285468,91),(4253019,92),(4220288,93),
  (4187281,94),(4154005,95),(4120401,96),(4086507,97),(4052294,98),(4017768,99),(3982897,100),(3947780,0),(3912657,0),(3877504,0),
  (3842333,0),(3807118,0),(3771872,0),(3736608,0),(3701341,0),(3666041,0),(3630721,0),(3595350,0),(3559940,0),(3524504,0),
  (3489056,0),(3453560,0),(3418029,0),(3382477,0),(3346919,0),(3311315,0),(3275678,0),(3240022,0),(3204303,0),(3168533,0),
  (3132726,0),(3096895,0),(3061055,0),(3025157,0),(2989213,0),(2953237,0),(2917243,0),(2881176,0),(2845048,0),(2808945,0),
  (2772735,0),(2736505,0),(2700270,0),(2663966,0),(2627607,0),(2591205,0),(2554775,0),(2518245,0),(2481714,0),(2445109,0),
  (2408443,0),(2371728,0),(2334979,0),(2298113,0),(2261240,0),(2224275,0),(2187229,0),(2150115,0),(2112946,0),(2075737,0),
  (2038388,0),(2001026,0),(1963548,0),(1926088,0),(1888540,0),(1850917,0),(1813232,0),(1775367,0),(1737465,0),(1699543,0),
  (1661476,0),(1623273,0),(1585094,0),(1546808,0),(1508427,0),(1469965,0),(1431272,0),(1392521,0),(1353727,0),(1314734,0),
  (1275727,0),(1236544,0),(1197380,0),(1158067,0),(1118615,0),(1079036,0),(1039344,0),(999552,0),(959675,0),(919510,0),
  (879284,0),(838785,0),(798253,0),(757467,0),(716680,0),(675663,0),(634423,0),(593233,0),(551851,0),(510287,0),
  (468553,0),(426662,0),(384628,0),(342161,0),(299568,0),(256867,0),(214077,0),(170881,0),(127622,0),(83969,0),
  (40285,0)]

def pass3 : Guide :=
  [(5528936,88),(5517769,89),(5506495,89),(5495117,90),(5483631,91),(5472033,92),(5460324,92),(5448501,93),(5436561,94),(5424503,94),
  (5412322,95),(5400016,96),(5387587,97),(5375029,97),(5362340,98),(5349517,99),(5336558,100),(5323460,100),(5310221,101),(5296837,102),
  (5283305,102),(5269622,103),(5255784,104),(5241792,104),(5227638,105),(5213324,106),(5198836,106),(5184179,107),(5169347,108),(5154333,109),
  (5139141,109),(5123757,110),(5108181,111),(5092407,111),(5076438,112),(5060256,113),(5043863,113),(5027261,114),(5010431,115),(4993373,115),
  (4976091,116),(4958562,117),(4940786,117),(4922767,118),(4904491,119),(4885946,119),(4867135,120),(4848042,121),(4828652,121),(4808968,122),
  (4788987,123),(4768693,123),(4748072,124),(4727119,125),(4705833,125),(4684199,126),(4662211,127),(4639850,127),(4617094,128),(4593936,129),
  (4570376,129),(4546411,130),(4521986,131),(4497127,131),(4471801,132),(4445999,132),(4419696,133),(4392879,134),(4365542,134),(4337652,135),
  (4309193,136),(4280127,136),(4250650,106),(4220941,107),(4191008,108),(4160819,109),(4130380,110),(4099657,111),(4068654,112),(4037375,113),
  (4005826,114),(3973967,115),(3941802,116),(3909336,117),(3876573,118),(3843468,119),(3810023,120),(3776242,121),(3742072,122),(3707513,123),
  (3672566,124),(3637241,124),(3601556,124),(3565658,0),(3529714,0),(3493738,0),(3457744,0),(3421677,0),(3385549,0),(3349446,0),
  (3313236,0),(3277006,0),(3240771,0),(3204467,0),(3168108,0),(3131706,0),(3095276,0),(3058746,0),(3022215,0),(2985610,0),
  (2948944,0),(2912229,0),(2875480,0),(2838614,0),(2801741,0),(2764776,0),(2727730,0),(2690616,0),(2653447,0),(2616238,0),
  (2578889,0),(2541527,0),(2504049,0),(2466589,0),(2429041,0),(2391418,0),(2353733,0),(2315868,0),(2277966,0),(2240044,0),
  (2201977,0),(2163774,0),(2125595,0),(2087309,0),(2048928,0),(2010466,0),(1971773,0),(1933022,0),(1894228,0),(1855235,0),
  (1816228,0),(1777045,0),(1737881,0),(1698568,0),(1659116,0),(1619537,0),(1579845,0),(1540053,0),(1500176,0),(1460011,0),
  (1419785,0),(1379286,0),(1338754,0),(1297968,0),(1257181,0),(1216164,0),(1174924,0),(1133734,0),(1092352,0),(1050788,0),
  (1009054,0),(967163,0),(925129,0),(882662,0),(840069,0),(797368,0),(754578,0),(711382,0),(668123,0),(624470,0),
  (580786,0),(536724,0),(492668,0),(448255,0),(403488,0),(358371,0),(313331,0),(267972,0),(222301,0),(176325,0),
  (130055,0),(83500,0),(36673,0)]

def pass4 : Guide :=
  [(5530547,92),(5521015,93),(5511401,93),(5501708,94),(5491932,95),(5482070,96),(5472124,96),(5462090,97),(5451968,98),(5441756,98),
  (5431451,99),(5421051,100),(5410558,101),(5399967,101),(5389278,102),(5378488,103),(5367595,103),(5356598,104),(5345496,105),(5334285,106),
  (5322964,106),(5311531,107),(5299982,108),(5288320,108),(5276537,109),(5264636,110),(5252607,111),(5240453,111),(5228171,112),(5215756,113),
  (5203210,113),(5190524,114),(5177699,115),(5164730,116),(5151620,116),(5138356,117),(5124939,118),(5111372,118),(5097642,119),(5083749,120),
  (5069695,120),(5055465,121),(5041060,122),(5026481,122),(5011723,123),(4996775,124),(4981638,124),(4966305,125),(4950765,126),(4935017,126),
  (4919065,127),(4902897,128),(4886499,128),(4869875,129),(4853024,130),(4835931,130),(4818601,131),(4801017,132),(4783162,133),(4765038,133),
  (4746643,134),(4727976,134),(4709004,135),(4689742,136),(4670169,136),(4650288,137),(4630073,138),(4609522,138),(4588636,139),(4567387,140),
  (4545773,140),(4523768,141),(4501363,142),(4478557,142),(4455347,143),(4431696,144),(4407605,144),(4383032,145),(4357966,145),(4332408,146),
  (4306345,147),(4279732,147),(4252563,148),(4224821,149),(4196534,118),(4168004,119),(4139236,120),(4110236,121),(4080963,122),(4051419,123),
  (4021609,124),(3991537,125),(3961210,126),(3930578,127),(3899645,128),(3868414,129),(3836889,130),(3805012,131),(3772784,132),(3740274,133),
  (3707351,134),(3674083,135),(3640474,136),(3606453,136),(3572035,136),(3537234,136),(3502068,136),(3466469,136),(3430540,136),(3394211,136),
  (3357545,0),(3320830,0),(3284081,0),(3247215,0),(3210342,0),(3173377,0),(3136331,0),(3099217,0),(3062048,0),(3024839,0),
  (2987490,0),(2950128,0),(2912650,0),(2875190,0),(2837642,0),(2800019,0),(2762334,0),(2724469,0),(2686567,0),(2648645,0),
  (2610578,0),(2572375,0),(2534196,0),(2495910,0),(2457529,0),(2419067,0),(2380374,0),(2341623,0),(2302829,0),(2263836,0),
  (2224829,0),(2185646,0),(2146482,0),(2107169,0),(2067717,0),(2028138,0),(1988446,0),(1948654,0),(1908777,0),(1868612,0),
  (1828386,0),(1787887,0),(1747355,0),(1706569,0),(1665782,0),(1624765,0),(1583525,0),(1542335,0),(1500953,0),(1459389,0),
  (1417655,0),(1375764,0),(1333730,0),(1291263,0),(1248670,0),(1205969,0),(1163179,0),(1119983,0),(1076724,0),(1033071,0),
  (989387,0),(945325,0),(901269,0),(856856,0),(812089,0),(766972,0),(721932,0),(676573,0),(630902,0),(584926,0),
  (538656,0),(492101,0),(445274,0),(398187,0),(350856,0),(302760,0),(254425,0),(205870,0),(157116,0),(107587,0),
  (57875,0),(8005,0)]

def pass5 : Guide :=
  [(5531440,98),(5522820,98),(5514137,99),(5505393,99),(5496586,100),(5487712,101),(5478773,101),(5469766,102),(5460690,102),(5451545,103),
  (5442326,103),(5433032,104),(5423665,105),(5414221,105),(5404698,106),(5395095,106),(5385410,107),(5375642,108),(5365788,108),(5355847,109),
  (5345816,109),(5335694,110),(5325478,111),(5315170,111),(5304763,112),(5294260,113),(5283653,113),(5272945,114),(5262133,115),(5251213,116),
  (5240188,116),(5229049,117),(5217798,118),(5206431,118),(5194951,119),(5183347,120),(5171621,121),(5159775,121),(5147798,122),(5135691,123),
  (5123456,123),(5111081,124),(5098567,125),(5085915,125),(5073121,126),(5060177,127),(5047085,128),(5033838,128),(5020427,129),(5006853,130),
  (4993119,130),(4979217,131),(4965135,132),(4950876,132),(4936442,133),(4921821,134),(4907015,134),(4892013,135),(4876802,136),(4861382,136),
  (4845755,137),(4829921,138),(4813851,138),(4797562,139),(4781036,140),(4764274,140),(4747260,141),(4729992,142),(4712471,142),(4694678,143),
  (4676611,144),(4658249,144),(4639591,145),(4620633,146),(4601376,146),(4581795,147),(4561885,148),(4541622,148),(4520999,149),(4500010,149),
  (4478658,150),(4456906,151),(4434747,151),(4412181,152),(4389199,153),(4365763,153),(4341867,154),(4317499,155),(4292619,155),(4267213,156),
  (4241266,156),(4214778,157),(4187733,158),(4160145,127),(4132321,128),(4104266,129),(4075985,130),(4047429,131),(4018601,132),(3989564,133),
  (3960204,134),(3930585,135),(3900713,136),(3870527,137),(3840030,138),(3809223,139),(3778111,140),(3746622,141),(3714832,142),(3682667,143),
  (3650125,144),(3617208,145),(3583917,145),(3550178,145),(3516096,145),(3481593,145),(3446683,145),(3411381,145),(3375703,145),(3339668,145),
  (3303183,145),(3266377,145),(3229153,145),(3191693,0),(3154145,0),(3116522,0),(3078837,0),(3040972,0),(3003070,0),(2965148,0),
  (2927081,0),(2888878,0),(2850699,0),(2812413,0),(2774032,0),(2735570,0),(2696877,0),(2658126,0),(2619332,0),(2580339,0),
  (2541332,0),(2502149,0),(2462985,0),(2423672,0),(2384220,0),(2344641,0),(2304949,0),(2265157,0),(2225280,0),(2185115,0),
  (2144889,0),(2104390,0),(2063858,0),(2023072,0),(1982285,0),(1941268,0),(1900028,0),(1858838,0),(1817456,0),(1775892,0),
  (1734158,0),(1692267,0),(1650233,0),(1607766,0),(1565173,0),(1522472,0),(1479682,0),(1436486,0),(1393227,0),(1349574,0),
  (1305890,0),(1261828,0),(1217772,0),(1173359,0),(1128592,0),(1083475,0),(1038435,0),(993076,0),(947405,0),(901429,0),
  (855159,0),(808604,0),(761777,0),(714690,0),(667359,0),(619263,0),(570928,0),(522373,0),(473619,0),(424090,0),
  (374378,0),(324508,0)]

def pass6 : Guide :=
  [(5531968,101),(5523887,102),(5515753,103),(5507569,103),(5499332,104),(5491039,104),(5482693,105),(5474291,106),(5465832,106),(5457315,107),
  (5448737,107),(5440098,108),(5431399,109),(5422637,109),(5413810,110),(5404917,110),(5395958,111),(5386930,111),(5377833,112),(5368665,113),
  (5359424,113),(5350108,114),(5340716,115),(5331249,115),(5321702,116),(5312076,116),(5302364,117),(5292568,117),(5282686,118),(5272715,119),
  (5262656,119),(5252502,120),(5242254,121),(5231909,121),(5221468,122),(5210922,122),(5200272,123),(5189520,123),(5178656,124),(5167682,125),
  (5156600,126),(5145398,126),(5134078,127),(5122642,128),(5111085,128),(5099402,129),(5087594,130),(5075654,130),(5063576,131),(5051362,132),
  (5039013,133),(5026522,133),(5013881,134),(5001091,135),(4988154,135),(4975062,136),(4961816,137),(4948406,137),(4934823,138),(4921066,139),
  (4907136,139),(4893037,140),(4878741,141),(4864263,141),(4849591,142),(4834725,143),(4819650,143),(4804368,144),(4788879,145),(4773166,145),
  (4757231,146),(4741054,147),(4724634,147),(4707973,148),(4691069,149),(4673901,149),(4656471,150),(4638752,151),(4620743,151),(4602443,152),
  (4583849,153),(4564934,153),(4545696,154),(4526130,155),(4506238,155),(4485985,156),(4465363,156),(4444376,157),(4422980,158),(4401169,158),
  (4378940,159),(4356282,160),(4333194,160),(4309628,161),(4285569,162),(4261017,162),(4235960,163),(4210335,163),(4184137,164),(4157400,165),
  (4130253,134),(4102891,135),(4075322,136),(4047491,137),(4019402,138),(3991059,139),(3962467,140),(3933561,141),(3904414,142),(3874959,143),
  (3845198,144),(3815134,145),(3784770,146),(3754026,147),(3722986,148),(3691566,149),(3659765,150),(3627582,151),(3595016,152),(3562076,152),
  (3528674,152),(3494926,152),(3460741,152),(3426247,152),(3391348,152),(3356060,152),(3320401,152),(3284259,152),(3247777,152),(3210979,152),
  (3173746,152),(3136093,152),(3098187,152),(3059903,152),(3021522,0),(2983060,0),(2944367,0),(2905616,0),(2866822,0),(2827829,0),
  (2788822,0),(2749639,0),(2710475,0),(2671162,0),(2631710,0),(2592131,0),(2552439,0),(2512647,0),(2472770,0),(2432605,0),
  (2392379,0),(2351880,0),(2311348,0),(2270562,0),(2229775,0),(2188758,0),(2147518,0),(2106328,0),(2064946,0),(2023382,0),
  (1981648,0),(1939757,0),(1897723,0),(1855256,0),(1812663,0),(1769962,0),(1727172,0),(1683976,0),(1640717,0),(1597064,0),
  (1553380,0),(1509318,0),(1465262,0),(1420849,0),(1376082,0),(1330965,0),(1285925,0),(1240566,0),(1194895,0),(1148919,0),
  (1102649,0),(1056094,0),(1009267,0),(962180,0),(914849,0),(866753,0),(818418,0),(769863,0),(721109,0),(671580,0),
  (621868,0),(571998,0)]

def pass7 : Guide :=
  [(5532312,104),(5524580,105),(5516801,105),(5508978,106),(5501109,107),(5493191,107),(5485227,108),(5477213,108),(5469150,109),(5461037,110),
  (5452870,110),(5444649,111),(5436377,112),(5428050,112),(5419667,113),(5411226,113),(5402728,114),(5394171,115),(5385554,115),(5376875,116),
  (5368133,116),(5359327,117),(5350455,118),(5341519,118),(5332514,119),(5323441,119),(5314295,120),(5305077,121),(5295785,121),(5286416,122),
  (5276973,122),(5267448,123),(5257842,123),(5248154,124),(5238384,125),(5228524,125),(5218576,126),(5208541,126),(5198411,127),(5188186,128),
  (5177869,128),(5167449,129),(5156926,129),(5146304,130),(5135577,131),(5124739,131),(5113793,132),(5102731,132),(5091548,133),(5080245,134),
  (5068823,134),(5057277,135),(5045599,136),(5033790,136),(5021853,137),(5009779,138),(4997570,138),(4985219,139),(4972715,140),(4960059,141),
  (4947253,141),(4934300,142),(4921174,142),(4907891,143),(4894439,144),(4880819,145),(4867018,145),(4853038,146),(4838878,147),(4824525,147),
  (4809980,148),(4795226,149),(4780264,149),(4765094,150),(4749715,151),(4734111,151),(4718281,152),(4702203,153),(4685878,153),(4669304,154),
  (4652479,154),(4635382,155),(4618010,156),(4600360,156),(4582434,157),(4564202,158),(4545660,158),(4526809,159),(4507613,160),(4488068,160),
  (4468172,161),(4447917,162),(4427304,162),(4406290,163),(4384866,163),(4363033,164),(4340780,165),(4318057,165),(4294859,166),(4271219,167),
  (4247037,167),(4222350,168),(4197144,168),(4171364,169),(4144989,170),(4118287,139),(4091369,140),(4064176,141),(4036776,142),(4009108,143),
  (3981175,144),(3952980,145),(3924528,146),(3895745,147),(3866712,148),(3837352,149),(3807666,150),(3777654,151),(3747318,152),(3716661,153),
  (3685588,154),(3654195,155),(3622382,156),(3590252,157),(3557710,157),(3524769,157),(3491443,157),(3457626,157),(3423451,157),(3388937,157),
  (3353972,157),(3318568,157),(3282879,157),(3246787,157),(3210308,157),(3173460,157),(3136103,157),(3098411,157),(3060407,157),(3021942,157),
  (2983210,157),(2944055,157),(2904891,0),(2865578,0),(2826126,0),(2786547,0),(2746855,0),(2707063,0),(2667186,0),(2627021,0),
  (2586795,0),(2546296,0),(2505764,0),(2464978,0),(2424191,0),(2383174,0),(2341934,0),(2300744,0),(2259362,0),(2217798,0),
  (2176064,0),(2134173,0),(2092139,0),(2049672,0),(2007079,0),(1964378,0),(1921588,0),(1878392,0),(1835133,0),(1791480,0),
  (1747796,0),(1703734,0),(1659678,0),(1615265,0),(1570498,0),(1525381,0),(1480341,0),(1434982,0),(1389311,0),(1343335,0),
  (1297065,0),(1250510,0),(1203683,0),(1156596,0),(1109265,0),(1061169,0),(1012834,0),(964279,0),(915525,0),(865996,0),
  (816284,0),(766414,0)]

def pass8 : Guide :=
  [(5532546,106),(5525052,107),(5517516,107),(5509940,108),(5502322,109),(5494660,110),(5486955,110),(5479206,111),(5471411,111),(5463571,112),
  (5455683,112),(5447746,113),(5439763,114),(5431730,114),(5423646,115),(5415511,116),(5407324,116),(5399084,117),(5390790,118),(5382441,118),
  (5374035,119),(5365571,119),(5357048,120),(5348468,120),(5339826,121),(5331124,122),(5322356,122),(5313524,123),(5304625,123),(5295659,124),
  (5286626,124),(5277520,125),(5268343,126),(5259091,126),(5249768,127),(5240364,127),(5230882,128),(5221323,129),(5211679,129),(5201951,130),
  (5192141,130),(5182240,131),(5172249,132),(5162170,132),(5151998,133),(5141728,133),(5131362,134),(5120894,135),(5110319,135),(5099638,136),
  (5088853,136),(5077958,137),(5066945,138),(5055816,138),(5044572,139),(5033206,139),(5021720,140),(5010105,141),(4998352,141),(4986463,142),
  (4974438,143),(4962280,143),(4949967,144),(4937512,145),(4924905,145),(4912147,146),(4899226,147),(4886143,147),(4872901,148),(4859485,149),
  (4845896,149),(4832121,150),(4818158,151),(4804009,151),(4789676,152),(4775141,153),(4760404,153),(4745448,154),(4730270,155),(4714871,155),
  (4699251,156),(4683387,157),(4667280,157),(4650929,158),(4634331,159),(4617464,159),(4600325,160),(4582910,160),(4565194,161),(4547170,162),
  (4528835,162),(4510189,163),(4491228,164),(4471915,164),(4452248,165),(4432218,166),(4411826,166),(4391025,167),(4369805,167),(4348210,168),
  (4326140,169),(4303633,169),(4280686,170),(4257235,171),(4233275,171),(4208793,172),(4183774,172),(4158154,173),(4131975,142),(4105553,143),
  (4078891,144),(4051994,145),(4024867,146),(3997441,147),(3969793,148),(3941852,149),(3913618,150),(3885094,151),(3856283,152),(3827187,153),
  (3797719,154),(3767971,155),(3737850,156),(3707456,157),(3676691,158),(3645555,159),(3614047,160),(3582052,161),(3549691,161),(3516982,161),
  (3483817,161),(3450205,161),(3416292,161),(3381964,161),(3347236,161),(3312123,161),(3276490,161),(3240501,161),(3204177,161),(3167374,161),
  (3130275,161),(3092730,161),(3054936,161),(3016736,161),(2978148,161),(2939191,161),(2899887,161),(2860260,161),(2820383,0),(2780218,0),
  (2739992,0),(2699493,0),(2658961,0),(2618175,0),(2577388,0),(2536371,0),(2495131,0),(2453941,0),(2412559,0),(2370995,0),
  (2329261,0),(2287370,0),(2245336,0),(2202869,0),(2160276,0),(2117575,0),(2074785,0),(2031589,0),(1988330,0),(1944677,0),
  (1900993,0),(1856931,0),(1812875,0),(1768462,0),(1723695,0),(1678578,0),(1633538,0),(1588179,0),(1542508,0),(1496532,0),
  (1450262,0),(1403707,0),(1356880,0),(1309793,0),(1262462,0),(1214366,0),(1166031,0),(1117476,0),(1068722,0),(1019193,0),
  (969481,0),(919611,0)]

def pass9 : Guide :=
  [(5532713,108),(5525388,108),(5518024,109),(5510623,110),(5503182,110),(5495700,111),(5488179,112),(5480616,112),(5473011,113),(5465364,113),
  (5457672,114),(5449935,115),(5442155,115),(5434329,116),(5426456,117),(5418535,117),(5410566,118),(5402548,119),(5394480,119),(5386361,120),
  (5378190,120),(5369966,121),(5361687,122),(5353356,122),(5344968,123),(5336524,123),(5328019,124),(5319456,125),(5310832,125),(5302145,126),
  (5293397,126),(5284582,127),(5275702,128),(5266754,128),(5257740,129),(5248652,129),(5239493,130),(5230264,130),(5220957,131),(5211573,132),
  (5202115,132),(5192573,133),(5182948,133),(5173243,134),(5163454,135),(5153576,135),(5143610,136),(5133551,136),(5123395,137),(5113142,138),
  (5102795,138),(5092347,139),(5081792,139),(5071132,140),(5060367,140),(5049493,141),(5038509,142),(5027409,142),(5016184,143),(5004834,143),
  (4993362,144),(4981769,145),(4970034,145),(4958171,146),(4946167,146),(4934026,147),(4921735,148),(4909295,148),(4896708,149),(4883961,150),
  (4871055,150),(4857977,151),(4844727,152),(4831306,152),(4817716,153),(4803941,154),(4789981,154),(4775819,155),(4761454,156),(4746887,156),
  (4732119,157),(4717128,158),(4701914,158),(4686478,159),(4670818,160),(4654912,160),(4638758,161),(4622354,162),(4605675,162),(4588717,163),
  (4571476,164),(4553954,164),(4536148,165),(4518022,165),(4499576,166),(4480804,167),(4461704,167),(4442236,168),(4422391,169),(4402208,169),
  (4381599,170),(4360595,170),(4339200,171),(4317355,172),(4295051,172),(4272284,173),(4249039,174),(4225256,174),(4200979,175),(4176131,175),
  (4150709,176),(4124738,145),(4098561,146),(4072110,147),(4045457,148),(4018532,149),(3991338,150),(3963877,151),(3936153,152),(3908169,153),
  (3879842,154),(3851261,155),(3822338,156),(3793170,157),(3763664,158),(3733820,159),(3703640,160),(3673014,161),(3642049,162),(3610747,163),
  (3578990,164),(3546785,164),(3514271,164),(3481337,164),(3447997,164),(3414264,164),(3380008,164),(3345384,164),(3310412,164),(3274952,164),
  (3239180,164),(3202949,164),(3166449,164),(3129527,164),(3092198,164),(3054480,164),(3016393,164),(2977958,164),(2939199,164),(2899922,164),
  (2860361,164),(2820314,164),(2780032,164),(2739303,164),(2698516,0),(2657499,0),(2616259,0),(2575069,0),(2533687,0),(2492123,0),
  (2450389,0),(2408498,0),(2366464,0),(2323997,0),(2281404,0),(2238703,0),(2195913,0),(2152717,0),(2109458,0),(2065805,0),
  (2022121,0),(1978059,0),(1934003,0),(1889590,0),(1844823,0),(1799706,0),(1754666,0),(1709307,0),(1663636,0),(1617660,0),
  (1571390,0),(1524835,0),(1478008,0),(1430921,0),(1383590,0),(1335494,0),(1287159,0),(1238604,0),(1189850,0),(1140321,0),
  (1090609,0),(1040739,0)]

def pass10 : Guide :=
  [(5532833,110),(5525630,110),(5518390,110),(5511115,111),(5503803,111),(5496452,112),(5489064,113),(5481637,114),(5474170,114),(5466663,115),
  (5459114,116),(5451522,116),(5443889,117),(5436213,118),(5428492,118),(5420727,119),(5412916,119),(5405059,120),(5397155,121),(5389203,121),
  (5381202,122),(5373150,122),(5365047,123),(5356895,124),(5348689,124),(5340431,125),(5332116,125),(5323746,126),(5315319,127),(5306833,127),
  (5298290,128),(5289684,128),(5281017,129),(5272286,129),(5263494,130),(5254633,131),(5245705,131),(5236712,132),(5227645,132),(5218507,133),
  (5209300,134),(5200014,134),(5190652,135),(5181215,135),(5171699,136),(5162099,136),(5152418,137),(5142651,138),(5132793,138),(5122845,139),
  (5112809,139),(5102680,140),(5092451,141),(5082124,141),(5071701,142),(5061175,142),(5050548,143),(5039812,143),(5028960,144),(5017993,145),
  (5006912,145),(4995720,146),(4984396,147),(4972953,147),(4961381,148),(4949681,148),(4937843,149),(4925867,150),(4913755,150),(4901495,151),
  (4889087,151),(4876519,152),(4863790,153),(4850902,153),(4837856,154),(4824636,155),(4811244,155),(4797663,156),(4783891,156),(4769931,157),
  (4755783,158),(4741426,158),(4726862,159),(4712091,160),(4697111,160),(4681903,161),(4666464,162),(4650793,162),(4634866,163),(4618679,164),
  (4602230,164),(4585520,165),(4568546,166),(4551277,166),(4533711,167),(4515843,168),(4497673,168),(4479162,169),(4460302,169),(4441133,170),
  (4421570,171),(4401645,171),(4381360,172),(4360660,173),(4339540,173),(4317994,174),(4296009,175),(4273532,175),(4250602,176),(4227154,176),
  (4203180,177),(4178660,178),(4153589,178),(4127882,179),(4101934,148),(4075739,149),(4049299,150),(4022614,151),(3995687,152),(3968520,153),
  (3941031,154),(3913305,155),(3885259,156),(3856986,157),(3828398,158),(3799496,159),(3770281,160),(3740650,161),(3710705,162),(3680450,163),
  (3649772,164),(3618666,165),(3587251,166),(3555415,166),(3523170,166),(3490529,166),(3457364,166),(3423826,166),(3389933,166),(3355548,166),
  (3320840,166),(3285667,166),(3250212,166),(3214325,166),(3178021,166),(3141316,166),(3104227,166),(3066775,166),(3028982,166),(2990657,166),
  (2952028,166),(2912897,166),(2873507,166),(2833650,166),(2793587,166),(2753101,166),(2712209,166),(2671200,166),(2629842,166),(2588278,0),
  (2546544,0),(2504653,0),(2462619,0),(2420152,0),(2377559,0),(2334858,0),(2292068,0),(2248872,0),(2205613,0),(2161960,0),
  (2118276,0),(2074214,0),(2030158,0),(1985745,0),(1940978,0),(1895861,0),(1850821,0),(1805462,0),(1759791,0),(1713815,0),
  (1667545,0),(1620990,0),(1574163,0),(1527076,0),(1479745,0),(1431649,0),(1383314,0),(1334759,0),(1286005,0),(1236476,0),
  (1186764,0),(1136894,0)]

def pass11 : Guide :=
  [(5532921,111),(5525808,111),(5518660,112),(5511479,112),(5504263,113),(5497009,113),(5489719,114),(5482392,115),(5475027,115),(5467624,116),
  (5460180,117),(5452695,117),(5445171,118),(5437605,118),(5429997,119),(5422346,120),(5414651,120),(5406912,121),(5399128,121),(5391298,122),
  (5383422,123),(5375497,123),(5367524,124),(5359504,125),(5351432,125),(5343311,126),(5335135,126),(5326907,127),(5318625,128),(5310286,128),
  (5301894,129),(5293441,129),(5284930,130),(5276359,131),(5267730,131),(5259035,132),(5250276,132),(5241456,133),(5232566,133),(5223608,134),
  (5214585,135),(5205487,135),(5196316,136),(5187074,136),(5177758,137),(5168363,138),(5158891,138),(5149337,139),(5139696,139),(5129971,140),
  (5120162,140),(5110265,141),(5100274,142),(5090190,142),(5080015,143),(5069743,143),(5059376,144),(5048906,145),(5038327,145),(5027639,146),
  (5016843,146),(5005943,147),(4994918,148),(4983781,148),(4972522,149),(4961142,149),(4949632,150),(4937992,151),(4926225,151),(4914318,152),
  (4902272,152),(4890076,153),(4877729,154),(4865232,154),(4852587,155),(4839778,155),(4826808,156),(4813658,157),(4800329,157),(4786822,158),
  (4773136,159),(4759254,159),(4745175,160),(4730898,160),(4716426,161),(4701737,162),(4686828,162),(4671702,163),(4656333,164),(4640718,164),
  (4624857,165),(4608748,166),(4592391,166),(4575757,167),(4558841,168),(4541642,168),(4524159,169),(4506353,170),(4488223,170),(4469801,171),
  (4451006,171),(4431876,172),(4412405,173),(4392546,173),(4372295,174),(4351641,175),(4330583,175),(4309061,176),(4287115,176),(4264690,177),
  (4241769,178),(4218344,178),(4194406,179),(4169869,180),(4144796,180),(4119113,149),(4093203,150),(4067068,151),(4040710,152),(4014132,153),
  (3987254,154),(3960160,155),(3932766,156),(3905162,157),(3877261,158),(3849063,159),(3820570,160),(3791680,161),(3762495,162),(3733019,163),
  (3703143,164),(3672862,165),(3642293,166),(3611319,167),(3579936,168),(3548156,168),(3515853,167),(3483174,168),(3450135,167),(3416603,168),
  (3382743,168),(3348414,168),(3313794,168),(3278737,168),(3243256,168),(3207366,168),(3171084,168),(3134429,168),(3097421,168),(3059874,168),
  (3022009,168),(2983631,168),(2944977,167),(2905843,168),(2866484,167),(2826686,168),(2786465,167),(2746105,168),(2705375,168),(2664298,168),
  (2622898,167),(2581202,167),(2539239,168),(2496772,0),(2454179,0),(2411478,0),(2368688,0),(2325492,0),(2282233,0),(2238580,0),
  (2194896,0),(2150834,0),(2106778,0),(2062365,0),(2017598,0),(1972481,0),(1927441,0),(1882082,0),(1836411,0),(1790435,0),
  (1744165,0),(1697610,0),(1650783,0),(1603696,0),(1556365,0),(1508269,0),(1459934,0),(1411379,0),(1362625,0),(1313096,0),
  (1263384,0),(1213514,0)]

def pass12 : Guide :=
  [(5532987,112),(5525942,113),(5518863,113),(5511752,114),(5504607,114),(5497426,115),(5490211,115),(5482959,115),(5475670,116),(5468344,116),
  (5460979,117),(5453574,118),(5446132,119),(5438649,119),(5431125,120),(5423560,121),(5415953,121),(5408303,122),(5400609,122),(5392871,123),
  (5385088,124),(5377259,124),(5369382,125),(5361460,125),(5353489,126),(5345470,127),(5337398,127),(5329276,128),(5321102,129),(5312874,129),
  (5304594,130),(5296256,130),(5287862,131),(5279410,131),(5270902,132),(5262331,133),(5253699,133),(5245008,134),(5236249,134),(5227426,135),
  (5218539,135),(5209581,136),(5200553,137),(5191457,137),(5182290,138),(5173047,138),(5163730,139),(5154334,139),(5144856,140),(5135296,141),
  (5125656,141),(5115932,142),(5106117,142),(5096214,143),(5086224,144),(5076141,144),(5065967,145),(5055695,145),(5045318,146),(5034836,147),
  (5024252,147),(5013568,148),(5002764,148),(4991854,149),(4980827,150),(4969685,150),(4958419,151),(4947029,151),(4935517,152),(4923871,152),
  (4912094,153),(4900173,154),(4888107,154),(4875900,155),(4863551,156),(4851047,156),(4838388,157),(4825558,157),(4812559,158),(4799389,159),
  (4786050,159),(4772524,160),(4758809,160),(4744908,161),(4730820,162),(4716523,162),(4702018,163),(4687304,164),(4672357,164),(4657176,165),
  (4641758,166),(4626104,166),(4610214,167),(4594056,167),(4577632,168),(4560938,169),(4543971,169),(4526699,170),(4509116,171),(4491255,171),
  (4473042,172),(4454506,173),(4435648,173),(4416422,174),(4396819,174),(4376839,175),(4356473,176),(4335665,176),(4314460,177),(4292795,178),
  (4270664,178),(4248056,179),(4224956,179),(4201300,180),(4177132,181),(4152373,181),(4127009,182),(4101269,151),(4075321,152),(4049167,153),
  (4022730,154),(3996091,155),(3969169,156),(3942054,157),(3914660,158),(3886987,159),(3859036,160),(3830707,161),(3802098,162),(3773213,163),
  (3743944,164),(3714288,165),(3684360,166),(3654045,167),(3623340,168),(3592244,169),(3560627,169),(3528632,169),(3496275,169),(3463425,169),
  (3430243,169),(3396590,169),(3362641,169),(3328251,169),(3293433,169),(3258202,169),(3222573,169),(3186564,169),(3150194,169),(3113280,169),
  (3076039,169),(3038277,169),(3000229,169),(2961692,169),(2922916,169),(2883690,169),(2844029,169),(2804212,169),(2764011,169),(2723447,169),
  (2682544,169),(2641328,169),(2599826,169),(2557758,169),(2515449,169),(2472932,169),(2430244,169),(2387079,169),(2343820,0),(2300167,0),
  (2256483,0),(2212421,0),(2168365,0),(2123952,0),(2079185,0),(2034068,0),(1989028,0),(1943669,0),(1897998,0),(1852022,0),
  (1805752,0),(1759197,0),(1712370,0),(1665283,0),(1617952,0),(1569856,0),(1521521,0),(1472966,0),(1424212,0),(1374683,0),
  (1324971,0),(1275101,0)]

def pass13 : Guide :=
  [(5533037,113),(5526043,113),(5519016,114),(5511958,114),(5504867,115),(5497741,115),(5490582,116),(5483387,116),(5476157,117),(5468891,117),
  (5461586,118),(5454242,118),(5446862,119),(5439443,120),(5431984,121),(5424484,121),(5416943,122),(5409360,122),(5401735,123),(5394067,123),
  (5386355,124),(5378598,125),(5370795,125),(5362948,126),(5355053,127),(5347112,127),(5339120,128),(5331079,129),(5322987,129),(5314843,130),
  (5306648,130),(5298397,131),(5290092,132),(5281730,132),(5273314,133),(5264837,133),(5256301,134),(5247707,134),(5239048,135),(5230326,135),
  (5221544,136),(5212692,137),(5203772,137),(5194787,138),(5185732,138),(5176604,139),(5167405,140),(5158130,140),(5148774,141),(5139339,141),
  (5129828,142),(5120235,143),(5110554,143),(5100787,144),(5090937,144),(5080997,145),(5070968,145),(5060845,146),(5050620,147),(5040295,147),
  (5029871,148),(5019350,148),(5008714,149),(4997975,150),(4987124,150),(4976162,151),(4965079,151),(4953878,152),(4942559,153),(4931112,153),
  (4919538,154),(4907824,154),(4895972,155),(4883982,156),(4871857,156),(4859582,157),(4847158,157),(4834571,158),(4821819,159),(4808904,159),
  (4795826,160),(4782567,160),(4769129,161),(4755510,162),(4741712,162),(4727714,163),(4713515,164),(4699116,164),(4684493,165),(4669643,165),
  (4654568,166),(4639265,167),(4623734,167),(4607947,168),(4591900,169),(4575594,169),(4559027,170),(4542163,171),(4525002,171),(4507574,172),
  (4489804,172),(4471727,173),(4453339,174),(4434597,174),(4415497,175),(4396029,176),(4376194,176),(4355935,177),(4335292,177),(4314213,178),
  (4292684,179),(4270698,179),(4248248,180),(4225256,181),(4201780,181),(4177739,182),(4153115,182),(4127898,183),(4102252,152),(4076411,153),
  (4050299,154),(4023997,155),(3997424,156),(3970670,157),(3943650,158),(3916364,159),(3888815,160),(3860904,161),(3832728,162),(3804290,163),
  (3775486,164),(3746311,165),(3716877,166),(3687071,167),(3656891,168),(3626334,169),(3595266,170),(3563819,170),(3532009,170),(3499706,170),
  (3467068,170),(3433959,170),(3400550,170),(3366699,170),(3332417,170),(3297718,170),(3262617,170),(3227132,170),(3191281,170),(3154882,170),
  (3118149,170),(3080892,170),(3043339,170),(3005291,170),(2966995,170),(2928241,170),(2889043,170),(2849676,170),(2809915,170),(2769781,170),
  (2729296,170),(2688484,170),(2647372,170),(2605682,170),(2563735,170),(2521564,170),(2479204,170),(2436351,170),(2393369,170),(2349940,170),
  (2306439,171),(2262512,172),(2218546,173),(2174169,174),(2129402,0),(2084285,0),(2039245,0),(1993886,0),(1948215,0),(1902239,0),
  (1855969,0),(1809414,0),(1762587,0),(1715500,0),(1668169,0),(1620073,0),(1571738,0),(1523183,0),(1474429,0),(1424900,0),
  (1375188,0),(1325318,0)]

def pass14 : Guide :=
  [(5533075,113),(5526120,114),(5519133,114),(5512116,115),(5505067,115),(5497984,116),(5490868,116),(5483718,117),(5476533,117),(5469313,118),
  (5462055,118),(5454759,119),(5447427,119),(5440056,120),(5432646,121),(5425197,122),(5417708,122),(5410178,123),(5402606,123),(5394992,124),
  (5387335,125),(5379634,125),(5371888,126),(5364099,126),(5356263,127),(5348382,128),(5340450,128),(5332471,129),(5324442,129),(5316362,130),
  (5308233,131),(5300049,131),(5291812,132),(5283520,133),(5275175,133),(5266770,134),(5258307,134),(5249789,135),(5241207,136),(5232564,136),
  (5223861,137),(5215090,137),(5206254,138),(5197353,138),(5188385,139),(5179345,139),(5170236,140),(5161053,141),(5151791,141),(5142453,142),
  (5133040,142),(5123548,143),(5113970,144),(5104308,144),(5094565,145),(5084734,145),(5074818,146),(5064810,147),(5054703,147),(5044498,148),
  (5034197,148),(5023802,149),(5013294,149),(5002687,150),(4991970,151),(4981146,151),(4970205,152),(4959147,152),(4947976,153),(4936680,154),
  (4925261,154),(4913707,155),(4902017,155),(4890195,156),(4878241,157),(4866142,157),(4853899,158),(4841495,158),(4828933,159),(4816213,160),
  (4803335,160),(4790282,161),(4777054,162),(4763652,162),(4750076,163),(4736306,163),(4722343,164),(4708185,165),(4693810,165),(4679217,166),
  (4664403,166),(4649370,167),(4634117,168),(4618615,168),(4602864,169),(4586861,170),(4570606,170),(4554065,171),(4537232,171),(4520144,172),
  (4502726,173),(4485008,173),(4466992,174),(4448631,175),(4429923,175),(4410863,176),(4391442,177),(4371614,177),(4351417,178),(4330793,178),
  (4309739,179),(4288241,180),(4266294,180),(4243829,181),(4220889,181),(4197410,182),(4173370,183),(4148753,183),(4123550,184),(4097944,153),
  (4072075,154),(4046025,155),(4019714,156),(3993231,157),(3966492,158),(3939498,159),(3912251,160),(3884654,161),(3856803,162),(3828702,163),
  (3800248,164),(3771436,165),(3742378,166),(3712962,167),(3683186,168),(3653049,169),(3622417,170),(3591414,171),(3560047,171),(3528188,171),
  (3495992,171),(3463325,171),(3430355,171),(3396942,171),(3363097,171),(3328833,171),(3294164,171),(3259107,171),(3223681,171),(3187705,171),
  (3151390,171),(3114547,171),(3077403,171),(3039759,171),(3001860,171),(2963497,171),(2924684,171),(2885693,171),(2846300,171),(2806525,171),
  (2766390,171),(2725918,171),(2685136,171),(2643767,171),(2602129,171),(2560254,171),(2518177,171),(2475595,171),(2432869,171),(2389682,171),
  (2346418,171),(2302734,172),(2259015,173),(2214890,174),(2170358,175),(2125418,176),(2080502,177),(2035202,178),(1989531,0),(1943555,0),
  (1897285,0),(1850730,0),(1803903,0),(1756816,0),(1709485,0),(1661389,0),(1613054,0),(1564499,0),(1515745,0),(1466216,0),
  (1416504,0),(1366634,0)]

def pass15 : Guide :=
  [(5533106,114),(5526182,114),(5519226,115),(5512241,115),(5505225,116),(5498175,116),(5491094,117),(5483978,117),(5476829,118),(5469645,118),
  (5462424,119),(5455165,119),(5447871,120),(5440539,120),(5433168,121),(5425759,122),(5418310,122),(5410821,123),(5403291,124),(5395719,124),
  (5388105,125),(5380448,126),(5372746,126),(5365003,127),(5357213,127),(5349379,128),(5341496,129),(5333565,129),(5325586,130),(5317556,130),
  (5309478,131),(5301346,132),(5293162,132),(5284924,133),(5276634,133),(5268285,134),(5259880,135),(5251420,135),(5242898,136),(5234315,136),
  (5225675,137),(5216968,138),(5208196,138),(5199362,139),(5190461,139),(5181491,140),(5172452,140),(5163341,141),(5154153,142),(5144890,142),
  (5135554,143),(5126139,143),(5116641,144),(5107061,145),(5097402,145),(5087657,146),(5077828,146),(5067910,147),(5057894,147),(5047783,148),
  (5037578,149),(5027281,149),(5016874,150),(5006369,151),(4995757,151),(4985040,152),(4974209,152),(4963265,153),(4952209,153),(4941032,154),
  (4929734,155),(4918304,155),(4906742,156),(4895049,156),(4883229,157),(4871267,158),(4859164,158),(4846906,159),(4834491,159),(4821923,160),
  (4809201,161),(4796308,161),(4783245,162),(4770011,163),(4756608,163),(4743016,164),(4729234,164),(4715265,165),(4701083,166),(4686688,166),
  (4672080,167),(4657256,167),(4642220,168),(4626942,169),(4611419,169),(4595653,170),(4579640,171),(4563349,171),(4546777,172),(4529953,173),
  (4512810,173),(4495377,174),(4477651,174),(4459594,175),(4441197,176),(4422458,176),(4403373,177),(4383886,177),(4364044,178),(4343788,179),
  (4323110,179),(4302005,180),(4280459,181),(4258411,181),(4235907,182),(4212871,182),(4189296,183),(4165160,184),(4140453,184),(4115161,185),
  (4089479,154),(4063622,155),(4037512,156),(4011236,157),(3984712,158),(3957941,159),(3930925,160),(3903568,161),(3875966,162),(3848124,163),
  (3819939,164),(3791406,165),(3762637,166),(3733521,167),(3704057,168),(3674243,169),(3643948,170),(3613294,171),(3582281,172),(3550777,172),
  (3518935,172),(3486622,172),(3454005,172),(3420944,172),(3387449,172),(3353534,172),(3319212,172),(3284500,172),(3249416,172),(3213781,172),
  (3177804,172),(3141296,172),(3104482,172),(3067166,172),(3029588,172),(2991542,172),(2953042,172),(2914356,172),(2875263,172),(2835781,172),
  (2795932,172),(2755739,172),(2715228,172),(2674124,172),(2632742,172),(2591113,172),(2549271,172),(2506915,172),(2464403,172),(2421420,172),
  (2378347,172),(2334854,172),(2291332,173),(2247412,174),(2203093,175),(2158374,176),(2113683,177),(2068614,178),(2023168,179),(1977348,180),
  (1931159,181),(1884606,182),(1837779,0),(1790692,0),(1743361,0),(1695265,0),(1646930,0),(1598375,0),(1549621,0),(1500092,0),
  (1450380,0),(1400510,0)]

def pass16 : Guide :=
  [(5533129,114),(5526229,115),(5519298,115),(5512338,116),(5505347,116),(5498323,117),(5491268,117),(5484180,118),(5477058,118),(5469903,119),
  (5462711,119),(5455482,119),(5448218,120),(5440917,121),(5433578,122),(5426200,122),(5418783,123),(5411326,123),(5403829,124),(5396291,125),
  (5388711,125),(5381089,126),(5373423,127),(5365715,127),(5357962,128),(5350165,128),(5342319,129),(5334427,130),(5326487,130),(5318497,131),
  (5310460,132),(5302370,132),(5294228,133),(5286033,133),(5277787,134),(5269483,134),(5261123,135),(5252710,136),(5244235,136),(5235701,137),
  (5227110,137),(5218453,138),(5209733,139),(5200951,139),(5192104,140),(5183188,140),(5174205,141),(5165151,141),(5156021,142),(5146817,143),
  (5137542,143),(5128190,144),(5118755,144),(5109240,145),(5099647,146),(5089970,146),(5080211,147),(5070363,147),(5060420,148),(5050382,148),
  (5040252,149),(5030032,150),(5019704,150),(5009280,151),(4998751,151),(4988119,152),(4977374,153),(4966518,153),(4955553,154),(4944468,154),
  (4933265,155),(4921932,156),(4910470,156),(4898881,157),(4887165,157),(4875311,158),(4863318,159),(4851173,159),(4838876,160),(4826426,160),
  (4813826,161),(4801058,162),(4788123,162),(4775022,163),(4761754,163),(4748302,164),(4734664,165),(4720841,165),(4706811,166),(4692571,166),
  (4678123,167),(4663465,168),(4648597,168),(4633494,169),(4618151,170),(4602569,170),(4586747,171),(4570651,172),(4554281,172),(4537667,173),
  (4520737,173),(4503526,174),(4486030,175),(4468208,175),(4450057,176),(4431569,177),(4412745,177),(4393531,178),(4373967,178),(4354003,179),
  (4333625,180),(4312830,180),(4291610,181),(4269893,181),(4247735,182),(4225058,183),(4201851,183),(4178102,184),(4153789,185),(4128910,185),
  (4103372,154),(4077665,155),(4051711,156),(4025597,157),(3999240,158),(3972643,159),(3945807,160),(3918638,161),(3891230,162),(3863589,163),
  (3835612,164),(3807296,165),(3778751,166),(3749868,167),(3720646,168),(3691083,169),(3661049,170),(3630666,171),(3599935,172),(3568715,173),
  (3537156,173),(3505126,173),(3472790,173),(3440010,173),(3406796,173),(3373160,173),(3339117,173),(3304682,173),(3269872,173),(3234511,173),
  (3198804,173),(3162565,173),(3126017,173),(3088964,173),(3051645,173),(3013855,173),(2975607,173),(2937168,173),(2898317,173),(2859073,173),
  (2819457,173),(2779491,173),(2739200,173),(2698311,173),(2657137,173),(2615709,173),(2574060,173),(2531890,173),(2489555,173),(2446741,173),
  (2403827,173)]

-- Check each pass separately. Each equality is reduced in the kernel,
-- including every lookup and integer inequality in that pass.
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified1 : passOK [] origin pass1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified2 : passOK (pins origin.1 pass1) origin pass2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified3 : passOK (pins origin.1 pass2) origin pass3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified4 : passOK (pins origin.1 pass3) origin pass4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified5 : passOK (pins origin.1 pass4) origin pass5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified6 : passOK (pins origin.1 pass5) origin pass6 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified7 : passOK (pins origin.1 pass6) origin pass7 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified8 : passOK (pins origin.1 pass7) origin pass8 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified9 : passOK (pins origin.1 pass8) origin pass9 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified10 : passOK (pins origin.1 pass9) origin pass10 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified11 : passOK (pins origin.1 pass10) origin pass11 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified12 : passOK (pins origin.1 pass11) origin pass12 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified13 : passOK (pins origin.1 pass12) origin pass13 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified14 : passOK (pins origin.1 pass13) origin pass14 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified15 : passOK (pins origin.1 pass14) origin pass15 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem verified16 : passOK (pins origin.1 pass15) origin pass16 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem descent {S : Finset ℕ} (h : CyclicSet S) : curve S 1820 < 554/10 := by
  by_contra! hx
  have h0 : Safe S origin := by
    norm_num [Safe,origin]
    linarith
  have p0 : covers S [] := by simp [covers]
  have p1 := advance h h0 p0 pass1 verified1
  have p2 := advance h h0 p1 pass2 verified2
  have p3 := advance h h0 p2 pass3 verified3
  have p4 := advance h h0 p3 pass4 verified4
  have p5 := advance h h0 p4 pass5 verified5
  have p6 := advance h h0 p5 pass6 verified6
  have p7 := advance h h0 p6 pass7 verified7
  have p8 := advance h h0 p7 pass8 verified8
  have p9 := advance h h0 p8 pass9 verified9
  have p10 := advance h h0 p9 pass10 verified10
  have p11 := advance h h0 p10 pass11 verified11
  have p12 := advance h h0 p11 pass12 verified12
  have p13 := advance h h0 p12 pass13 verified13
  have p14 := advance h h0 p13 pass14 verified14
  have p15 := advance h h0 p14 pass15 verified15
  have p16 := advance h h0 p15 pass16 verified16
  have hbad : Safe S (6136,2403827) := p16 _ (by decide +kernel)
  exact impossible_pin h hbad (by decide)

end Sun303516.Analytic.Backward
end
end

-- EndGame
section
noncomputable section
namespace Sun303516.Analytic
open Real Finset
variable {S : Finset ℕ} {T : ℝ}

theorem filtered_tail (h : CyclicSet S) (T : ℝ) :
    D S * (1 - (S.card:ℝ)*exp (-T)) ≤ D (cutPr S T) := by
  apply D_filter h.primes _ (exp_pos _).le
  intro p hp hh
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (h.primes p hp).pos
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) ((le_log_iff_exp_le hp0).mp (le_of_not_ge hh))

theorem CyclicSet.curve_tail (h : CyclicSet S) (ht : 20 ≤ T)
    (hk : (S.card:ℝ) ≤ exp (T-10)) :
    (999/1000)*D S ≤ curve S T + 17*(T+5)/(T-5)^2 := by
  have hh : (S.card:ℝ) * exp (-T) ≤ 1/1000 := by
    apply le_trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)
    rw [← exp_add,show T-10 + -T = -10 by ring,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hx := exp_nat_lower 10
    norm_num at hx
    linarith
  have hl := (mul_le_mul_of_nonneg_left
    (show (999:ℝ)/1000 ≤ 1 - (S.card:ℝ)*exp (-T) by linarith)
    (D_pos h.primes).le).trans (filtered_tail h T)
  have he := (h.sub (cut_subset S T)).count_neg_exp ht (cut_log S T)
  unfold curve damped
  linarith only [hl,he]

theorem CyclicSet.after_first (h : CyclicSet S) (hk : S.card < 134400+4) :
    D S < 8 := by
  have hh : (S.card:ℝ)*exp (-15) ≤ 1/20 := by
    have hx := exp_nat_lower 15
    norm_num at hx
    have hu : (S.card:ℝ) ≤ 134404 := by exact_mod_cast (show S.card ≤ 134404 by omega)
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith
  have hl := (mul_le_mul_of_nonneg_left
    (show (19:ℝ)/20 ≤ 1 - (S.card:ℝ)*exp (-15) by linarith)
    (D_pos h.primes).le).trans (filtered_tail h 15)
  have he := (h.sub (cut_subset S 15)).cheap (by norm_num) (cut_log S 15)
  linarith only [hl,he]

theorem CyclicSet.twice (h : CyclicSet S)
    (hbig : (S.card:ℝ) ≤ exp (2350-10))
    (hsmall : D S ≤ 61 → (S.card:ℝ) ≤ exp (1820-10)) :
    D S < 111/2 := by
  have h0 := Backward.descent h
  rcases le_total (D S) 61 with h1|h1
  · have h2 := h.curve_tail (by norm_num : (20:ℝ) ≤ 1820) (hsmall h1)
    linarith only [h2,h0]
  · have h2 := h.curve_tail (by norm_num : (20:ℝ) ≤ 2350) hbig
    have h3 := h.coarse (by norm_num : (20:ℝ) ≤ 1820) (by norm_num : (1820:ℝ) ≤ 2350)
    linarith only [h0,h1,h2,h3]

end Sun303516.Analytic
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

namespace SmallCounts

-- We only need an upper bound. For p > 23 we keep each integer
-- coprime to 23!, which does not remove any prime in that range.
def candidate (p : ℕ) : Bool :=
  if p ≤ 23 then decide (Nat.Prime p)
  else decide (Nat.gcd p (Nat.factorial 23) = 1)

def countCandidates (n : ℕ) : ℕ :=
  ((List.range (n+1)).filter candidate).length

theorem count_le (n : ℕ) : (Nat.primesLE n).card ≤ countCandidates n := by
  unfold countCandidates
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
  rw [List.mem_toFinset,List.mem_filter,List.mem_range]
  refine ⟨Nat.lt_succ_of_le hle,?_⟩
  unfold candidate
  split
  · exact decide_eq_true hpr
  · rename_i hn
    have hcop : p.Coprime (Nat.factorial 23) :=
      hpr.coprime_iff_not_dvd.mpr fun hd => hn (hpr.dvd_factorial.mp hd)
    exact decide_eq_true hcop.gcd_eq_one

set_option maxRecDepth 4096 in
theorem bound564 : (Nat.primesLE 564).card ≤ 103 :=
  (count_le 564).trans (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bound364 : (Nat.primesLE 364).card ≤ 72 :=
  (count_le 364).trans (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bound344 : (Nat.primesLE 344).card ≤ 68 :=
  (count_le 344).trans (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bound248 : (Nat.primesLE 248).card ≤ 53 :=
  (count_le 248).trans (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bound226 : (Nat.primesLE 226).card ≤ 48 :=
  (count_le 226).trans (by decide +kernel)

set_option maxRecDepth 4096 in
theorem bound36 : (Nat.primesLE 36).card ≤ 28 :=
  (count_le 36).trans (by decide +kernel)

end SmallCounts

theorem Frame.narrow (h : Frame x y) : D x.primeFactors < 85 := by
  have hl := h.product_lt
  have hl' : D x.primeFactors < 90 := by
    have hp : (Nat.primesLE 564).card ≤ 103 := SmallCounts.bound564
    exact h.cyc.first_descent (h.at_cutoff (B:=282) (by decide) (L:=103) (by norm_num)
      (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
      (T:=4000) (by norm_num [Height.guard]))
  have hp : (Nat.primesLE 364).card ≤ 72 := SmallCounts.bound364
  exact h.cyc.second_descent (h.at_cutoff (B:=182) (by decide) (L:=72) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (T:=2500) (by norm_num [Height.guard]))

theorem Frame.final_range (h : Frame x y) : D x.primeFactors < 111/2 := by
  apply h.cyc.twice
  · have hp : (Nat.primesLE 344).card ≤ 68 := SmallCounts.bound344
    exact h.at_cutoff (B:=172) (by decide) (L:=68) (by norm_num)
      (by push_cast; linarith [h.narrow]) (by exact_mod_cast hp) (by norm_num)
      (by norm_num [Height.guard])
  · intro hr
    have hp : (Nat.primesLE 248).card ≤ 53 := SmallCounts.bound248
    exact h.at_cutoff (B:=124) (by decide) (L:=53) (by norm_num)
      (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
      (by norm_num [Height.guard])

theorem Frame.wide (h : Frame x y) (hs : Separated 226 134400 2352) :
    x.primeFactors.card < 134400+4 := by
  have hp : (Nat.primesLE 226).card ≤ 48 := SmallCounts.bound226
  exact h.limit (B:=113) (by decide) (L:=48) (by norm_num)
    (by push_cast; linarith [h.final_range]) (by exact_mod_cast hp) (by norm_num)
    (E:=2352) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs

theorem Frame.middle (h : Frame x y) (hs : Separated 226 134400 2352)
    (hs' : Separated 36 15360 1365) : x.primeFactors.card < 36864+4 := by
  have hr := h.cyc.after_first (h.wide hs)
  have hp : (Nat.primesLE 36).card ≤ 28 := SmallCounts.bound36
  have hh := h.limit (B:=18) (by decide) (L:=28) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=1365) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs'
  exact hh.trans_le (by decide)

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
def cfg : Param := ⟨15360,125,128,255,0xff578f57c15bb743beaa77d27637e02b598dffa9aebd15889187fe6eb3bdca516c3fa1a52eabef31f33b4b8c2e5b5524f1aa4f3329393912f40dbbe23d7f39723e0be05b6696b11f8eea0abe365a11d9f2735ac7e5b4e015ab19b35b84893685b37a9a0a62a566d6571d7e00d4241687f5c804f37cde9bf311c0781f51cc007c5a01a94f6cfcecea640b8e9ab7bd43e73e5df5d0e1eeb4d9b6cc44be67b7cad80808b17869561b579ffe0bbdeca5c83139e458000000000000000000000000000000000000000000000000000000000000000⟩

def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31]
def primeAt (j : ℕ) : ℕ := ps.getD j 1
def offset : ℕ := 3 * 2^1540

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem valid_cfg : Valid cfg := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem odds : ∀ j : Fin 10, primeAt j % 2 = 1 := by decide +kernel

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
def values (i : ℕ) : ℕ :=
  (if i < 5 then (if i < 2 then (if i < 1 then v0.val else v1.val) else (if i < 3 then v2.val else (if i < 4 then v3.val else v4.val))) else (if i < 7 then (if i < 6 then v5.val else v6.val) else (if i < 8 then v7.val else (if i < 9 then v8.val else v9.val))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem vals : ∀ j : Fin 10, values j = weighted cfg (primeAt j) := by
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem certify {i : ℕ} {a : ℕ → ℕ} (h : tested cfg 10 offset i values a) :
    CertRow 10 offset 15740 15360 i primeAt a := by
  have hk : cfg.k + cfg.n = 15740 := rfl
  have hb : cfg.b = 15360 := rfl
  rw [← hk,← hb]
  exact to_cert valid_cfg odds vals h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r0 (i : ℕ) : ℕ :=
  ([0x2ee7110dec57630f22b811cb27bae3235ac27eed401a88c093048fc8834ffa368299fea3d8d77512b52930960ea3fd3cb136fd7fcbefdfc76ec9551f87176194a1dc85e3231a29c7731c5a1620f369e8ebb8a2e803427eb98dae4ce7bd60d75a8e2cedccba815eb45215643826a2dd31fd1baa8d191ffbd32f5d502aaeb12c5c5ca29ecdf47f03e7ee8cb2d35d9bf15684e7653f65acffd3fa925334ea347267c5e2f3c660aa1781bff344f6aa85e723b8ef82586cb46705c457063e0ca28b8109,
    0x2ec6db2da0ea154de0ff9e4ddfcc00080c500c33ca32d5962cd68438cffefdadb4a5e113fd74b07054a055cc487786244b701de508b5fca400bbfa80269960c2a481b111b3fe467c607853ba703d6fda4b5d9f2ed7416eb7f3e36c8634cf808257a32ffc40203b14185461bc78b8dd0fd5954003dd1087c72dd5bdf8aad0c3122b2a8b155ea8fd6eefa0822cf7c135a133c875a0bbfc771709c4bbd40d3b0b864732d5361cb76c774d7077513ebd17ba23f6f5aab9e20c0ca8dc7c576327201f77,
    0x300c2950d459d6a20b0018728b487e78d43a04892f83499d7e22ad01ef9e04100fb73a729ec86a293ee07ee6c611d05ba7f3d052efc6ea04b3bfbd5c0c1becc0eaa7ccda8a76831d0d623ddf118a44f7363a4f0ea8cbfc4c12a0333d8e9f31d8f0ef9ad9101b23038da988a8c11a8615574b835e4840d117968b2f50db5eef2edb747d2582f91054593828801fe1e223a80b97fc6c47510ae19b40ae400c48990a839f8382fe0176dbfe2a490df00f3115dfc4ca4a5731fcdc30a9398d2e3ac57e,
    0x3049d0a91a98d5fa90823e8c0169099c403f6984d17b2f15e0b4a019575d2e674e3c5772d9f19a83979f1b4c36b03d01032f3d10b0368af8b3415fa64f07579786f8be142712309bafef6ba8ed06122e3674754c59d4babd2d9c714c70eef9c1e9aa0e21a45e765166b0a948a7797f41fa5b44addbf088134b01a00528ad88ead2aa87a822edff93ccc64c24aa412d4f03d17b513b5a2a747958d3d6f37551c5e9d5712ff8be74f796cdc1e0d16980bd1652a863260be84aa2bb30a22487af74bd,
    0x30cc579e84dc94b9ef005a16ee608f545998a334fcc5f4f7886b1c39c1cc4ffd425e575cd0aab6c8fe0e5f1f730066a3f92ce0bca6bb48c37b4f567e70ac49efb893be6d79a75f99c1b773a5b92e1c6c7721c0fb13e60aea6f5fddf06c1d01df58a4280a9e3cc63cf51c5afbb3734e8bab6299139588c3152a96f24802b101d62308d9f01c1ede24be5a2c961be0867f73821b90d475de954966c784290c42a8d7a372fdf9d47f0435560743ef5176c17d684b21bc234199d7c73cb3faf984bc5e,
    0x3071adf5e82566e91cd36bea6a8804e1b7214c15ed92f9b683f5cea7d2acfc16bc522e8439de0d733941c7590a5dbabbe4a562f7ad555f66e784d5cd101c2d52f00a634240e4fac2d20f6226ce5df10b6d14fb3de91bf2957f9df3394813a354b6113de2f40db7d51083861fb253614b1801574b2cd5316f4c9440144a2a2178a8f9bfc0f1374a3a6e254fef3973d93ee4e6c4ec358d13c226e56bba2d84e43fcfcd7487e6b3942a0e550a6b20064f309f8878c806bb6a0b277b067fa0138150b4,
    0x30ef8650c28e378c095ecda30ab60a0c6993a84ff88356876afbb06bdd7f8c01243d933df3b5c6e6195fe93b1c9f2fc56a340ef68877bfe651332d3364da9bb0b15e6c3159595314726462ed4d4080b9b950be388d13cf3a7b9b5e703b86b06efc7880ba71b4e7e71326532abce59cab562662ead2adbacb93c77406ee18f6d6b5b8a2e670946d8a0ce890204205ef375ae7f4cf8a87b01b14048159044e5bcfa3c1657fc900f5d8f324919fd2c137006a16c41674d4717a92a78cd3a0f9316039,
    0x2e77288f31d3f188a168d034bca3e883f5ed74741a4512d9f512d91e5a674116d84b3fcb02cfe4d325840f882b874b58a1bf12809301ddd8052ef4573f207e798cda11ea10323ac714ea59190f55e7029ea097ed8a74d681274e5cb5ef5fa421197a9abdc160bd4aad4f10c5ac02c5112b0c5076af5107c70553fffe45484e700b9b5cd5d720a87240bc91c9123be809615c6080395381264e6e7a8c530828b4afe5fb97b802962d4103fa7ebae867413ea2c09ac833f8617be6aa58b89132ec76,
    0x30f01e5dab29f8989a1026844fd7cdbe580c61fb1cf6251a32316fb1c2c91fbc1fa8eb4c32c42232382c151ad759f6a5b99bbd654d119669c0926b62755b4baf3d793707f3b7e5cf49c3cf62c11d0fa952663e30efeb485218ced9ecea8e82413da2635803fa913a46745b5aa8178be3c7bdc18da7a67f3f8eb12002907c942649e7cf5aa6c687c63245a4e952fe35ddc684a40e91a2f748ef66d1607061a3d964255c33754e5b92069f008eae456a3dbc0b4d88091de7ab8dcc9b6f663dee2694,
    0x310777bc6b6e182375be599fba3276d4b5a397e5d32257d6d1c89cfabb2caf918e5561effb10ba6099605daf4b73c294abc8348cd8a65b03fc3662db2ee82476ce06c774232dea9df2cd6e2c3b26003ccbd834a23524510dbd5d6dc2be2d7cae43fc9f0444e13eadd02d2720d5c91e3e8fb098c45d6fd4888a5e2b36cad4c99eb94b9956945b54a92af31915839699fa4aaee451389b3c60b2939b1fbe847a80958ab5d73f0dc8da4e95b77b5d26e1f37ccd515d2360efca8278c08fc7fd188910] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok0 : tested cfg 10 offset 0 values r0 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r1 (i : ℕ) : ℕ :=
  ([0x30495707da7701ce357f567d313fc7947068dd04541a60dc01719963719646bd6538a8c9c71039cc5f9c2a7b0b69d0f634819378aab5e6c570f3cc782b810d92a0c9813fd940f69e9cc2d0d1c1f54225aabc72c5b5f9190979a93c99b5f0b6018213a0536efb4a3850bc41f1e89ae431b7421bced9ad97f410a9f6c05176a25ef058e6038158c4afc536df0f5f27b5d474a424d9aa52ba9424458469dd14d398af9abcb5af29afbbe3bcad0b7ae8954473e5da346049577bfbf925693042631fcd,
    0x323438e1daf41eea376a6c544c2f0dff053d5df1776ad65c9fe23dde6cbb37d3b353c6491d1a09094030f53366a88abfe2b66fed5249d4ed8f9e36dce8f8bb02c998f71879a485d37c864825dee85433f4f81fe07d2f611a8ac0b91232636eb98f3f71e9ef6393ca17c20ec6c2f309e537f07a7784dd3242da60e0b13720ba1611302510937f4f8e462e50257f5a6dc409818423459100286b5df267a9a4d74144ed0b1e9d1989c20617cbcc3233fa7e47499a8243594b71e89a91ac5123613ca0,
    0x30ca1f6a13f9f94bee49e1aef9706d909442c2f06b03cc5357b1a523fd405d95ee2111fb7a7c96e50c022e12acf8acbdb723eda6276e3920e2991552ea2522ced0dad28f995a6d7b2a0ddda48c0e917a793d7dc9a3b19ab15a76e5bcdccfe8b5243c546067b9be6079326baed7038ea757a8010f888e33e397856afa9382c5dde4a56fb5eaa27c9959191ce2d802e9538d654ffce644a467cfd193df07407bb66ab0884521c1b17fc9b3d5659bd8e7dff2960f3253fd4c390943a01f4e2ae19689,
    0x31c7d177cd91a1aa5016987f93518ad4cff4b287480349eefc14c4f8ce7328a18617a849d42bfac4bc198b4f96ed2945b91184d20a0f717d59a0e7324b07215cc1633225689a09cbee1f053bf90c3fe03741d9fe6d9c60db1b56b1df327f36c6dbd9418b429c8329dd4057bb55463f89eb1170a82e611c383e19e72c0bf32b43b05909748318cdef4225ad06154c1edeec632b2bf37f459955d63837af79f4af52bcf1ed2ac9679a17db551476afcc43eac4fda240e14948bdca96cca608d74aa6,
    0x304f702a31bb4e5d67c02d23c41bf633bb31eb4a4be432dab7ebccfb06497d59a8e6391ab994a0e9789e15bf6d436782fef9a791307d1b7d34fdffa9b8bef00214dfadbf1e9f5690e5f5f46fd327046cba5bb032d4c2f3037005b357aaaf5fa47a12523313b76edfa0a9f9ed4ccf289a935c4923d295e96881ecb25503aae75b0520f1944b5b9713786faa49f88d15a84bd711f699ee5d9ca9753e6b7b229532ddbc6d0dd70ec1e77624b5dcd5a12f5f231a68b0ad7c75b4bcc68bffa08c0c85fc,
    0x300d312f208ed5d3e5c0f59f478479e40597024d3445aefee1bc4fe61301ac6779777d89a40e675912fa867210a772ae30d06c5a4c11481e93882d0b2d92f8e17e449b29afab401805ac96cffd7fd35e82fe666ebc4a0089bb3a7f28e9d7b71154dee24673e463a7c5a60f755311b22502af48741620ed404bfa4eb895b2aa6be9c45db9cf15786eedb1532ae60eb7c32c99271d08fbe1dc325349bb7d93a2b6da644266e18dd3eabcc1c1787bf5515ee42eede167066f22aed61213cfae51b166,
    0x2fee54c1d8d33f932922f22dfb4907c72a439d7d4f1a95f9ff7912b01b3844f316743642c5e98ac9c7ffa5fa7ec050f7d3d532f4a51eab2febd7688bbbbf587db764570f398c11115cad1671364d48f25ab4aed4d02d20c74c926d8608c969239b5ac875d997fc15d9c4957d805bec7824e01641c8c11e5e48679b134175eeacecec08fad797a76ab35126e5e84797009565d36770224dd24b18292fdbd9ee036b6b4ffb7c1461d84aac02b54091bf59ffd69274b29022895f70b935fb02fe885a,
    0x2f5eee9e31f0f6752419151141b9f905644a7e4ff187bffb9c482a5c917f208d452a901e30f63b63068dac286820ac3cf0ef60a56216a062b5f16ed748d537397c5b62c2494f0c1041cdac027690bf8c9571e686d8a5cedda9908eb5358edbc4dbce5294f836d8706e6f7d8b863ea1f1b7004706f78dffad95914677525f5ed91767e1d7df5f09149e3ecda3551e04290eb81d0b20a40f64d05239e27c562ded33ca8437de2304be5c214943030a7a32831a9170bcf4acdfbd83168f63193499fd,
    0x2fe02818ecd273b9c6dd0bec77c34b6c5cc31acc6bd9be3a4f669dca451b1579e533cb779f381ae324ad77e6b70228eeaee77c430efcc3a6f657989810f05a98faa19a34100d94f573dc175f3f83b3a03615543d76e0ed8d7a83480d96bda35574d0ba6f7fd3a66e3c7143f8d426fb1105189bffdc59dba76ee1cd11b2fd04848449848c58199097a7727ec401719f31b61873bae1e85d5db33c6dd997a2ec740d5b6b3c55eb232dc80672ae4a799e98a631a21c53a5d985814bb526812af3dcd3,
    0x2f51a850afb3767e5b0626a07f7019b949d18877e034b83578b414e5cbbec238fd39df346752aa56c8bf94436801b0aae9e13e3a8a7536aeaebdc11e56a5a7b1439f443a1de9c641cba75105d824946ba3ad86113f143ffc771abc7deb1df96494c52790cd3af52f1d9bec8e41a5a4d3e7031696cb17003440f6a67e6f09fd14a298d092aba289d8aec948985a4de44039d822d1b2e008bab777e64374749b6f8a0fc33aaaea3ae6a665faadce3e735a028f1166e5b3e92e4530b2f47475fbf93d] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok1 : tested cfg 10 offset 1 values r1 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r2 (i : ℕ) : ℕ :=
  ([0x2fc8a95e36f8adc20115be0d0b1e934ec50d2e78b79c01813bbe1612d1b4d5e7c59e796cecfe1f5e937b21b74ff4a34e9d4e3105897238ea9f1e247c343d0f6774776b3f14776e42514b08eff3c1f5792d3ff6c5e9259d31627682b2ec5682ee2e14aec7d6f30ac2a6e86c8b20a87b70e60185056ebca9e434c9246950e5631b846b7e74e083483bd740fac17193cd211933f100f8e30ef6d935c16e53d397a1801dafa877e912ac97c2eaa5d933a632fe92199259e5c95e93fc0b3a75308ed92a,
    0x2f19bdb57708da2ac384049d3b9d541e9d132a0af9a75784c03e54762f9fe76e95bd62c87a66f46280113ba693e8965c17be9928a8f8da7843e32ac1e72734d1844f4b29160b3a098ebe2e295521fad804d25893226105b7acdf1c43d454a97c75273065510d65d4fb080216902ba088ca159ebdb9322109c4605e386914793547914d341580fd3f65cac94a2bb0e656d8ae6d3952bfcc2d38dfca529575674c8468efb1309c5b0fb39459495e4f3b4cc0694e25ab54cfff6f23fbf691e9f74923,
    0x3113fbc9c51846480deb8ed64ed1a6e5b096c786fa4566f0c4138d1c1c16607783769e9c39064049752977cc8677177f506b305f918de0a8e3ef8ea91a6fca9636307881f57bdd4d67eee2bfc8e083caea02e2c68a75e7acbdc06236808ba1904774777b5a315a1f7403a89e13147eee12ceee94b203e138a32dcde4280b161e7568e7df185a9e27272b8e01d84a22a76f978f0e7443058e86e18b34b22594b75ad31170305772de3ab4bdb4cf5c06eea7644d8a72edbedbfbc0d04a53435de03a,
    0x2f0d02da179b1597e7d7d4df53572171acae3652f68bee28a1217c2217e25b5f09c1ae923a80641043d70bac98c8c3cf22dc20e1eb12902737fcef8012c34da25aa9ab6617deddafb25a7ef26b83cd777115763cd2f1f6281f50e6b03cc1f665c7573f15ae86161429f151d4edf7117cad450563ec4e8218a8051931218e0f359b1a9f95ee108a478adfe7926caaea49b8ee969fdc1a57bc3d61c7febe10dc1076d9fb348b45e34f5fe1968543a1c31176936c5f25b0fbc3419f696cabc7307230,
    0x2da3df426480634fe1da3dda2cc75021b8817ea5e28cf7c7c9b41dc097e1f9888c06356264d5a08ad5eaa6df3a38714f7a26410678cb72e4645e12eb1756ab8bacb8d54f39b00e27f4d70bc8bcd4a8d4ba727c9017f1ac30877860e341ddc7200036720634954ca90156c58f9538b5fa2984c68b7336961534e32b741c70b43e084eb1445e48688089999258698f10d12759cfcdc4973687ac66d358e0a9dd30c29d3cda3c7456ec8a9e1b0038439f98b66eb0b209ad29c0e0178789cc93f4bd54,
    0x317e6477b96854a04a6bfa4d800ae0387de920dc3538d408b2fc4d71a0440b87ab356f1f32762d2a0edeb49a712d1db4df40deb868d2f06f16941d94188d90fae67acbc37223e60b04faf7a47407883f9015736bc83efb85232d478fe1f82cba73f11f220e61d3bbf2c50993c8fa072354256348168879db00a38935d6f1f466febbc306db68fb3e91df3e117b7bd81107092f184acafff100a4ee30323a10f71fcf3df98fd7b9a61fa73b8ec81d43b8ed8d161811e1881b88bca254a1efb74400,
    0x310f51cf86c12d18b9de03db27b47a9a3b6bcace6281b8d77e305bd5788f5497ab6bcaa88cece71661dc95e4b5964c372c13948e19b56725d60a46ac747a5988d938b2905dae21f0119891491047412f59aeb3b6ac6a1e10586d438fd46a6b70e6af8d670f6ca3a530405cb83617ef2ce8e3f3ea4d21e2bc708dae448a7f88e56646ce687effb84803ccb1cfbb284da376200929a34e67630492d63bbd07b934c1f5c8d111a5301edc40b0f8132af53d11ce079f7e3f49bb43b482073b1f4b3f2d,
    0x306c40338a528a354537b7c44e6eabd170bd21da39ac2a1f5a779b7167af78ff2fd6d98439eafed5180cab463f495dd8d47b03c82b3fa8cb921f280b338f2444b6acc88d1b69ee7dd8a478d46fb2d9a0602554bc53f7d7b0df4beb5d5a0bfa72fd4db7939861b60b701aaf9b332dbd06b3434efa5e58aa33d9d1f33c579539fd199e825c02879eff04a7baf456314a26fdc4ad10fd2345ef4f631420f75376ffee859f911f8d15928b488d0ecc693edfd03deb3e7c5827af5105a30f3d4c278905,
    0x2f669b6d04d657b07100d26ac985d3424a68831dd00b495c8afcd2e594899057c2666350ba6ec08ac3765791a07dd78920d8134f06ac74a7444665b1fa8a3ff06ab004d98f90293097cafe845d9b3f6a89bbc4a0a9225f61cd553fd9b1a7f0ca45eea0cfd35a85fab87d042bf7ad2cd48607bde956a65f61a97d5053636c66dc15433692202a4ee25c4dee5301362d3369b0910cb38bb013bc8b2266733bd0c104e1653bd320d70fb1b599dc531db6f269b42b20333c0cc0699ae7c30bb799c0ca,
    0x2fcbac361de1767bd1c0cb523533a2baa2d52fb933cbe76937ded880a5beb466fe2e961b59d74da5702a3c4cede3a5a9b02b9804417ce56bf256026c215e5ad92c2a57b75d5bd3c16cbe5c9483d0bb6a0ab86eb2e544dafb71a290a59ae091267e850658961ba87b8117cd0028ad52dd0eefea3f9683e566cb2a345763abf48059374647a7e95f00d22fd3bdaf864d764a1b33008fcd8713d27d173fc9d1b55b8488fdf80e86fbf73589e5e42f145a7dcdabbd7b11f45affd304b2c2b1ddb262f4] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok2 : tested cfg 10 offset 2 values r2 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r3 (i : ℕ) : ℕ :=
  ([0x2e75a0d88d0da6b8e8cd87daec5d3474ccf6b7d594b8ad15216c0f00e24e3fb32c374d5dcc4e3e97054788e3e03893988fcb9d17ada764faa02c64202e97649d5c842a8b9d2eeecad0975f0c7d310d806e2f5cbf5be0a0a39425392cb605aad44b8c3a5683283aab12c039fbaba8925c18813670ebead54d8a2086b0c41c4c2da9b9075b8e2f1d9caee0a894fc093e5ffd179a44ae5622f99a31a65b4773de16663e04ee54ff7f1bfa70b5077a0820df29ccdaa41905d6717285c01dc3d4095ca5,
    0x2e9c3b1b68b7d4d5cb4fb2d66ad9af7cdc78f0a8e1538c5f9eea8968dc7bad10cde29bdcdf9ead623e96d457ec3ed60d2ed80369be7cd62e90d89712939784cbfbafe3a717d5803607aff234ad091ce3312c0f8bdad9b69a44f63effa30a2a962728abbe50b505af6ee31f12f471c164d1272a8e8bc6fb5fbc990b1d1fef5b3b95b464dc17e4ceb57cd4052482b7bf2c549ebd71fdd6ded56486aecb0f4e1a42feb30b7ff1a561b82f478cac5587e687c4e5260108d73da8a8d86c87a1cd45723f,
    0x30f2424bc55c285fa176969410eb117fe4c6d85c883abe3693b58e9b290ad728d7627ee25faa4b441106c72ed3abbe028259929b847201be55158ad90afa0afdc66ac21bfe31ae82f5feb0d5b8e161403150bffc60dd58e93b8191af9e199bc4fdd87a15ca74b75670f4cea8a8cdf589412031811d2b0f9bf571e9344299ced247300c06b63d1b00fca5f1a6d30662a3c419a46bccdb4ad3cf3fddc99776d842d6d563355c28770c42c7161b1c487681d1e9e7f8d9418b2c8607317a4329c96431,
    0x2f2407747df17faa0556017a1492b457388aabe2f2a153520f744cc795b0ed28262f35aa406a5e439db78ad71521b5f8dbf5bdac489493245b9a2da5181d1c99db775970c11420e2063681a14a0b6500fe72511e026cb1638f1cdb8f2f2fc4b26e3382055c19f3715456d78f2e55c7b07527d28464bf9d8d4d8e9450c4b59d4033e4fba706bce73f06a21aca5b83c8883fc5b166ff350c92508655ca54e1f5435c93a0da4837506a4bcd35dfab62362bfaae4807bfffe5d6cdc1a891b5686d5f10,
    0x30738b2a260fc3c5a790be8c646110791f0b59ac6f4b0b17c130e8268f512c0543e36e7a1d8759cfc4e53f64f7344accf67e62b0d818190cfd701b59c8a01bf38be9a7ccf778fe7cd8e8038e7da4c84c89b2291503c545303126083e5829ca35275386c794dcb558a4713f4e86e7ce5810509786ea83a272dd2c29a03d8e01e96f0b61c010a56112e46897c4610e5672d1451b3be23be9307693dd7ada15ca83d49fac3704169686c22b973f362e2d11cc70e9e5b80c73b544f9ac76a0496176bd,
    0x309b489c00ccfd423d967beae435308de610bf5971c038daaa814a57fdccf8a17d1b9b891d674ac0231bd23a6b6b4562c952b023b89963ca25cf6bb2945fbaeb77ef0bbd14fa2f153a740d542c95569ebd43ce844d1fa4644711afcfc8327228cc4655c35969658e7213ef95899555fcab8fe21f98198101c2aa225dd6f9765d47c7989e61dd324844d99e57bba53df007954e17166fce7768b77f5f8ced4930a36069c997689ef132e9eff91bdf19cad03a91e50a0c081b15f49bbf9741d8a5a4,
    0x2e9c12b652882cb091ec904b5bb8242cd5e509bb095bf2d1b59c656faecc94af118739a54a9982256e9386180721af43f5a2219ccdecdfef945f48a0c4e6ceba298dfb073f9addf5d8a93a6fecd82372163278de83708b084d8da48a2c15b25e7ce769dfd3b8680045eca25cdedc360d46206361d9410d52b32a377fcbd28ec137ae19addd8e046b68d194a207e254029a4c75513a9c18c1c3c2c5180fe79cb55edf828ca94e94e75f641771b24a898dea7c6bcf3a6430d50774040429361be683,
    0x2f8026f5874c8a05b89a0b50053bdd30b9fac0885005be1a5b5a9c88f49946c351d13a291438b2018d9ccd8382ff5d685043aeeea65e5c3a51d5c3167a23b9c3e730df49b308b68b8844abb9100a6b7a859cb98f27af8f6bee08890011dbb5593634d9f6e364c9be190c4734b294097da53218b713c8677daafe42613fa0720c09e285aca1f7e9099ad8ec510351de72875045b69eaa763969463c15164fc1e34c5bd13ee057574db1cbb5724f22b7c73ab9484b3b293e81beb544a0bcdb183f88,
    0x2f4244ed17df5463c80c88cac0de0b25362ddc70357eddeeafc54ef9d6c2c531fdfb124262914a278db33b8bafdb3df8565fe4dcfd07bf7aa3ec9d4e5164f58d1451a5250aa55c6679df27fc9e9b4c68819c1bfc7e21ceb8de3953c66d4d8e3ca902dc703178553b2a6f5f7af4a77cfa5a572f666c71b7938cce94063a8ae45fc25db549f06956cd16db79c8ce01f0c48a3b19f6b6358bacbc5da36ceacd6c73432f6819aa873cdb05c25f54300d79cf7a5e254db14dafa7b1dd464f2d7ce90358,
    0x3024082035701a3a32bb14a79248dc9f1def4b3abe77b210906bbdf4e108465e456a29aa7de4f36ba70a626a97c416696bac5930a3282ad8704bdadc3e7b6514e952d3215735381a70911ad024c746bf146e5408eaa3905f999cb95cbb4b4c60b59b6b01f8817256c066a4cac8a83a8babd28fa32dae1e3551b9a652e42b2af6d94239e62db281d8a316f60fcbdb90428182f57ace7f86862459c0d14b90f3f07c8d99abe4a17c3940a827e097f60396eb4d358c099ae1522b5dc5bdec7154a7db] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok3 : tested cfg 10 offset 3 values r3 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r4 (i : ℕ) : ℕ :=
  ([0x2fb3c451b32f03fbddf780a18857c30ed26a04022a17feb8d2bf948f68d258e0a2cc69157e2b1d93b85b09f073e406a3794f2e1e98794d5b3f8dbee4955fae94566593a3110147a19078530827ebd65b12bba1388f9bcaf8fc1cd0e1cb5e32c46ddf4738aa5bf3ca20ca267cf1a3bc3ae242ddb921e172b71ad30fa3c65e3b88c1d4ae1d62f6d7a7363963f779bd0727f0d1ab65bdcae3c88e58a45b68694185a2ba30d503ce28f5fa49edb1996caca8fa7f767f00b64a7e961fd1d0153b8d6800,
    0x2fd02701c282af42416e9d738078e1182262953b89f3a54b116db9ed84f287f28ea9cdf8e6348c8d52ee6acf8d692c518e479eef620f0b262cd6fe1db3ea37cb11e7e778babee57c51220aa8195db3523aa360ff4a23a671daf30f1bd1e1d1a6d7749be9850424342020e4cb6f441008ef0d7352f30276a71d45ad2f64e89541b413ad0c028016210278897a20bed60fb09b97224a449c87b5612d5495dcf46d81ecd70af17befd15b80af0f65ad22f762f733131be8a33509a94456bf49d90eba,
    0x2f093e9a954806079f476c8c420442b3bcb52f9efecd9a0026328c60171fb47466edbf20f915ec393eaa49e62b02da8d90b654a597c3afa6245dfb8c94e349a94ef4aaacaa36a05681b4e13999feca5e2f8fc8714c4406029a659976cf43c68c1c3248e0e48f23aa18bd8f115bca0c4db9b3b306790803e7c5343a9b4377cafda0d854e2d0018f64ec2042383a0edb381b97e54edbfefa506cccb1e965f7b90fdd28c62f009c9ef3c94bb86bf4d8437708b3cefc6b6f3afda44393962064687b77,
    0x2ec23a537935e141d8acaf25711939528d912534bae59e883f612c9862a2cd74ca377a33cf813687def592645ffa9097707302719ee2642a6569fd2ca8ef646776ac493a2faf3c24d9fe8037e772561c1db8adc3b0ebfe79ea20ae2270d5abfb66d7bfca5ada4cc45aa6dd8a8d92a3e9970fd7c14c966b90c4e8cac98aa3b98a4983016f5f954145e9b381b66eca88d8f3ac3f7ce83d55fab9699bf1e942e4b25bba819d4b8c93e66402a4f345bd9d049bb551e944f64904da584e35616032f15d,
    0x2e8c8305201839bb8d9a620b6a469d29ad8a46b676b2633773b3c1c4b645eff28901a02074ccf1c831e4b15e6d6283a0aad27d114528d3484a36eab5c5a5cb83c73c7193c32cc3cb77634b4d5bad21aa84afe8b245b565bd17a6409f882bb9b460804e5c6cd5fd42b7ea616949340406f329efafc1eb0efe4c6c1ed3fcbe4cc176b40c387ca215e575752e9361e88c4ec8b2f2acc6b64ffffb38d1413033abd50edaa0fcee429c7d941b75341c52a856090dfb202fabbf3d9c9c582e0305e2e272,
    0x319ce6d8a9fb51009b8f58a12c12bcdb5ecf82157136a9e3569a9626c931f70b6a5d89a86ca4d77731c70d048cbbe3194d34b9010b3eba95511aba80c03af6af422a112866e7b9705b03b6567073cf0310b1b19fc5fa3c914ce4b7714f414171133846c2d54b78f653cb951e7195fb6b04b45c070dc81d5f21b48b8577cbb057ffa7d683dd4891f5acf38c94099903053487e87ec1d93fd85fefd625348120bd72c4d8f6083e2345dc58fb1bfc6650df1743604daf6dc74de64103007f06f8903a,
    0x2ea5f3325527f948dc8a2f5438cc64cb5700f886dd2b7a10d2b4e79dba33549fb069253fb172444aa10f4a373acb83ab0947ff45c19213b7fdd1c39c9d4c55fcb40823225af1656f26647ece7165d5eb766d31d25216c9f28eb51f72c1b61df22a10aa632ed8cb4ec9f1e33910a0bad77853ed95e061a5b5cc5face07847ce4760b96a129bfd1d28de88f26b1e9cdb41777773811df19126bea8b6609ffc1be1b27470dcbfb663122e3499ea7d87d0accef3873610c448e99391cdf6672864ea65,
    0x2f85d42286b42f6b8a860eac50ade923d784f4e85eacdfad00d17381b827359f0681228010bc727aaf44a32fc63420e1515d2de19bf30ebc5d9273a1d52a73a9f730a0fdefa677c1d1fc450af5bbc11e846a9241f2f1e389c9e530bfaf8e63969b1e270ff5f4d6150d087e26762cce05c9ff5f019d01d4d726f99f49126d030c1840bae3a2cbccfb872009ba2dd9a101835ca081ebd8c2b65cbc1d523d6241ee0552e35e9dfa8da1ae4c35ad6ff025100776345b8bd8a1acd079a5d8b422b48856,
    0x305c5def5f9f36af9034266037b0a970f5ef484df2ae911a3b36d236d4fdfa483206caa3abe12c06782b9388b28c41e64c1fa93bc4c4d2ce5ac7f93056af900387817da7f628f23c7f6daebd6e0103f3597b9bae210505d2de178dffed6d73909a926a9f29738b2b55009ccf2e2218f307407f19df5684381e4768268d6b4be9f4864626f9c3ebdc1b048048bf6a83bca74d4abaaed94353662ac1328f8ba9ae36a3660e07ee4e83994e9cf159ecbfb7cb1d3dfbf377c2c2b5ab8d3644f6a7d61e,
    0x3011458fb47b559ccd59930fb61f8129430a2488daed82316d82106200185bc84eb15528301f7481eb25c88cf7b5d59a7c5e02386c2ac4ddc9b5ef462e5c887d32b6910ca6d42a8e16659a9dc0e671610c92e969df053865cc469eba25285704284933e306ad8b370399050e98aa70fa0130a2d17ec08a10fb4cab666e72a1fdf8d70f938fabe7cbd7132c3f494d6def85672e35befa9130b10b161295fe417c226a345cd3ed93e47c0c5e184a70f1ee380182db6ffdaffe8b3852da52f5451321] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok4 : tested cfg 10 offset 4 values r4 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r5 (i : ℕ) : ℕ :=
  ([0x303ad2c61c18b15bb2b5fa1ea22850365d2c72698d04adbdcf8bad2e69815c898899cd347ad9d2905b3406a146d952081b29cbd0a46b5de98d88b03abd74220dbe56c8b86aefb4517971d6a44d3177f13d5103f039d8eaa95ea730c6930981d96fe9af64b5f749f86cf901d606451caa8ba9cf8b33050a9a71de1dbf0a3f38658f4a4c332a31661de2c850528c19f0c7e15c163d1f8c159f34c7be9c6efb9186bb4b0b9c4b8bffff1dc9613d0ff2439c5917ece8579f22d24baf4aae6ab4966edd,
    0x2df0d4e2e86e379117ecdeacf1249125217f95852781e195c3b58c1f418a71ead9de32c9702450c442ae7b279c1fec87245f1aabeee92220ba1453635916301e395dba1b31ce9dacd84d10ce22f62ef9127cff81b46d995ff2245a04a363a45984a81c3b59e3ebe5514797968e4547457481f2cbff40ed0e4df03b1d920bf826a26cc98a39f790b3c5aff6ad789916c7ac95d270cf545e487864bed47faa8d016bfae420fca73f00b9729af6db8e05780208f0b665c3537d90506afc27d5a9f48c,
    0x30b0ad051f07203117f826feba1974f316b23cbf2f76ab09013431f0031b83040966aef27e79a63e701c3573a043ddf539d57c40507f138297f8e1961af8b2edcd36b2a1730b66050409a01a8853d2615738bed3449a8321db8a19592886416c136a9f57ca1a4c02690a86bfdc1f884ff93d1bb07ae56348ae89ecbc38151edd954055949525afef477cddc983005ae5961a38db058390f80912c2de6338ff93aebaaa6164f0f2d1cc09d5bfb98fc3cd53e22c1e6628adbf02f3b228b8d016968f,
    0x2ea0b3d84f410217bfbb7e33f179c43152991fad1941b92f2e79f881cb32c1052f71e5d6a5e39f28fbf51d622b396e1bf58dc165705f1cb467670b0f922cec7e96b92005df0a78c17cd96e4d6cfcea993bedbd190ee34b8a3599e561ab9e26212913f09a65bdfdaef7f4e5fb91e67817fcbf7dfc24fd8175842dee5c507fa14dd0bfa5624731c5e2e3f67b7e4aa6a280ce252ff2d564dcf0f042251574a75c3240faff3d29e60d5c5120ac5c69925d41b99be1cd49d31d498d10c2305f954f4f5b,
    0x3056df1424276b0a79e31c1324a2164f6238ca666af70b526f095685f2eee2fcb8f8f1359f95ffba68a554de763f50166ffd5f3cdeec48781ca95133f74c2be5298d0a8aea891130de4fecdd50ffcfdb807de2bbd86949a8d23513664286b6ea68f1fbd3ed2039b19744e86e4d911ff22e4f11fe55eb5480368ca4c31ee32536d3f196ec7378f8843a2510592766ce98fa36528de10d702a408381ac8ddee9e1b23ee7194937bb5f1e3712ae759fcb68547ec5c64099e964e52bd3851aed07eaf8,
    0x310773b81f76cb2402ea8a4027e7d94c751ffe825b7623521da29aca771704562ad2cd83b5864211f05a85dd251b1de08e1eedee51ef65de64ae3b481e8a347d6d271865cd296a8e7a644649fecaf52b8a9710f847582d13a95afecf32ad300dd7c40596e8df92b0a68310319291d3636cd034afda6e2ff32da3ef8b1c5963192f68876267c0c9361c45c792681eba88b9e53348101240bc0640c3f92b9c02b30ce220d2e84b2e3c930dee913befbb2415a428665452f4ce1a321ae652d78d83c3,
    0x3135abcb391707e1b53c22db1b242166fd5bd57ab6c5360bc98167333b1f8b609ff76a8cd3cb11e346fb1e1932e4ef727dd1634738c32144993e91abce05357a85c675570e40e7f8eb7fdc16b75d526e6cc91cfc76d14ed1a170a5f8cb5b25f4d9c4ce4dbe80d1ecfb03554d43d4e59bac6da3d0b9a149bd82f3014496b5e6915b55592c311eb3ef51723d531dc2411026df5e08daf52a30e03c4199b3e8a80263507c53534a19a56fe4989a08b28478c4a049af31668c84b3e42f0407016a8911,
    0x30d72915771829cb03af4fa5d88533606c015342b3dacef907129b1a4cffa3b61fb14c21ce090fd84b44de553417f0b046bb0dc76c5f09ee7f339d5a75c2e6f9bf04e53bf28feb0b72d0e8e5bf8aec7d7322254ab6e21de518df001338d35a6df0e102e668456bd065ece2ca8d1e3681cd59ef31178a26d8aeda0c01ca9e0b386d891bff57e4fa37518c6a6e0543b7f6663ac66176173eeb7f917278159d0327a9ad19301bc500a938aebe3abf4436ae00b729f00c4e59f5ae0eaefe41061ed3a0,
    0x2fbee3a6fd56db832032468fdc0ba305636b5e0f3ed5489c27e4eca8192eda54f714a6c410ea2bb02a0f3a3ab007c3d0182166829188c836a5428fff7a99a528772a9d38f8681ccc7bfcb6bc19610b1835fe4b984f03c14d8fcb7610c2acb53eb36009643cca4c33068dd31dcb613f982aed34d5a93511794cafdaeee4573dcc3b8f2402a1f8176dfb79d8b300290425088728c129c0f9fd272b96bdadcdcfe356454bb4a51e4cb5d2a4f5787aa019293c5e0baf0d2055f0048c6895fb4b603c9f,
    0x307f32c9dbd17f31c0c294d7faf6b9756c4ffb68a735335514640555a2cd7859b0c1a509abf1d51bc5261dfb6ffb186bca727c220b9475dc4777e8e8fc0a499443556c0c9d0b610b118a6d8f428d95961cc43a7b2f5b2d7533198e1e65f309deb0f38f0450da1e42ef36ecf98ac6ad58a56e01616967bb9cbfb2845dfeb9cf1e93b0ffe4b83da1d82571532aeabe17635c60f31029ce1e485b993bf9aeb2413f44d5d502e50cc2ca8887bf7ed1b9a1f7d9b2e7e7370468b8acba794d5b7b9d66c5] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok5 : tested cfg 10 offset 5 values r5 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r6 (i : ℕ) : ℕ :=
  ([0x2fd5555ef564164373bfdda35f996ab3150c72d561ed6a53fe28d236045dc8ade11a639e70dd9b7af69839b8cd9f8e354ccf1343ee4291674d37912ae8d0cafea716d14cbe21f2082abefd6415a20de92ac94c8e922e1c9930b0f6b4da9185b6ecf80e36906226fa8d3f5f609df1ee89c8ec5e8291c1196287fc4a181e1359da078c40a5f9457e9acfeb0419ee7fd1121246eab2579f70d58ae9ca9094c18f8cf2b875707b9bfe0a0be9d7cd9ae9a7c55d5af583f5a2658b8c5dff7f72403cf813,
    0x3109786d8c6fa2f536135d6c85032c62a71ce8c68eeb12844bbe2249e585601a9bc78b6739b8667030044041e4a1d7085730fed6fb629d99be858798a37b8d6aa6e56897c2878ac06f42690a1a34c4cebe6c6106dbb70c9f16d59984b123cb0e4fa8b4c203ca96734f03f44f3d3df5000cf9321fc631cd39943eb7636878e2d26fbf9e5e18323965d8d328b0e16135781edb0b347580665387b91325460ef6e53066eb8363d57653a6fc715d4d6b48cea7b51a2c23f43d3d9ca8ba72e3b03d95c7,
    0x2f7698f0f4a24b800ac183f114a101af28bec85496e11c17531dc9201076218e7ccc113a5567421fab44e0750a80f92e4bd63e95da1b594777bf2536e579aa8f5d24a647756d245fe6886a8d9da6412759876a8e2ca82b4e6e9a1b907f8b8fc6ff47fb06194fda33e46899af79672b4c39c82c54fdb082b186d29b96830a9feac77fcc753a4490fad48d958b818c27ba077dcfde80b9a4d6bca1d538e81d98b84244e83c1b157c2c8666a9f40e529686ffbe15c56b7baa2bd73f22070818624d96,
    0x2f9fa1ab645f451a5918cd4bf60961cb60cd47b9a66b815f859304eb6ea3df00e2dff56166c86e067f178f5b7d15d5ae4b19df4a2f275b2007baad0d0069f16afa3483960a63944a6eff85642c6823a8f7fcb568017353a8a2c48ef07c62ca063a48429347aac9e44d02ae72cc126872f980356baf88cfd58fb0490906dac73adb2f1b6e7e84600920fdc56ee45071233e2394985ed8f83f544da8c3d07c2118b77c2b567ab8584c227ae9425dffe17ec2dd5728f3c1d9cef2258b08f1f1827a72,
    0x2f325b2a5796a95ba63e6ab036e8b5a06c77b9581eacb74a352908803e51c270088ad579eaec700854b0d80413f61794ff32cbb3474d26465f872801ff85047a73df135849e005be665eaf723dfa8dd149cf7703af84fb7566162a5dedd593dbe6c3f9f080a3e1738f341848ebc49c3a41bd56338ccd8761d475866eb16bd458e94f76e7ec509db4539cc326156219be0ae908df517f86413de2eacf7dc363663a6dafb6f1d380f86e0c0682ee84c255d45f92044707578900ac9882a5dc6ce581,
    0x30bd5959bd6e397eb0ab62cb533ad7b2dd3879749bf40dabe9d9b7b2988d458909c34d43ecc093c34efcf0df64d3d79b3bc622783ee8f4dbee02e7f50b5b4141c17ceaea744c3af5df786e3946699f9818d9358b1c25423f8486d044ea98389c2cc9c8e8750e221b1e217d212600f9c2e9724dc8760773554ed7424c130d4d07335e11a1f801d286ec91d41d3b3a5eeb67b32f27208dcca620cc3ef855001101d7230e56ccd3f68bea7e40662e43fffae0801054dc7790bbf5eec114a4a4f61229,
    0x2f6920242c7800d862c18ea0ec8fd4ebe2b3fcb9b2d7ddfcf0eeeceb612fb5e8b6ef22f7e5bf4055743ed86b955d1edfcc6dea4b1a38fc025f56123f7692dd32692e82fa99fb47cc99a59cb32ce00079ecaf33df0ecf5df4d9286fe3adb00b61725b1a43969ef3c47dbbce317f5b8ad3ab8790c73826dd42ae0317b972aaf54566b20acb7b804a3106109d2e8eb5501a5f7ea912aae2116307eb47da9b0637d0902f16dc4383223f386676656d722b302bed3e9c67c801e32f63c33ba5a8c0c07e,
    0x2f901463da1265bbe815d59764659f90643b8a304774beed61f638904972c4ba35a50810003c84987b7adbdc8ba4a2967db46ca0eac3cc8cad855594681845341ccb615689965c2ee2a22d4873590e3205aae273a5ecbb8ab7e56a114245bf54acab24a63b86bcc6a516e929f23577642524cc55c14d635be19965f5dc43f2d13e0eeab58210ed023822c2ea14e4fd233518218d69610bd29bd88fb434ad6b85e73c3bd34dc7a0df56f2ffd4c262d8e4b51eb681db0dd5c28092551e73116058d4,
    0x3155c1b4cd39641f52750a4ef475668c818a53a3fa5b811b45c20624a000302fe6f03b305efe3d820ae43916c41e8e40693f4219e3e0d5a4d86a80aa9067ba614ede13c84d397717160c1dd35373178a4e3b593ab0ac54a40ced7747414ab79e97a8562ae572c03a5bad2fdaec64154c8390de8f6fc12574deea900b25bd1ebc5e460875df15306854178b29094ffc259612c011fd9bad2b4d463046883f9753d95d1ae14e44a27ec0c82328b2c1e7b09e14ec31539df30207b93a19cc35370d77,
    0x305c8c24e813a6be960ba1c2992d051d41b40af4f149a226c21cb103839c24b9214d3fd1efbc830b445611a19cd40d2d2b993452c1a18388200018e6bf01b7c56ae4df24517c65bea078b7c668652f6dd78a2c3edd2e00d74a3a9752960e232100872ddbf617445cc728deca9fd4863491d8aaeac058d134a9623ef42692c02bcfab3fee925ab5ad1806f051b540a8267cd197b031ae6f0af1a2f0875bad88e01250683a47fa8392e2461942dbc18c7b332a93bf186d90a44db72438746caf47fd] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok6 : tested cfg 10 offset 6 values r6 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r7 (i : ℕ) : ℕ :=
  ([0x2fb0f0e614886c608944d751b15a6ddb4bd5084fdc06ee9fc5463f9509900026446b037b41dc28d99f6e39632ca4f7b9fb06d12f8cafdaacee0e143e4b45855d45d9ac1c8f2069e65b6eadfc39886c5522ba1ee6d7ff41814e95ffb07b5869f18e130a276fc7744f4bae8d8237195ad20412e458793ea05023c871309c6eb467a831a73fe86f02ae0e2259df0fdbd689f0fb1edddc0288578d0ff7fbe02716c98a37228e522fc783fe6e9c1f9681ee3f0f4f04c1cd0157613fdf41cf4304f61c11,
    0x2ee77962273d74a871cb230251e8daea7152da2c01ccced8019f686d86608a731dbf239afa453387699d1cab4ccb87b2bac8b4c1551bd0ab5da23723ee7e9e32c94f2da7937d203e53f0585c49b81be9dc201ff80009d9983b8ca6f53d0040bef8c3879219467ce224d022a2d460ef4f2c1a57e12bcae0338348ecd195add3181290e3c82a212cc64cc7bb9c06b64bca261a769cc7aa03b19e82a24b7bdb1cf6f0dfea4d78b8557ec6449bcd43a919cc2e2a80ff53a7649c457304b5dedb015776,
    0x2f7521dac25aafa36c99b79ad6c02ecd74eb666ed1cf291542d0ae02ce9ae8fddf90a9f8f136f47bb0a2e7e909d27c789b46351eebe2d034a289e0b84a3e5cfa90101ef5cc476581b8dde7fde620c670a24a6a3bca74432963ac43422a0bf8669b1a8d8fa10a5e943ed76b428b9688fcf478da82cbb8d75ef9254a7050cb93f62a2c853f9403b02b12dcda9cb98f0f3ed9dbc508c7f2e18c648d52a95e7cc2c3d84e2248548799875a85f7562b2feb1c147b23cc164ec444fa7825617c51c935ca,
    0x30f70d2472d55d3a7f7d81e5bc85716f5a05992af1a301d64fa22b349caadebeaa235c7b0ec20fa3be43f959fd8e20e0fed366b7369e2af36c8445a79e6af9f3923d2a8f17b8d7decd456ac8c1dd183e38381c8a26a3da91210f1dbcc9f768ddeadcc7bfd82aeb530579aa2dd9677e167903f6ee6b2e4c659b919a5a6458802462a408c5fbbdc79567765d6034c4f358e2b9df7a13772f0fc169c350e15cd8f2e374dde08fc143ad369485f782ba85f1407faa8c06149d4aaca905b4b91eada84c,
    0x2fa420224db9c393f2a311fb651845d96c9431851d3f6f50b1c4ddc5bb9434374067cbc3ca2c507867cb9fcd41a5b7a479b6ee725306e44443480e65103db2846c679c1b429862dc02db80bb321ff53b9fbbda8f49dad76d381984b49c0b13f62e25ccaa730c602aab5731cc82b20c269c506867210eb8df6dc6b783da2e1e0d7690cb00d61055c6bad0b8109237a3a5317e85051cd26ea48ccafa1a39b306374f5e1687c168694b6b970e14a22ced2f4aa25bc8e31c6de0c1fd6e0e594deaa075,
    0x2eb81c4dcc2f27ed7ea70cc669f3bc32fec3918c394761dbcf4087daf84bd67529fe0f609c9b9700a7b5ac4848fa24d98deafcdd2c4aa26d7a669f2d7b86f5e4e0e1ebefd5d71d89194b2047378674b15f3885da2649bc06d9329a0c2724bc527a01281dab6c25a19f6f586963c4f50c87b205237af4374155b85a9717e04d8a094600957fade4fbd58e767321f40fcb8c38b535c30ced2313f9aefe3d52ac5d85c4eb5779a29adaff7e585800cace07519249d42582eceff00e295200d95a9d09,
    0x31a2d0216a292dc6cfc897a3d48ef90aea5d7160072a6875e9d0c2efb9c6f813d550bff183d87ab385f55ea8660ab290986d3c619617e2347829983cabb7c1e49fd5704633757fd5e32a05d8782ad78e8281e13b6c6043c0134f0ad01a6bae5eab4be0e874603938840272fe8298ac7ddfe46bf68e396c3086fe60ffa3175c5a90a259ce259eef862d69634714d36a875801be1b76b8115064c478980419d2b962d65933c4fd9274744305e902375a7957be4988a4dfbdec75d235f886ea3a4a1b,
    0x317bc6815ccb17b212123220fd070ce87d92c93c837ecad06c67e3dc65fe234643eb55f99c0c7f1bb33747603bc58499ecd1c54077d02537ebacd532e8faf873692d9c3ab12dcc301794a905e4c8c2866827008ac7c575f9580f107ce07911453ee3b5873b6e6724738b0add693591861b36325ec2be97ee8a800405773315b40f3d77ca76b788d064caa9b640534d36cca4a5248c922fbb1b1231f56a06e5bb1a71b0566f6197b52414b868c77f3c1709bc10eac11a58fffad4d4380a86387022,
    0x300d54af4d4d1ecd219c889efc1d8b3918306faadc2728113ad916059888ac0e8c03b683a2eb36af2870f3ef0b0f8490702b18e513f97efbfff89adbc4e51843d00f4482f340cc23b10d7e0aebf815ad18613885fd3677d725ee96ff98d18e27505d32bbfae09f4cd1de7f867b3e462a624be0e65d2a99ee30fbc0baab399d385b16065c3732488a7a30fc6ceed71818eb472eaec62e77834aa57bec8ac74653cd0817b3bf8830e43863da1e2d8a12efc044864a703e23a47a7a81ed6322f0c91d,
    0x301e68243c27af4ecd1a5325093d2de12574d6e2e845fb44cac7169b6d9c5ef0804d77a1fc4d134af393441649a2cae4aa37c5f496326ef42ea128be973076fcdd530bf39e554ebcb4c6e5f24e33be6ac932669d4a1fd8aa46de8cf37856ec417e6f5e53968ba071afad6550e56864289ab805857be4637ece6839b08a14ff1d3262d9c81c2025b264374c69d568ac81798ba8b572d3ef94768f803b1af956c524f03f77d0e463745ca31b72cf4acb54edb993e34ffc94a603bd847c6c405a1365] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok7 : tested cfg 10 offset 7 values r7 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r8 (i : ℕ) : ℕ :=
  ([0x2fd96a1b44ac299b64155e636767f9f62275c7f633858a323bc0202d4c941c5655e1d6e441a96bd55113ff0d09fea4f1ee864d6ad7dba29a3231124624b1a1d5900237b95ea76da54dc2978c1312661c1b72ba86010d033634a9625ddab0acedeb3ca719b709ebea03f6013069ca21a1253e85cc3d2abd359f87d55e3187deaad4e26667bd2b04858a7e065d70226286b4fbff0616aa16dfc55be7c0086172e35621c105afc56562af312f89c8922fa32ea2a9da122e905e16bf20908f5ee2f54c,
    0x2fee10c5bc11903ac4dce6d3dc81aadf9fdcc7b2a003b283c12bf25d4f71abccb6f302bb70e4ad8b92a14deb626b308c899b2a69ab0d71561b7fee024b790029074f5fcfb828ff6f1b0985d321f738c52507aa7eabc3d0c8e8e9a8bc62e01cdf9ecd8576405420258cd51af08e0e7bf40b2db83ae7ffb106bed62237b71cae03ee4a140cb70645dda041a6dbe95a671ec8b5d86628f2b8ef8cf0a0ac6f70938df5fbb68637db0ae27c430b00a1d0cac441d05192c60a63212816ae2d9f20006a8b,
    0x2eac864ad7fbe7121c6d3bca9f6540895b90742e172fa3100fe057f257f42bbce17dc1a97c1b0cc380af2dd0e1af41e58941b3a89a0e4ab9531b4be22bf1b6bfc1f7846ad7c6478a70612dc9b6df451d478b2e4d668bb14f0055f923da39ab2274045dee727309a6a0a332f0fd63a4bad95d8296fb2e4b6b22700634867d3cd49957e365ab862fc46b646fac02b2617f9671bd3e6f6729437cf565d1bad95a0afa7f317171b00df85a4bd542918463f91fed86551de687b811af0479db61a34162,
    0x307104dfa9843422b2fc8eabc05cf72e103c7842e9de64a524e50b7e676304b03e9ffecb1d4999828e7e8e485357cb1b2c78605a7879c80e840fd0118fb70d33bd3c5838dd0eec6dbbfb34a8a7160e332b2c55236f57e0583b79282c8b5b01b90ec37df8d865fe61fd5e3f609b3edbb703c8e9f1e34102f57acf07f7a037321a554dc84ade44c9653328374d2c42031ac8914605f166f9148bfd999f743ec963a413541450f8ebe1b6c05bcff483f1693cbe42554c100837c634b124bc3e723fdb,
    0x30af60c9ceda9b63c728fcfee3af5ee7eb06e8927dea5d6b8b0a50d10c3f7e14a36c037756d94bc9b02a3b653493a6e19528f89183151296c0170fa4fe20d1f29beb1f96ffa7b66484c23508562577b08d4d437da6e8f54d0409ddbbd6afe3621693a4c9129f59f68819b3a31d7aabcd0e0ce87f7551e53fb813e4579709922b11955876527631b98f280fa0032201794fa19ace70064b8e1f50010f4af0b2b8356924979454ddf1f07fd75b9b3d58851e6d93f946d13641db692d8ea3cff03d4a,
    0x2f424678d412012c801d791493cdd9a2ed88fda2bd66d65a3d1e987293223dd0b30c1a171fd885e5115adc1b9d3d6abe120e0d28126ad24bddda9514b49fd7ac89d7d95d5e8c2017fee5628b9122d782dd641243da7e9d97a6beb1601614d7ec460772839a0b06b6677616f24561e1950c157659e324d1e9031347091d5765ddebee036b75c7a82c15d5060c5355932c49e39ec8e08da02e143698b2bb12fa738eeb2e051e237479af1ea5e6af8e21b03fd594b5f0b603e9ae7ed26aa49f655b50,
    0x30b8312c522c11d5aa309800cd3cb9c2cbd90f9092a324cce7fab204f23440a48c6330555bb50a38c75290f9311ab7cdd2f7018a1454588efbf09700842097b2cee967a49923b49bb811359b485ab40ca60c21617aba3ce6cef757e68279e018b73f3fe34608d332ea0fd7305bab3b7e0999385ce844231033f06812ef87d412de6edd5f5d1a3c23d2b070daf6c8e46b130779c11d73b5a7942ae18b6a0fe888da21de4cf8026a492cab935586882d6e9c39b9224e9473017aa1709e03a7ff6010,
    0x3051e825cc01b432e88d31460c130b9b90dcc11910d56a51efce07d5d7a13d0e465bb98923873394a188e0fbb32e2f835104f03e52d7cb154cbb061fd7358999794da767f506a9561160dfd3ffd22178a8b3c63ea89a6ad712dfddbdcbf470b20f81621fd861971a1bb81354c1e0bbf908abe2daf63164925bf126a89160faef247fe8e12291f835f60816f770f892a7c07726d2115fc988aae8b8ef9eeb92150eb7b48265831d744df5d05397053d1cf0d970aa04b4d938185bfea71d11f9d30e,
    0x312449eefc45de47dc4822508f780eb8f9ed071f8a4423766b33823c32cf58c3d76a4ce00da3a81586b3d8276345a89d3b9044dcc0e680f628a5eb6acf72a76a1df7987dc6e301183e76d90fb08f54685e5a2fb0e80e518ed92d4eb6c320ee528fc1a54bb39f11bd4187f42aaf66dc8f96902a0717e3465507a003e73f4b7b2baaaa9a9158622d2c04670bb9bb222ff1b4d62f7551029c513b6443cfd4168fe93c2b3a6a65c0606e8996c9bd4c09251b04d13624bafa2e4cd34204647a75f67f14,
    0x2e880e636033539ae4a6a2c7c0ec100bfc2bccd0b44564ad8976e55a4371a9ef093f206a92b1ea01bd1ffd97d54fe91de63f38fe19acad82f95cede6da044b19ee84445efbc082d9e78df0285831184c015f97c804b0c8b6fc9b6d3b6c853529dff4ca46519a1b0432e4573044a57aa1fbf3269725aabc06b517dc30c3a576f2d22101c02564c225b941c64907ce73661756d3f2fb716304cbd502485f634c95b70c3dd1d36f40af56ef4e5fcf29ef0f7c467cf8b84a1f96846a08744ca7225b5c] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok8 : tested cfg 10 offset 8 values r8 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r9 (i : ℕ) : ℕ :=
  ([0x30b1a5ec8c8cba7eba38d4d8564d1f88ed2558b4ad4dcc5d04da98b413500a9e6ae8874130c35b136e4acb5c1e2bafab5e0a2713df241fe2430014c4e77f4a830936c138a3fd9bbf72c6acd0f3a4d9842495592ac7ee74ab0b426461159505f630f522b9cdffe801343513b5b146ca6049f73b1e75c6d893aa9ce4e01b7412eaaa3d76d518ef9edf986a7c70261ae761a45ce2cc1401ddafb4da11311d30a6b4eb642887045b648a68ff0a9c62425ea2d9c2960e271ead7088858ef5e56d8f27cc,
    0x30f5deea8c702f3cd71bb1a0470ffc5d17e2e0bd37a543add401ae21daaf42499e63b839bde30771a366a0ec55745c5b3c1e50fd3736c5b549973a070597846cc0ce10424766cff4a6ab699bc3289bec98fc3710513be6ddf2b2e09164e7a453f1611f4656075f018ef4c3ddb60e163fed6d9ba326298f314da7184b524c1aa34880ffadc15205fc0e5d1a3789c4db8290542718c43f82d50c90d464a5a192286e2ef0af2729270cf1b08d495cee4f339a2c4da2258891df0d9233d5acd954db3c,
    0x2fbf1523bc7e8546aef42c802abf0015a018f4676db24511445ea1263b7e22534d1a1916121db9b25e26e610d10eb32b801d1a3b5b34563dd27c03ff72af700f42eb6db7b0854c91f8524b5a53cdf433dbf8df4b9ad0a70b1583fe4a5e491c6095e91191682f6aad5f14eeb70b0d99d4e762e5684fbf82568a152c52f72eff23ea4700c94104451e80b739a47082361e14f105a2f07672ad636caf42dd40c3c24a306fd1d2ffcaca722426868c5283b361769a2201e8b0fa2265221e3f0dc3faa2,
    0x30f9f6617aab48c42bd73e5112489fab697963c7b57fa6ba0f20e490d2a2449807159db35d7acca0464171fc6b68b4f0a458b8ce473c92f45e09a582d1c2e1eebccf77e71a3d111664f4a210e51d1d5dd599aedf30b1c38bf2a249522c455ef74d187e68cca895aa81e6ab18501eabce90ffaf553a63c44992328cb7ec1106f97d71618f2f6d5395b439d34f3f4bad09df10d0d514c9fca8ef5bfd84af092db30b18b54613a7687e90178df45d7dfd089adeeb30cee09c2e305f82d2f81f7c421a,
    0x2ced891c46bd9d166e486f52a35fa52502fa849cc53c19645658f67cd8bcb43d3466b3e1d30160d7c2b6142d500fa51a830e1467fa40ea9c779b3ce235230d3fcd68e3ae34ef514c95525fd77942fa996049ec7127ad68391b798748ae855d29b8b025bb22fdefd5357568e48703e8b67d5dd8be71cf77345be64c823ca9c96b0e1ef87efa3c39d7f1deb6d5b1816e93ce456b11d8a8d1befb7732d1b1b159378e48c70e847409bb6c832169b9dccd82a8cb23a132fee87549e786af055e5e1313,
    0x321b484e9bf3c4f120e85c367f828fdd9440c2d684824fe82558ed1c4bd29042ffaefad0ba81146fea93a5687569f28b661483075e99f2484bcf575343d3fda1da9b6c110f2fdeb05989712a3251c2a8ca1a3d65f1b988e5e504b5a33c0d1976e305b3e5f6a3ef0875b7fde1fa0567f23ead96598f1a9bbb5daeeac07119acad4280ae291622afa7fcccc3e9d3ec84d31c1b2d176140d73e0a9bb4ed310149593be33ced0ff9f6aa911e576bfb06cb3b6cf4d877081281ead4f7cb094fc3c66e1c,
    0x315274379e5c468395582287858a30e0a2e2e441137a6c4cb1dc51ed0fb2d5046e4a78143744a5141ac0de0d4e948528bcd6c76c06f90544e40f2de0ef9aa5203626abfea3bdd35311f1a3473e76de5b43d9e81c46a60ae2db36cdd3cc123cd823e0d5ae639abf08176779e6c4f9413b05ecde2973c0218a66dac90c04b14d9d7eea971d66c8554a011d138597b9f5bbe93b3bbd0c8cf818979fd056d7fedf86a4fc4b42983ca27c5679f6d79090ab3325c143b8e7738574f4b76f6c1721a589ee,
    0x30a80d53cc9aff7ccdd982502fa8f24f3446c7e6f8d80ff908a0190005854956aba7c1ba405bf30b4cf8be3cefe7c633e7b6bc05d753bbbbccdd05f1311f927876eb38a03139e8ae1dbdddaa657aa497503823376a1da76adea7b54a955926cfa71f0c9129a01cd0e4d4ade61cce69a4cf26eb97a008b7ca71622dc53607b3529abf470af10ea922d73bfb1426260776e86e4c6a2b2a0372dd1dc10cf0607b041e9f690eb160b3f13203c38cf01a1c59de7843f06ae05279eff89385e801627a99,
    0x30d39774270ca72ce21d3bf036c48062b88f9dc70b0e3c880f9470aa87fa5d834571da5d4cf0ad831892faa5ed7a372dc16464f17994b9b0a467d4000b0bdbd72562853bf5b120ff2c71f43baff97017adabb270ffcd764bb52f7655f60fa6cc379f4de50a6765bdcca40188885265515f748f2fce1dee001632a4a3e8df6aef9afdd4c64f80d953cf85c1d540f08309382cad123722976793747a41c40aeda30b67bbcea7b3071f4c67668c0912ecdaa4ba8290a82c8c849ff5eb60a642a5bb9f,
    0x2e78c3b697cd768d6bdfde066563c751c0a597580dbce3376f85053d15de4bee60eec1c68af41ce1fb429cbb8fdb6ab8c214ad29e206f564b04d3757cda0b3e434b50f3536118ff8de056741e2819ae91b9726778fe81a9384a6b48bcbf2b00231bdbb52dbd78dcd9e947cb060549b2658cd5d629f6210f1559ff61f13d1b52800a60976503b8e9a68d26ecb103b27f78ffc1609cde4b7ef7f0c1eb29e929ddf3b770d99f004a4920143a841bd4eda97427568d1594f9f7f59a3cb785f83d2d74f] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok9 : tested cfg 10 offset 9 values r9 := by
  unfold tested
  constructor <;> decide +kernel


open Sun303516.RowTest

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem listed : Listed primeAt 10 36 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem volume : Nat.factorial 10 * (2^1365 * offset^(10-1)) < 2^15360 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem separation : Separated 36 15360 1365 := by
  apply enforce (t:=15740) (b:=15360) (K:=offset) (E:=1365) listed (Nat.dvd_mul_right 3 _ : 3 ∣ offset) (by decide) volume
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

end Sun303516.LowCert


namespace Sun303516.HighCert
open Sun303516.Dyadic

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def cfg : Param := ⟨134400,285,480,956,0xf006d6416892da20446c9f4f4076c07cf812756be78b5bd92d0ebfc6a8bea53f32b5fa58b8e4ac5ebbf442c6eb1563215f1bc2d29e1c62308487b1d1da037a893f08ad4e94e8abb5de2e4ea199604adcae047761e2568b858cf1aa243990c9db7f6811633046f385a17b426db606ada85102f6b24725da2cf07fc39e294345b4ce0455be595d1a539999f7bd3bc52bf88746de510643026c0329bd834271dbaef4054f17654e033c27b3d3ac0f2ea8e8be43a2a393fe9badea14127d4827e7a23c5e6d2e0d704c87fd5db013b958d0d9c50d7886badac0f42a2341e28d89945dfef02e119dbc5864a5c7883f7f893f8890afd022ab77066bb50f3f8731bfa0755f115c8d244a35579f5679dd5a4727bb9312582568ffadbea66f3e53a56bf762e67c09036038cebc64f467130d50ad6cde9d57c178d6b8278274b3fba8b53dc2e974a702c325ebc856ab4acd3737db51e508a5a81f1f6cf57ed5f991c29c52a3580abb1918c12b6fd7d11d628d551b7e77472b0d32027fb17e7eb09ac602d6976dc23995c7030b10476c1f7aef3c990abb17279372cf1ee898d2156b9c9b4dd93efaf3b87172eafabb844f1fb1952e086e39b13491c435227c75f6176493addaa53405f3645c8f8016f1133ae5f2110615cb1cecd1ed6e4d3891cfc4b70e3961b18acfb3c66d76d0219dfb1695ef5396cec58b849b08a995547d42a6d2748ce815a39c2b383de6357a785498d529155810b71f1699ac1f40490db4b9f4a49a6924e1d755f60173aa636a82013e760e0f3628169297787f6bf7a7b88c6d7d639f28b50498bc55272c9e2c835e1edad303f63c1b177fdf814a3a951402ef2f0aa1e37119e2451935c99b7c964d976a3701558b244a3df504027cd40c7cae84ebb0a0ee2ea0a94df98e55f5f33d6cbc1541c5c93f45e80416189788a48e031547e6ba7d1ac96f8163a5f251aefa76a6dab7ae13864cc90048acb09d9996b564d2ef2388eb82ce78ed7d7deb44e836b32b8303f221f4ca36ad27433b406bb9498d2ff82f5d23129ea86016179e3ee7ae392013b9c496037b43a6c98fe5cb607001b6ca74fceda9ba8bb633fd36e6e97b36dc9b8339ed3e9856ac1c55ae40468fca17f44e6fb62819d449add5e2f5e546f18b6c63c85e4732eba9b85cbe51fa87a10c268b698e2c4163e3e753b5d2e16c52e97ec3222953aa9782158419ffff5e7127fb23ea709ebb42091af5631088eb4a6d5fc346d93e7cf13e873ca4be8afa473d5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
def primeAt (j : ℕ) : ℕ := ps.getD j 1
def offset : ℕ := 3 * 2^2864

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem valid_cfg : Valid cfg := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem odds : ∀ j : Fin 47, primeAt j % 2 = 1 := by decide +kernel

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
def v23 : { u : ℕ // u = weighted cfg (primeAt 23) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v24 : { u : ℕ // u = weighted cfg (primeAt 24) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v25 : { u : ℕ // u = weighted cfg (primeAt 25) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v26 : { u : ℕ // u = weighted cfg (primeAt 26) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v27 : { u : ℕ // u = weighted cfg (primeAt 27) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v28 : { u : ℕ // u = weighted cfg (primeAt 28) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v29 : { u : ℕ // u = weighted cfg (primeAt 29) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v30 : { u : ℕ // u = weighted cfg (primeAt 30) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v31 : { u : ℕ // u = weighted cfg (primeAt 31) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v32 : { u : ℕ // u = weighted cfg (primeAt 32) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v33 : { u : ℕ // u = weighted cfg (primeAt 33) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v34 : { u : ℕ // u = weighted cfg (primeAt 34) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v35 : { u : ℕ // u = weighted cfg (primeAt 35) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v36 : { u : ℕ // u = weighted cfg (primeAt 36) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v37 : { u : ℕ // u = weighted cfg (primeAt 37) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v38 : { u : ℕ // u = weighted cfg (primeAt 38) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v39 : { u : ℕ // u = weighted cfg (primeAt 39) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v40 : { u : ℕ // u = weighted cfg (primeAt 40) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v41 : { u : ℕ // u = weighted cfg (primeAt 41) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v42 : { u : ℕ // u = weighted cfg (primeAt 42) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v43 : { u : ℕ // u = weighted cfg (primeAt 43) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v44 : { u : ℕ // u = weighted cfg (primeAt 44) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v45 : { u : ℕ // u = weighted cfg (primeAt 45) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def v46 : { u : ℕ // u = weighted cfg (primeAt 46) } := by
  refine ⟨?val, ?ok⟩
  case ok =>
    conv => rhs; whnf

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def values (i : ℕ) : ℕ :=
  (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then v0.val else v1.val) else (if i < 3 then v2.val else (if i < 4 then v3.val else v4.val))) else (if i < 8 then (if i < 6 then v5.val else (if i < 7 then v6.val else v7.val)) else (if i < 9 then v8.val else (if i < 10 then v9.val else v10.val)))) else (if i < 17 then (if i < 14 then (if i < 12 then v11.val else (if i < 13 then v12.val else v13.val)) else (if i < 15 then v14.val else (if i < 16 then v15.val else v16.val))) else (if i < 20 then (if i < 18 then v17.val else (if i < 19 then v18.val else v19.val)) else (if i < 21 then v20.val else (if i < 22 then v21.val else v22.val))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then v23.val else (if i < 25 then v24.val else v25.val)) else (if i < 27 then v26.val else (if i < 28 then v27.val else v28.val))) else (if i < 32 then (if i < 30 then v29.val else (if i < 31 then v30.val else v31.val)) else (if i < 33 then v32.val else (if i < 34 then v33.val else v34.val)))) else (if i < 41 then (if i < 38 then (if i < 36 then v35.val else (if i < 37 then v36.val else v37.val)) else (if i < 39 then v38.val else (if i < 40 then v39.val else v40.val))) else (if i < 44 then (if i < 42 then v41.val else (if i < 43 then v42.val else v43.val)) else (if i < 45 then v44.val else (if i < 46 then v45.val else v46.val))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem vals : ∀ j : Fin 47, values j = weighted cfg (primeAt j) := by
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
  · exact v23.property
  · exact v24.property
  · exact v25.property
  · exact v26.property
  · exact v27.property
  · exact v28.property
  · exact v29.property
  · exact v30.property
  · exact v31.property
  · exact v32.property
  · exact v33.property
  · exact v34.property
  · exact v35.property
  · exact v36.property
  · exact v37.property
  · exact v38.property
  · exact v39.property
  · exact v40.property
  · exact v41.property
  · exact v42.property
  · exact v43.property
  · exact v44.property
  · exact v45.property
  · exact v46.property

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem certify {i : ℕ} {a : ℕ → ℕ} (h : tested cfg 47 offset i values a) :
    CertRow 47 offset 135641 134400 i primeAt a := by
  have hk : cfg.k + cfg.n = 135641 := rfl
  have hb : cfg.b = 134400 := rfl
  rw [← hk,← hb]
  exact to_cert valid_cfg odds vals h

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r42 (i : ℕ) : ℕ :=
  ([0x31b5e266e8a53a60d36442eb4fed2b32d8ea46c0a79eaa941183c8c81b6a3b21725af7e9c37ec8d7043924a6b1812bcb1a58d90bdf9cb4d90843ddc9fecb894a03dcebe1be3075f9aeb92c1b5bd1a49d8bb3a66197cf2d1585d5d423e96134b1a07fa890d8241f6bc64a9e15b997b82def5c03eb336a6208960e2949f75638dc07222f9463446f749c9311efb467019623caf946f2b57f53943d38d31488b17955a2939d0c5dbae588c4fe5f0f7cc7ecdd1010d6a923ea911c7b97224afa78db504d025f919abe8335b7931732cf677f69af229dc0dc6cf5d6ed3e3b83a0f35cea08b512eb4e3a171c51a4bac47641f1a4dd868712f73b6112c868a16047f0ea70ff394d9a44ffc58ef9ba0de0d47602d53b0f6e5060b1906d4b6b938182df3b70fce3441b97591dc2b709104a00e02fede5189c51af2cff1996621a4ea810166b6e79397fd38af9a070283096b6aadc8a1e0e0c446d1e70e0400b264d97e37eec539145d7b0c,
    0x316ae91a2f7ee4367289146e5b3d3ac0b8b82f3dd2adaf6931f5748e440171e303aab9fefb6a6ec46955c418492e2f1712b18a0157c5cfcbd28c16497651cf25a9acbfc49f5e49fc5983902f99f1d40b2d9dcbcfd89a6a93593394dd7b43e098e001ee5cf61e4cf1ce194821e6faf9c194f3b3fe4f7d732e129af1204229b30836a208247d1b1d5123627e8fe31b87749c438846da313a790f8a94d593f42a8569f24b0d18888614f4bf3ca62bd5b223cb2d29219ea784341f15e5469c8912751ff77ca589f269678608bef9b26d3d369c3f7a6acab0cee2780d6ccffbf3f81c93f7a44445bd555c21dd17c1f3e475b2ac867e227b0e5e7c0ca2988ca113478c83eff08bef45b75ac00acc1e4509e923489b6cd47473cc7796edb9c643a60e8e46f02e9ff7bde3cb456b1f572bb51cf5e0d646d914257d8d40da9ac3272c69e70aacffb3c3b29d7bde2df78306dc7e7d817aeb35b6fec4dda4ce3b63d5841038be16f8bcc60a3,
    0x2d3a1f982331795d0f4e1ff2a9071a3cfaf7f54824af3ab9516fdb9bf2d8b5d0d8fee68af733e4d58fc1ddc393455725627f0b8eefe2f8184afca856fa3033583e236b3c8b16e45ba706b3391e03579de294992ccb2ce1cb3498cf5b9349ecc0ca83e59cbe7e8acf17eadd1c95db592bc7e27f25bed4d8bfeb555d905f9810f715d84e383f9f36775b8204cf55dbdaa027d179ae15beccd09ae544cb13cdc4aa5c509dd7d639054653c5cc413eea51cad7329026012f13de8d6b14206a7be85631980db262ed7e86dc1f3b1961fe1e593dc1498e1b889d91679db1864c1a34ac885c5bec035247de458b90851d01002fb3f1b90dc203b13b7dd0bb13a3ea8e047cbb8654f08ddfeb6ecadca12aa8c16b4687513b82edb95cf4420f8c5dad3a513b88f8806c2b5a7622075f38978c7b7dfb9e5f83c4553c5564dd1b648d6861739bddf56a726d082f7ed829f39da12363c46be563357bc1caa9a245373aac3c31c8dbcd98357ad,
    0x3181f1798df183a62dfe6ae143e63a557fe7f679886923710e4b704384f8dc6cb88ff4d018c3f8d342f5fd06be889e6903409c4280768c4b5aca291bcf60bf19708bf92a123cf8f2cd9c42fa5651800f02e2ed2829fc474a05f1b02a8a31353d6e6ae4c3b108953f4028689f08dc7901eca5735ac116697261672b5de6eb3b504b81e7c8340ca72bc17fb8d206f6edbf4b23d2e966cb56c98bdc7a2a5b71f04b9d81234523a29060e8c4ee192ace1a4cd54b85c9ead0c1eaeda9e6daae437cd4b3870e732de217bbda2db5dfb8b05faf251f40001a70939c09df97c1002c59fc238ce9e77295b8f90a5ed7d59a2b5998339acd999529999460fef8f26248359d5564031a21915a3d7dc68ebdd80200e69d27ac411b807685a36c73cb1a735ec6d0f4af09a9c708ac7b5dba6765624d7ff767824c993ac7939fbd1f88fd5bdf80a51b0e0dd21ff721bdb619c768f44db4a5564721b9ebe98dd737c0fc5411b0e5be8d1f958f5c0,
    0x3158550c58416d17582b066f51f5d15cc3a751df53445ed9a4fbd7ba5eedff93a26f98cee3bf86e7a0ea111a0d17131a2271dd4a610a4f3cda9dae0dc1aa2ea0a7a0965b0448e9738cb9a384a5f37bf60a982bb03237bbc8ef858436f4346bc997060c424be2231f5bda68ae0b763d103ebee1a0c40f9cbb1dbe6139acdd69bb0aafe50530c6fd89fcd64615d32aa7a84db4c09562488e33ed24c7aa786ca3739cc8211f762e6067b1c072a9f89aba78455c9654640e11c8e07fa16ae76462105098566e8a191f8b4e51887715d6e690816a8d3f866cdf01be92891abd49e6979a10f9d81523bce10752f88d13f36050e6d1a94d4693dad8f6a13dfd9db0aa9ea038cffbaabb89eb302e2585fb8a996961beb6de8c2f3ad4718dd302f9141c802a80a51cd0c664255609b9d8dacfacc74482e491f7ed011c227cc05b83f7ce508fef7a87793134fb10e9e712ce2d10ed1e36f213357c024019fa52406b3f68adbbdd5082a231f,
    0x2dcd5a81eeac5d665855db4f1810a96f39072d22f46aeba0527253ed191f26470c0267306998ee6b836bd8cf50439e88575c0712e1bdae8b0d74f6eefd93f3619fd403f5665e86441ea7a2e9e2aeeff89500f89173b500b79579a56548ca253ae01aa14cc6adc5e4f790cb43601a2c67ffc23fdd38e79ca8c4af160e7a39f517de7bd3ccf80fe6399f278d23fdad8cc1e4adc683bd828455e747899812cf2fe9631e25c76be872b56862d705f6b9136f959d9a009979c5e07c6b3975db0a9fc6821d323361620b5a3aeb864c1d1e8b796565c83fc1f3fea9e63bb8608da5e064259b17ec2d415a065798cc0ed3ed0dfd9deced58ce0b0e1d4158f1124930bc6c366d0ed8f1dbdc7da2b4cc6475067737858b83b812afe848fb127ba813b66910de56898f8c2aee126c32cc2437d7ee1d325aa8ef5a21875f3fe27827729815bf8d3bb6395959754faf6372cf14447f18dba5660314cbe608dfc5b0f097d7da9c8429ac5593094,
    0x2e736527b898c167f8059f6da83f9857fbf277f19ef3c930c2884a1df9efc3e1f24ab3f964bab68a12de6ff925df5c2934b84bbf1b72bcec7235199483b95dad7e3b07dd89df9bbfd20e883045a27e6189b850670c6034a63ee3a33e060d8d39f7c3e10d24d0046adc87a5386e96fdc60af60bee883906d9e4c01df218797e277837a6c1c02bc9256830c5a541b7aac9750121e92a41f239421b3c25717352e107ad2bb4953c179bd34cf70023e3fedc24704c5fcde0b920a6c7193575a3bc9f3668623e157953af630075c69b969ba5c0713c4098e83f46749f4fc86c2bae7d7ec487643d10c5169747ed1e93484ead702f7e244faae396bd99266ae31e911a9d2ac2a1bd2b30ddd77357823cd1a34a3f2f561b48290fee54565226f009d194baa2e6cf5b9701f2029b7afb5d90d4c553e9957ceb2a058dba20270889a28a86ca5c0fef87940c5a0875298df3486306b04b48c71f7ea702f0344f8cc904797a57713a0dee786,
    0x2ece2006ba390fc8f8b817a87b6ff3a7ee4a9693ade30760fb289cad828b02dbe874ecdc16cebb415ac77d594d9f477523817bb79283ac1e4b13bad0b6086d4620ed597418ffa55c9c9f673b5de36f4bb1f95a1fa4c96640191b19d02b9792b0c404511eeeef720eea7a5317f791e381022f04de2a748dc22edbba391a1ab039446cd8778ada3d895d6ba574626b5e88a0f2273b221b3700ed0d41205a26736f9d0b0dd18262c77dc83cd0acbe8ba3db94252a88839af0fbdecd189247ede1264fab12ed7959027b3c284ca66bd1122c785280d8a333610c539c0bb307a01991d4e3b1db7f44568c0c39329ea5cf44264d2693fa2ef37a8309e6a007f954b0c24f87aa0e80b4efca917c9229005542445187ee8cc037a03f806506913f43e0fd85e43323e09a90b0466976946e64afb5e9313e509ac48806fb7638f28fc3397b445fd3fa591d501403aa60192b90262664b2cd7a57c4d9200763708e5712435e3068dafbfc985,
    0x2e0f93efd1ad65db7b68ebf1d3e0dbe3d498db9e9f1add5bd99fb892740a5a01cb3ff5f7871ef5bf4137e7ae3e5edd8062141b9bb1bedf42002e58f7a91890f8d28aab1749b23579651a83ffba3b1ff7c993fe29f5db7ed1269692cc23959648453f6a5f49c8b12f38f7f730de6f6ba774fd4937389b394c6a89903f77ecc010f187733715abde5b1c79689c9ab12203fbad7ca442b0e129ddc2c66c45c9f93b2e4b0e9f5987b130d475d6dc0be843d5a40ea2a36633c4aa5614cb4dc48d25d607db1bc735fd09ef5002db615d99fe3fda1d2842bc587dfe3ac73c8fa230c72300efa8721aa0ef96183059ddcfa4041d4840f8cfd8b949533cb32127cbce17cf74d8a37d4898211e3243a281b09711d259e19b09033f0b47154a2e62f4ba7182ad6931449d9f6f1ad9b0b208c2084887b68bd65d7bfa5664414caa162b9875f001650c4b528cc3db2888adae1f3f15d17098a26982fb28a26996da19e1009e64a9f46e707c237,
    0x2f20c90765e569ddf26dd79d9a5a063ce2de9c95665c1e1bb4dcd2d81beebba83670f252e6a60cad040ba9498c78e9c707afa089da903941862459284bccf22272ae67c1900788a637e798b148ca715a4402a708def4f5a0dcaf34b0934d53fc5980e34052e82194d29a1f436fae964269c317c443d001d74c321566719048bff860300341a0ccd598781121e0798b049939119098e223518d38ff748d3ce1f3299da0990ef1ec828e5b7fceb087a5dcf6f4380968071aef773d1342afc00b99dae8c39ed3f78abfc2f60b1a64595c3f3baa10dee43b9e40fde7d8195905f6e7c07a2c926ce24e7d8de72321caa1873ac1d5fc1895cc957e2c2bc4edb93eb6cc99be4839656d4e5e9a8a08830e8d27e1ff2cf6da083091b4a8da769549455584c05a129039d8557dca7dc310ff921b67da5053f56a85811c785d4488d27cd869c7642c0b502fa693fb2f3a7ecfab811fec4170d4d2863c1dd2a4fae26c29323fe33601e2cafa5,
    0x2db6f95a638c0fef50a2c2a29dc813ba92b0048cf19299ef46a6a296df10e1269664cdb8aa7936f16fff365ffd29e607cdb50c8cb1913e28dfe16042b780b8c5b74be7c0e80daf1cf79a57fdf530bde94a55238675dcbd0ae26b3863c05cb452d321bcf4eda366350da194755c3b55843519f37cbac61cca5b3f64abc2910ea05198e3e5035980190b4c13c7a9eddc297d778c3ee59c1116ef4ff94ec226b6dad8c93305fc9ea53e16b55b00399fe2683faa60a6a46fd4d0934d81edc3334ac59cd8f482f8a06beb07bb5b752112e9ba972dac4e2f96bf715fd831a9b568036e80ba4c254bd4d648effd45162ae7f1e04f369319c0bf2db85dbdbad5ac30626ddd4c5a6502c28cb95996d0d63a76fb07c3f5d31d665a4894a159e4073cb9a729b1cd685899f017f97f252668313b7ae6f033eedd1c4e9c1ed10c450da37d8f30bf0ca92558f16546248133e6e88202f257ec5e2844012adb560a9cf5aedb1a7dfcf493f2bc8eb,
    0x2d096d05c9716c4cd9968011eed57096fd8e24a3b537a6c0a728edc3826439551cef1e20c39def03400a3e2892e78234639df134d7af30fd7ff68949a5007bcdde258992cb2b8e49446f49cbe60f84b35a9fc65c6c03b50a4ed720ea0bd2611d4c40430d260f470cd4bf1b956795ab4518bda13c52f0b953fd00bd04e0f6443af9a531586af2faa383e24537e7a4abf95179fa53eb27312cda74c24a9699e6f9fc05cec16169203cb359bc94fd0dc8da7a48da215bb523e664538b669ec95882e5a8df4af670b731c9f96ee7be6a283f437421719db674ae89cd7f756e72d03f9e0e9b7f44f899d2e9cd178504691f12d84ebc719d17e009d4842435c7fe0d45cfbb24bb70ea090486fd86cff6b5004e23e7865ca78968eece09071ddca65364bf046208cb00bc748bcdab2acf48dbc56b479f26f70dd512040f86ab97c7dbe4db6ccfd3accdab7b8cf08fbfcc6c67e9ac7bad81b101ad12c6d370b52c7a7a0bdc56007d02c76,
    0x324fff69f3364b8af241e621632c9eec989f25092bad6419e471fd9ee89307b35a0abfa195e63246adeca1e1f83907361737eec823e25e2048a5462ec2f57a872bcbc96b627c029b3a52b8f0bc4149a4e3ee469dce25cef3e1cd7d94f88a7a71f0c6da1f053fe1211f23a5818b00ecac66658d438952606b479addd460dc579237913d55adfe232cbd3e44726081577d3fd8d92177df3e2c3941c5580332fdb3dd073626b7d612969b481471fa08a6e258ab7a4af7a0018af036d70e9aa8411ff6a7ce2e0dd6a527f96c0f18a717e624a30efa3d990338e9e20b5c94bd6cd19de8dc3c43fcaa86eda5c938206e4a4929652fca70bdd6c2c56eb9958490c0bac0f0c552a711426be001a4b67fc4d59a2f5702328383cdbd57c414021333ad2469929197e76b735582b4c07e7c91f9d6b8558e9d7230df656d2f891f57c93773d728bf4bf4a0c09a576cac8aa431130f4f7ba9d01865e1704cbf28fef7fc04b4c1277d8396e3521,
    0x30011ee35eb151d0b52712b2d093cb0393cea25ed659da5d90554e8ecb2ead99f0f221ccf60b20f9396a143eca156213fce8aaf8ba01b496d6ea11d1097439d45f7db3598d1ec94847da5eb5e57fc2b537c827a4af61947aab8d6458dbcf160587f17d72bdae029fdcdb7c85c05ea53551370fbea29cb179d84ec7bb6c8961ac983a2026011d06bd7d0bfcbba6c6130dd62cd75440e35e2135900c9ae03790c5a93cfceebf35a16d37315b8d3ead15991b48520fd33e6f695204e838a89b2cee2fe91ca7401a04abda97c61c79d9844991890b189f271b82fa111513c8cb954e2c31e798896d7291454df84976277470c9db29f32b5fe8782695796a49123fdb6f2f04e3b9e60d5992677f71d463ac78de4c3bbebf55d274fb3b7a2d7da9660531f481a6c3ed6c915ae13c820945e38a53526489a1a2f9838d4b311e580561641e8577b2575319939456d9373f01d3445609af2974b48887855fc2fb939c98266c5f4eb20ef80,
    0x2fe583cf8308dcb9ea7f6a5804abd40d8a7b9ccff8ff89dd8ec42ea3aebd73178a03f3306cecaea0565bc6408eec7dee9da26d6b6815b818853c2df857ce9179cc570c4ecfb10215a1d594405145260b7ddf370d8aac1c9f137a4ff2b54c63d9c36dccf9ae5f05ca72a3082794e9f0c53a77f1f6b18891e6d65256624febcc2c511b24a1ba98d9b38cd7b7966cd46ce37b9e418fdbe046fe7aa643f10fc4ee8e88ba2db010b5773c1d40bbb14a2d633d5196014fdb1ff9761191119187bdae8d54d3dbdbc9d3736924f1487750d96e1739f2abac81def93d678c5ded8153a3106af47d7999d0d245fa25373f936ddacbbd0502821d06e6d1fcf96ceb8bc65ef1045c7cd822e101e5af30be6e86ba067f67510cdfdefbaee27267125312909e99a13af41d9611c2591a286cce69d34fd0c0bbf5b1372740c60a06b6dc0455b468da8a2c240d8b5e0f786ecd3a3936c7196ceaaec932b07d661fefdca9cd281b769659d2c211f36,
    0x308ad2a1b2c2c0e35f9803335ce46047fcd29ccf4d09c13b84404e8a59bffc851b8863a90f266ad7aed3a72d672ed53f7afe8c68a4f36e0d5f77d563def68e5f8e9e21f1055cc0d84812c9163525710cd64871df473080d92ce41a845a461f5ce31a535b10eba5268c92dc1f245e640d352230b7dc9c66bc149a110d7fe28ab3af362ec1d590a1bf60e639c1e2e144e0eea1d358be44a95afd2856622d8336c4fabe29a1a19a76ca5aef3b5956088ce44470ab3e5eec0e3c2c42f0eeea7ec7c85f9d68a6a6d087d4e6f0cb6b5c10a840268f65d62da4fd954ff6f9426602f08ebef6d2f885b4da95859451f45406a53eb0fd2f62eaac64104071e9325460a3f4699cc5cd4d1a3ce6eb1a510a292e9a4bf8e4cd0a9188bd2c3c6d9c57bcf4defd9c28b8a91186db7c07d606810f1c860ee4741dfa83540baa32ddcb93fd53c8d98c0295858d6cb84fe8580c4830ff37c23f4688cbb02cec2f73458d2a0a11925bc561d0568df09,
    0x2edfbcbb13dfe9da91077089c73c927eb3174c2b62ef032b84548668658621fde181cd664c7031101e9ec742f9ca869740dd2c3dc83e01c6ae292e78df68b8be9497118a0bd045f4347ce87d087da16ba29cdc04249127d2aa98c54b305038184149e5b71dce23d0a3e4705b7328948aec6125176835622c3367f9d9ef4ad6f8803dc3990365b0a34d4e02162841c3f4117f716aa62aa198df7216b904f4d9d9bd6d401ae03236eda5a5dbc68856fbd34658d0ce07d55efada7bc309dcc039d372ee0de04be03b27a548fd108605e4ed5f71ee003754eb919d56d29d1113bcea88940bab4dec139657e9bb078d5f663cf25dfa5b14a9cf24ad399d29ea6db4eacdf3bfcc24335ddf443f19f94e632fddb8a650eabe2e4b4261390abab921e06ef2c5f28a0ce27328c851e3201caabeac779fe946fb0192f410a66529c4b35f7221e6e486e57493b80d44e2adb230bf83dd1919c32a66327b5dcece3cc8f1c95fd210eabeaa50f,
    0x308d30bfb8c95720df13003897e3018a4b7567a90633640a956c33c31523a2dfb4f917d7eb180c8c91431cf9b1a4bd51fce30c495f23a53c8826b8e2a0c82e2efd10f763419aa3d73e57da4bfd75b8641623ab0e32354fbae4422c448d8f8d9aa9d9f3e56bff14042c7116e6445cbc34176c8d4b19410961665b5953c695748425311857597d445061263e34f0ea09930f0e553d5a154cf38a03020ea7b5c7996e4e3a559bf49ee72a108c30d59c97fd9f912d809759ee508ef040085ca12fa4d9ea4bf2068d44977f5befa925a69f5265c987775f9a85213d35dc541c077727c7b5dfa963990c18c49937ff2c039445b4895367e53a26870cb1dad10a15da6dbffd64e680d28dd277f6857d9c5a86615cead86dd2d880f53268f22cf4da5aa29c9afc7b6c7c2bce4d76c0c02796cec9f5bde1d2763d26fa5ddac389d438b3b56c9a4db838015e71c90f613484aa44b68c479013ca5ee9f2ab2e967cd3fbbd51aba2e9d49831d,
    0x316642f71a2ae093bbd1e1611c6cc67b3101dcd1ae62422de83a31a6a5bbae405bf1e22702d201aff50fcef507b0bef1ad307d508df3103924926b366779dd2e831e9e306eb485eba405c508c3d1b106593db61a8b646a301be3b6f7421f1b8f76a4152d3790412b7231316bd5341df70528564a705c1625d2ad814254663ca8cfa7854bda7a4f535cee1682176815dce1dc34e53c6c3da9e1f9741f09e180ec29cc5eace62772462ea0bfd467505c79e0c4e7c330987b75868c6c5db173d20ba588faecf0673d584350b961d79681ad6bca882079f59f02a468a1f95e3c8d85fbe989f5eac355dee454cd82be89ade3b2ea7040c96a06b9bee2b845a100add8c4bf58c0c126b9cdd8bc08722752dd3c7501f092021aad95a5a592d7ba3ec28d920d306c91f405d71e067e220539d809444843447b64d94b2b48758c10470da3a0f12b565116bf57c3e2d7b86329b6e38fcbf5e40f6169a2bf3a92c15d8ab77b789547a001e6e,
    0x2f94746e9dcfa98c883f5fc948d0ce7ae36cd625121671af16cdcb5c3726f58f09178fd311afc6ddf6b5f852654899d4a47baf510c16a0cf6cfe32cf8a8fbb74210575a1cf79a139e212da8e3ee4b4113539d02aa5fdd8ad593a8e2049b6330415f76805d6160d28d9a75f05d4653144acb0b4f41052e93fe562dc925f3d65f2ae035ffdab1c8139f3d6e3f5c84082bd692b5d016c00bda2adcdf7a71544f527e9eddbdc0f10d3f3303885a912ae68bdb94a77714eaab8307c5103842caecce628a37f3e34f5f2f9f15a5cd32f44cb91c2d03ce1931fac71497ee4c2c5942318cd26b7417a644f77f96a5e546dd0ed1e4a36f41460b9ce2770a7d83b6b3639d82d4fd15e62c975775ec3a87f7a2404c170040b9bdb8a0f18e501e4f8a2d6923e8d659a9591737579002bd7e7a337bdc197a39505de7d605a60c332945a34d731f6002403c1913e4cf258527e45f9e8b0436dcb19a8773de4c820e58aa468a7a3253e933a10c83,
    0x31a0ad7688e5bfe43ada6b8359e3c16a9575829ac8567c393c45db3c546818fa8b68224ed39c3e029592a095eb795873103a054d5de8896e041cfa764b598eeb3f899b47ce04608e65338200c23dac7b239c97e11150bae810addb65aacba2e3b5d1f08fc4265be5d7d944be713de752cc8786eb8d2bb71e04899edcfe9bf7cff77cf2107339a78939b44af018ccc7a100b259c831e103a6a0007ca1763af39370a8dcfbfed727d18b83a5e26979891fabf7903292b5b8dcd92a0f062cdddf68aeb69e5b8b99f6a3192e6f142fc25ddc47ecb322025d3b3f7091f1ee3c24ff3dfdabf2aaaa4f4ba2a7f6b1e05515a787d8982a7890a7cf810557f9dc9c94554774ed0668d098270e08d9222fcedf8c8fac83e5a61f7e7c2c3f8240b52bb1a78a667bcbf70245deb1e04278c739baff7258677d1a1c1bdeae06a777ca3cef667cd69fd3bff824c09025166cd300e6c691702f83bd2a8010716ecb886993b4bc87ecbb745bee723,
    0x30e93e76ba72f4a7c6b95ff99184551487188c04610a67d9701895a6e04e20486f7a905b4e856ecad13890c8889a9ff283f721f5f8434de4ade89ccabe1d658108a5883e36bc7bd1614275ed6e9e94a5a70d76241e415f33fcb5a6093f9e98facabfc7ef2bb0f74ab60faefe089c86122a3d3bc54c705f86d704ee9d7a176281ec6e1e7f33dc5c491bf9b1d63b360eae9c4d03f9171fdeef3af3743eec35b197f786462f1a21ef6674d00eaf0d29a2ec4d10b2249927bdafd212a8af480d1532e3419b9afef4fe4f6ff3e4640b8b6ac1c9f2b37919935cdb3c684187f320d62f286dbcd5d4fc29656b2c79551600a7977a0ed1d7443088a1f1deeb7b90feb73c9b742daf74794c5782c7629ca8ac49bde644199679d7c2746d6fbbe6d51d02f7ce37edf357d928e6842f1fc5fd9b53310205b1d959e8598e23a129234d8d15f369aa6f88ce17d61fe57be17e259e2399eb8d317343699ae97fbb5f19a7ed0df47d8abe3e098cd,
    0x2efd7a99de11c07f8f4fe923a8d751aa01950e4a5dbb8dbdac11b2b9712e1f788c762bad4d0e68466fbd250ff986aaba9827eb6c5b5ab90d7e6502767ed98093ec2a1a3b52834e7507542df2a076043d1b4d82fe26397a9dab91610380bd19efa8715f13547367e6ef9800c6858ebfc82ddb409c516db55306e21eea25553b60de0ec7d7531d3c181da47e31f403caba0b316d0021c4a364f8b849bed0ea845d1f6e8113ee9cc25b3a6360c1e223e6f4b09bae3a9c9e01d3e52d99ba35f57933255496f26a50df4b39d3feebdc10ac5755a6055eb3261e7fa3f9ebf6d668bef3a2412c2ef19afbd05d2c4f80f729f1a3249bb4ce4de7114344524139c595da7644576372b0c975130db78d92dfe669ca1c1cc8321a45a8bf081f7dd8a56cffde68e9bc48b0eb2fdf7cc9bfee1582af07ddac3bdfc37b6184217b2028a0895b19472a370d55858c807821761deebecf3c2746f535acdd06f097d87d055032080acadb705d1f57e,
    0x303f42e4b243dd8ee27c9ae329357f838aab0ea609f2aca7da9ba35da7f5b16b421b00e61ea32084365e70aa77c792625e9c6663e850496a1af8cbbde56d29a362092e68c9f0761934fae721381419b3d281626949bb4466f99a769c9aa13fe9df3a1acb1827aa1aa2b4969c5b84764d11fae20877c85100b836df344f6f08ecb867790244ee85bc81bc67d3075452337fae6b40eb20e9697e0df7f3759c85c2a2ab15329d5d4a8dd139410a766dd7e416837440c4c6993997d2d58c1e90af86e44aad3600748dab2361ef0fc2679547dd62265fa745775d9be7f125812fd450c419e9c7093ae83b566192bf68dbd61323b418d4d8856a29e6ba5be4a73c64c1a4c34cedf152f01d5a5fc8153c19affbd3e895f9f8d3caa9fffcd16afbb9ec4ff5ad3b37f538f4f355cbebf1b237c8408f3b9de1028d69cb78d48096a8cb16381b2e9681b55eb3569c4018c14bddae91ccccf10446a459ed4bc9ea35b917cf9322c0941551911,
    0x2fe4dfab6c4195a10d6a82c79d2bca236a7019fec74e1261a49a227108ef989fdd2c2338efbed8b596e7c1d963fd90480ffc3c531c08fa6eef5ecb30e817987a0580c12a18179a706c18ae046afbcfc1bf1535bc429f23abce3c3234de7b56f0ef0ad63483e23371fb36aa741426d80f509a7aa2f928be601d8238c4f2be3d7fcc4150fdf048a7b41864424074b50dd9b785ed506785a62c5029f2992ea59b42d09ca90836e0e7371887e64f18cbf2d0c33ecb59d0f154e4a27ee266040650c777a33e5d7b165ec336878cad5eb591bccfea76a7ba8fcd1cc2e326123f47f2c7cbb39f78e44f5332719bf2c75d1bfa652e53897cf64ead941cd4b4c1e715902ac6123979548d4912d7e349fc6afec7ee1a34d8ee7568a95ca4900b0144459fbccae0033e5dc77912b04ae7e441f6545b02f864f1b5eb61489c341fac3f55ad48108a97bbbaa3b40df055402856cc09f383a28fbc0e97f17bcf1ddaf97f6f50048d12fbb4226e4,
    0x317ea024a8fbcd0018782badd552cb7da05024d43bfff9f4348bd51f9f442921e6746c1a170c0152e0fbb54536ea2468f849cc9e59d668d9bc62637854845f184a9b60786f52fac71161a303dc124bd8c270625266af9995cefede2a98125d40401f0cecae82528d96509c005ceaab262f65aef60de908b689ed0625c724bf39d9ba2d96c7bef2c67349f4251d3e33ab2e0bbdba7cd6b1a030c3e7c87a73305f214d1b46554cd6d39bdcc1698233e03300315194c6aa833b24dea512fec379b3b92151977f153a9384fe0fd604b71b7872996b50cb450076ba0546d14ec2248a734bbc60cf0de7a199b0d2c7189bef736b435aa96adbc1b458bc398f6e96db772833753da182fe03427f505eea9e0a8ae2777c0fb558392cc2e2d7273d67743693acd6269a1a7cccaaf711373038c550f38ab97ce98f3537b7f8643a5410c24352cef2cbad3a516b592da78af5351542a0ed14365cc41dd5052585190aa37ce21d981a1765d64,
    0x3206d87a5b3a80976f0844b3c78525187caa3fbabeaa36644441b3a9cceea3e053ce53e971e2405cab475a46024cb77f7ce1b56c66aad1461992222e7af897f57967d45384659731205ae5703075af0313bdf6e5f05ce5f34ce19ed2c18e3746a28d3585f0c3ac44b562914ffd58a0fd3ae51fde55249b920db9595a2ba3a119e0997ae49870716b8d0f7bebe91fb230c17649e96771b4eaa78771139887b38ec4605cc5c485c1839a6bc739344a3b57c3fb1babdb2e13dec11b9cb6f0cb1a13ea622b110dc02f3c274fb2b19eb84ac91113547b951f0e8b5ad2e1a8df4e0347d1a45aa9f7058736bc7e91dccb5a8bcd45f31823054018d6bb076d70e4ce4bac9423fdfef2b907d81724222570344f7106697f4bc7e383abc757477b71a7a04871a96add91f7729c0402549a62da83fa5c9658537c7cbe775af071175ecf87a025d1178f45d77b7f9cc3d9ee4ed3aa6ad7b48d1ff6595707ade35a86cc1b287b5d373557ac4e4,
    0x2e3ee53812e3668245a6e50e2753066cc7f905547d71766aed6729a5841754975775b1f673ac4b2bb85882d9f38caf04b62d8189b99e12762db744fad9cd0c1b7029b180907c54861121e7b39ab4dd3c83208c492ed748bdd33961dd9fb71940f6ae79d68c6217d3497c41804b8e87a00a5ff81a7a9f2398816c73ae2509d667f55133c026afac2c317fa4e6d6a7143c79469679922718003034a3943fa0319179aca9b39fe02e8ea08d669a5b2348fcc6971bf382fa3dd9551d0d35ee3ed23e6fe797b60ee33cf1afbaf50f7b8ba1818603dceca62f2b70ab447bd05aee5c10829940495cecd8de65d3de56d9d884cbafa42c2c45ff9492779891a4d4797033e460ac76e25300319366b8ba9cb091193951f9c9c7181e35714cbf5ad7a963e7271f45b1b48461c5e7370086d843ecdf8813d0644ee83cba7f6339098f6ce991570834efbd2339f2fab1032d68967c15e3d1e40017acd6d873c1db78d965d8aa28e754ad52d81,
    0x298296fa51b6db968f5603f32ac0306ecbfdcbfb0545f3a5b4267bda59dac3fc9a5a8be33b795f350799128536575064530597b970fa760d804b00d5fe47df70ae4f164bcd0358d001f7691660d3ac38a77889360cc9db4d5af23d7f6a92ce81074a830cce9faf8cd6674736d1ac62e12552a57078dfa61377a90ba6ead2a1b0a2a8137f7274e225c35af843c69c8d3c625d7a3247c93a6665e20228df4db7530e7b0ac91ca1958be2dcbf492ce0721fff91403b2527566dce753302368fff89232c9d1c453985a3c27453b82486b13d827d0cd424620f2523d67f27ac7907ec693d0e14ae008c0728cc1a8c8d45097fbb1a5e5b5143540c84ff5e2390d4ef8333ff3f5c4a45f47b02fc38000d59a920d05fe322c3d039eddb5b58afa59b0c56803afab494743969a3006ded0f01d9abd154f09c6d17d61487978ca6d6526cffd47cd88c7416af8a409d80b12daf1d4c547616b9c7aa9791a756b8d4481d2005d66eccf4082e9,
    0x2df4758902e2917200b7e24904233bb164a865041c9976c0e1b8274d00495434ef8355f536763916578f7522b794649f80a448abb5f04f8c33ce7b81ecd88f3aef9058bbc3b02fa05ca7c3603c79289ceece7a426d0f5dd7922efa65febd6bc732f6b3d02cb1ab09375cf3ea58e563176ec5def64681d9de870e5d7795345b5ab86b2d3be66e29d9bf288b9e1af56214217fe541df4fc37019d0d988ada539e111e59c6db7904b4072c70186119113072aece79ad6fdbc2d3c83ff4f0d8edf466a5df3d900f33ed3c4c70ab2843fb099a327f37784b1c3752dd237d1497a8c65f394653eaf00c7a4138eea4d6f00f3274380e211a536db2bd9f1a420bb65b68d3d6afc0b36f8447c22a23933c06aee53056c0020f7a31e4bd23d2b4a74aec6eb03758221a3de3383ca6e613bb1a4d11781509954d0e244ef396b46ce68f3d63107b8441735440b9dc283d07a232bc945fed9f462a3ae8bed5428f0b3aa128b6e93e666ea0524d,
    0x307ae65f07ce433a1e6a583976dc878f17f4febb057c051121b17b1b9c7d8729f29c43083756ba71d78b38b62c027242ea7b9f856e2b243281e0e3a7b3d0f5727e610eebdf7d7f49eea69e9dbd22ffcb3de9f859575a02c9b77a8c360757c9ca781ec08140451faf1b58391aec99de84ba26c89d1d53f2c47cf4443dd91e7b0dba3dfad086e3665ad2f02199dc394e73c09bb5de106be0760b748cc8249e254efcecacb5dcde64b1f60b70bef403d30eb8670b253183c37563a8f3df3d988f4b4e8d24d223864cc1e1f4b2a6ff517c7b669c7b9ca22b9d63c5afe60315d4afe803435c9127489f57e16ea71ab18b5e974580ae3a88bdd2cfd78ac995b0c7b3e3340a3957a05916ad7cd3a6160161d9c863a7289f55ab5b6c9049927fb3e7eba8b6f5e01dde7895a367480955663fe1e3d88574f7316fbad79dfd1e65cdbc30b04a85c2436bb54cc361d5ef1e4847f65f85033466bd97d0c7fbaea140532326ad7b58363219408,
    0x30c1a03b82ecfd6c5d4f7b9efa7963ecb669c69846dc2fdb1284cb2fe3c8af85467518c96014c2de1ce2ee0fc71ee0f8df3319eed94d623dfa0baab59f54976ba081a06c0de4c261d4e65b8e7f710933189e0366bff170efe484da7823ab91919c7d009816e9c60d315d048264ce8869502d06243bc64d8e2d70d6bd595bc356cde0383d5c0f258ea34e6ae8d41312eb4c2e4e33ac54c4c09cd1977c013b3b75a1e18dd39523a2c697366bef57204f1d4efda28ead076ea19e7b02bfd5d7de86cf4c55f9e4ef8ac306b31faad13bf2fcf63caa810bc256605b06d9548d3e7224a95ddd80122aa89547fc54ee11cf70b8c86b6e7f1b9d7d5791c516844922c920dd59f256baafb888e29a8188a52526f89c893c50f4b1a03ae3e81e842c6dcb4ae642eeb23ea6d3fe1d933abc3bc51fdac7f75176cf9671eb2a23851183e36f44db4ffea911b4c1066600ff9c80fa46ff7b07885c5660a758c435078ee05509b3a37621647b4ac,
    0x3109d026c077339723023bea42ea42e8ade3c09b583a2ec9dfee62bf61d3d39c02940c6740f71c53877974a9bcce975ed160eb3bcbb1395a695271db19819f68f0c90755aa6290f2069cfd58dfc1608ef8dcc7f91e6a346ff2ded81fb38db72623e8c5b12cc794fc89f9485b3bbd30ddfb2833dc6e20428f5b19aed3a7ff210b18b192aa81f8ad2936fd0bddc0f431c587ba6f60935821701b0d1b994f3cbf8c8f834efcd9a6866801a9b920bc8572b9cc7745f21975d52db5aae1eefb052ff5b7331f10fc2083fb939e52f7911c67435f56747ecc8dc189ba442b4482eadaf2ed5d60c0e4ab5185c1a3ee0df8968b94b5d8869b09e5ac4ac688d4d934f457dbda7f100842eabf4445ef17e1277580ec12941b5f171680f70e2781f239e9d9cf326b0536a5144080a0e8f112d2a8df1cf02a32bcf20a9c68373159b51748572de804c43f34ee905f21284728b3569b0b4c7504c34fd227c18f380095af3624678847aeb073e29,
    0x2f88bf4aee801dd6147f4c35b0398105bbfa9055f7c179e0b3034ccf5be384e4260badb6f0d12195303a4b326e6069a1e35594a22b9908d2a6176141860a10ba79be59dae56b25278708d3b3e513bf47e422c03b89b8f82057019753a5980c668d66d70e1715724c856a5876c3653f32d1ff69ad0b1f28a8dbfdd137f28214616ab90d93fd2caf7043afad49bd8d29b555f2bd2ba9dcaaf2e256bccf8bf8166c72a4e165abf7ee3e7df872bd85bdb2e609c36e29911d5f596a8c26c8505ef0fb94810d2bd07ffeefcd5c19f581c9f1cb11f24d08a1703b3348b26ab2631ea39472a85efb1d5ebe3b4b206c6b60b4319e02fe9f16b27e578f4908d6b05b9b96bd520b76b89d3c7d5d969d28f38d5bd4a4c170f52a228849bfea3a587dfbb6edf635ed0be642e55cda1d0d1f5a0893bf79218a0315339818e2946f0b202f470171271ed3ae5e1c5d6efbc9c4d940739488ac7d733e3f5be3e97dc71c0299fa915be256c342b7870,
    0x2f5506b52dc01df784e20ac790584d6160e388a10441e2898c2983cc6cdf28b484a4a4ef5d98ff83e20e6def53323bd9a31c8194d7789c89e9e07eb1e91a44c1fb0f17cf76fb9a94d63ce7a469daf3757d9bf45560db494f4f7fb4e6733a678df179452eddaeebf8c1e72c6d6a606f3393128abba1cd7a5346891983aacb9d06637d48fbc4fa9cb03d4e97409d546cd1be475c87fe49fc5c18367c4ade96b0ef9fc9474198f9f0b967d9f72dad1f674cb1535a2e2b9f19897be0b750ad99ce60eff7ae1167a374e13d8cf1ddf2e2afdc010bd501070ae53e812021236fe129ea377e5eb7311195fde56e6876de4f7589f6fcd381df9ddff060742e40732b01c7cd2563d452854a24197d75ef9cf3eb77766c3c3a20cd8301cdc564e5eced38123d957d777d85ab9c856eab9e22072880952acdfa6947dab1385974a55d8b16080a18e0cc65f9cceec589e042603a54c8f1a3577f8dc294c9d599a0fad3b264d3aa730758be0fa,
    0x2f310ebd5e4eb7dd1e97d66bcce851c84a0941598864e9a2c017fe1e22967786c3954b04fe6515cb22320d529523c41bb42809c4fa321b265320f067894920be269b19bda039db4a3e5a8f2d151e9104a95d6a8c3df161eef71d2bb2042171ebab6c5512e59e3f81d17f4ceb2c3d330375cab644a7966ee7ac0a7bff3b92d222fab7d48f4dbab0c56e8b0132a94bb24b0102ca1acaaa7105e17ac1f59e3641e35b057c1e804744a340d10293f9b727ad827762d213b99b758b2b9a338bf403f578ad5403d6c357a9275396893299eca7ec9ec84e6141b09990078d341aae188d51474f872d36a1ca4ed2453f0f08229ca12468e1a81b1143a6feb0910b5fe1786335d66eb150ead2e92385ab8f4ef7bdb9f8bc5e7fff0f3122bd6579dfb2fbeed70eb0a5e8f6ba744867e47cc6686fbac6b83a4d6484b59b6778a74ea4c1a223d56895e995007f83858e4d120b47c64d01032d59b2aee3babcc378e3fac3f33c49fe84437495d,
    0x32a89d0827fa4ee96138cea30ac1c527d70adf70de5822477accf86c247dc3d5e1ec9061e5f7724d116114cb1fb0254c7d4561ed31db971f523929fda54e5c4e4429bc0a24fb3f2781663064036c4d441c80343608b06ac6ee048536ec8e1f0997eeb5e14fed6605c8fb6e21b4a1636b904e188bff3f2b25ed56babe47092d4838c756915a960619b4bff25f33eb778eb03f4a3b7f435a1d98759a0ed6f542f2e9327085f3d5d06bbb5fa027e30ea69d9d0d969fc88dde037cd600b952714cd3b72ac6fd8dc746bd5e0923e7a06302c62e1faf227d9b5604a12001734f248f063003f18ffa34a157af1591bd145718efdbf6f6680bf8b8765c3028cf028bfe5b454af5e83683e74be53baa0651cab0cc3fd42101b35a2fa19b4b6848002232fe8102611a00d440512562d4ccee358571a373f0e58ff7a2b47efbda0c79e052abcda92e94a7954a42a7784e1894642a8ea834b268fcd254b75d61480029f885cccdc7ad6e3d29b,
    0x2fe4733aac135363d09578e102c06c137654b4d333318fe986566166d7993b2ef355d479d3dc52470e752c553f2802d4afb09a16ec899aedc52dc3b2cb477a03a3f920076657c4d3ccd5e5e417a9adcf4de54d829399350993d898150b17fc10fb0323cde7cf0813a2fc3e736c437b4b325587319848c4649b5db310d12fe60eaf829fdf13261d2f77e4c2495e64481be1959c07db5bced1f2fc79298e8cd41b80ffbcba54a95d3fa0f52192a401db9277a6716292708dbe22c080ea5b34bae1f0f5453d9e61e8a43a5bac4fbc6bb7f2cf531fa62200ea02a20345b1f9dcbabddb33558bb33788645a131bbfa8455251cdd2ff65236305b772798a5747b07015c2c6f6208685b112a741325210e097bed6c162c44e44bf25af18ad5ae928926bfb86515fd885b1b686a7a7743a846a483542b30670e69763ec346fbd05f9df15c2163a3ef0128a3d11e5353e3ad752daca7ce3f926baa8c637d03dd4a52981e8e30a73b22935b,
    0x304f8839152b98205400a60579ebfa98692a5f774b6928a911810faf07679edec9673615444054f89d8ffb0e4301a94ad11c6f5b3264d58da8c44c43bf1ba5e2caf13b262b946ad12de9cce22a0e6432551d45f2f5bb3cb0c65a937590c0e1807c5ca1fac7cadcae59b0989877b9e6c6e93807eee980b3888275d169041c147cdd92a214d060cca2eec1ae8e3c5c5a52bef9f2364f5f06f33c3a843130a99575f7aeffced38b2bb5a84f81c4e6840e368531b77972998dfe2e8a454f4303ebe1f4c58dc546a22f2262c365422859ef0e3792258889babc94b771b4380cc24f12240a0dbd192bba288f0bb5d98a8eb7f71989e32e2b954192fdcfa6608ec4d5e5e146757fe7a0e4589ceb499674f35e549026b2eb6e3874d4f2bfa4de88a0d7edda8ae40a2ed3a0f9c57cf56c7054b803cf8252b5d66a2d80bcf520ae7e94d1a6116f5f2b4eeade7476071025aac90fc81a091fef1178ad2e2f1ef5efa29aa84fb40fa30c283b2,
    0x2c1e0d045750596662de0fb987abdc37a31d21550a2e146195e581bdff0bce5a7cf496a622ababd98c9fe371f769a364cbef751f2d1dfa69fd2dad57cbbb0b93b8680a9be307c81001ec3d5be5d33e1b30ef42eb4826a656aa9c103b6ba547e675a74ff5742599b7cf6e55469fc1c3c616fd25a7ba2ee8a349bbdb7379a973f991d3dc4c0b1f18b6c4286e9ff5fd4cb4822b74f9eca9f1b60aa1cc8d06b1c56b642f25ea8d30b858b9913ed1290008b306e3c96fcac8a8afa50763085396de8b5d43a4e1ce60a4669c775fa0ff7c2dfd93f4f8e8406802fc7581899183c58f4b12cf6b1ef3007e242870e6281f70407256d9d1b4d6c1e1eb8f68ae46aebb6dd6819d0bdfc1e2e861a3e02d919e52ad4a4bab7acadc27430aca084290027a36c9be52bceeb61dcad2bafc1933b3ff96d6f8718aee51b2e688fa49ab6b146115ec62805ba8fdd9f86cb03a5db2ac09324c03954d810c4b3d570eea94b9335a6daa920c0c6ffd53e,
    0x31d522ccbddd315377e93054d56015b8503427a3a16c380d014eefba389901b590b5d7ce69a89ae49ec2e4de58245e4ada59e34f32ba58f88fdf19a672de9f1e75bc6b3360d6c6c2c4997f8becb1a3c66a8ec63c464afb945f963ffe9f1df18f66e25d39395acec2206d2f0475cace75295d87b2d44ea4abee83de54106dda6b0192bcf27d4d051e3ebb272c90d3446e481f3d6c8b7cd7e16181c78f0324e0c7b6c29de6de31221b181b07ce4257459a835d278ad1189f613b19ab430ad1b92b2f7ea5f0f503265c0d143e865cd8c24e8223890a8da4bb3135f297a1c5f352b5a21e1a53411206b3785ec11b0b7f07c409fc8ef300ceea101d5a29d0843d8e52370798ca8ec1a169c3ecf9195698ccf58bd79c719302343817b068137682e04310afc890e3658b3295617e415687db986af147ff31c90d331a4cff48c4a8702aa8e90313e808e78878a72677c7e0fdba2afe4c3ca14f311be312cef4282a3fe9932088da6f07d,
    0x304f17cd8214051749a5d93328be0966c866db76c44a0c4daafc9dc9cd8ce71c00868d636b5b5d6b20d2f4c4b8856b0709574fdd7c37d5ca696947edf4d87c74b82288e0cac4f9e3fd94bb4ea4ebc7a4624554a27f133e6f10c990aa9a1c68c7ced12af925dcc835130d2fb9021de3c024ec92c10267bd1c7b1fdfafc613bb5ad56f1cb8d2448e5f0c1a386af1c9126d025d281603d29f130c7727b3ef4cfea215315fb894b1a00a0b606d5c73811af2370a5d95f1a0a4adb3fa590e8db581344ee67ed223c5ee96127396c525022647c78b36f8602018fc9b151436061351c5b12b6d44e981d3235572bd08d720a8cae1a782d927001359bcd925b15a5194f06d975c778d3ba8659e0082bffab2eebbaea338e726f7981e8477f7be0cb175e799ee5af6463d15bce120b1d46691d1fc908465079e53d34400b176750619c9c546a6f837d84a5b3b2c251149f278b5d17bdec1973b35df6e0b95d24b0e163f9048ebf3c7bc35b,
    0x321cbe026a92cede3e2df6aa90662e8a6de399386766e748b70d7f4f1e2d944d6550d436094a206045e1bf142f0e36256b34ba7eeb57e1610e184ad34d94fa6f2f55ab60ec25a73b34b83aaa2ac0943db8b962fe7b40789e26334235e885ce7cf02df25c615e23cc090f642296ccef9263a08d73d12cee7ada60aa71efe8e878048001882c57c8a70c3415cad0204dd9db6b80dcfa18ea453da1edf6cf4c71bf5374e3620249e2b31f7b505880e21eb911700b5db170a15caa4a669e84be0a81a9ed33826c203bae089cee0b03e8ca30228e13fa8b287ad6eb76c0fbd2df69f7d854feac52987f49ccbdfd61ab4c7a4f1faabeb35f1c71ae2f5c35ac8f7fab22905a0876d2d772af9c09cbcc8a4c89da59e30911965d29c7f826216942a614e1bb240bc40c36563226677c96c4f72ae91f6a3d76df5d43a36cc8e62537c37ec81f4b20df615adaa43cc56c43d8c3b695f2ebbe5aceddcb2b5802e8f9850cd41b257a2e9cbb5c7,
    0x2e9291438a6c4b79939df866b20990470b1522bc38b4a5d61a896fa67d2cb0e60354bc103d708f165ba490b62ac0b9b8e36c48b2b00980d40d5b2c151b12bb43171b1a1a82f4d0466e28447a52c0c713d8a479625eec9a22c16fa498f3c070ae143f90a3212afe75e79db03c6a84374c25ec7b49a7a02d922530c0c812aa0d621503a91d7d28b994f49202cd22d9c71e7208d135f04dd65ad8c895b8c9bba9617eb2b2065290f126c60f3d6988b83c2ac24e9f23c4c05979b439ac974deb020ebacbfb9161fac044354da5fd57f5138bc25b4d7e495669e3a58ee793032eef5eccaf9f817b320b98c824fab9aaa502658548f052bc4b49c8380c62f13a80b62fe6d122a8e6d94e38c871966fc118d32864576964d408d2e7bd487bc8f10f4ad8c9b41f2aa09a9e5c4d0cc1a76710ba7b4ab804be4df60d6171e882c4154036151ef9b2f1a73a844da88a05ea416bb89e929787e9f08b439a874b03ea64d5950b35df1d2a23acd,
    0x2e049be60689f8c3837c36728a4a78713fdc5ff65a94e9e8c4b3220e7ce97e27f7e985cc5d21f6e8ea342ea45b7602c593416090728b35b1222b94f5a458b1a665d23bfdc2ae52db74555ed471d0ea15c7080c71e85d358ae21babf2d9300d0b9627cf4678aa55bb3d677b043875522beab96bbe9444a691fc10bb73b3221eaf5cbeec96e12738093df708859751a549ff9261057be20006916b098b1360b57b11ffacb7411cc0da9ac8e496db0f031dd993daf691bd61677508bd9bbf94a7600f84d1bb5bb08f9c18a2974ceaeab9eed8bbcd02e8cfbfd1a39860159d37f9b6153cfc46bc3d60d5905bd7a8d9338e12a1fabfceef2b0e939c814379f933422a2e17db99b7adcaa2e9718dcfd64b2c28b1fae44db65a261ba9b2fdb0ef20731a7a13759a91d890a4c1ef44017f3c67c05c0f7317cadd41d20bf5b92d37b3da9d55fa8c7f5623da45f3ba325b7a7c76738bd1116189c1c0426ba63f43a7fc87c29140d6c73e2c2,
    0x2dc5e7aeb11a2fa0b75cef68da12a40dcba36aade779e142bd6c33b99dc902255a961883ce5d45d130cc6f93600f7993178deddefd99763eb2ef73aaaf0a7828a3bb186428a7044f084055daf81b62ac103c2171c3a590efb94e53081d123befaff5618fc90607f9db398369414a689df8ef54df1a8d64a948a77c54adcb5d86768598c70782eaaf3841c2e0a4e7890e06682a4e0e5167c9c8bcabc3b15c9a40ae8b77f9e1f172c0d6798d57efb53881d49509ae9b554f7f4657c75daa17077c9329305e86ddfc2487dcea4035990e6f0c52ff20adacaf4899de28b8cdec89b444d653353d923642d8a9d7a7a032b0a22e99f828ce32695d1bb94ff02ac272bd391a49678c425b4dcb204a53c73dafa01d3aee3c4dc45ce290cc637ef42a942c0c6561ced09b50270e43a45ac41aed57d9ef8f236bf2f3186c460d54906dc409b06247a547e1f6ca9b3bd8f43a644a3a364fe7e2196153afa4d5846f6b20cf1adfda3a3669983,
    0x2f78dd6d8f98379739d355452782d1c2f0d01ffce088901ccfcf505b797c935238af5b8aad0e5c5209c4eb8f290fa4cab59504ae4abd3d1ffa6c40e99a23b78871d30998392e664723e999bea3ec498fdd8bc290749071280dfc2911dd48e21b636e59c2ef3bdd7fc60053528f199d202a13c8f1de70dd973029a22ba9fb3ef6812b5f32f44d1df4b74459026ddd9c4dbed7b25cc9a48ffe72dd855982fb9c4fb086cda69f5cb9e0020b4ce9e03d7f1cee87841f0c8d14f442f29cb1a90ed8c8d2a2c3c473e80c913549e580facde8458ba00244fc8a033c0a0dbc1ba292582bb8ae76d895e1f1ca92a75444ee7f97cb4d9ac07c12df03e5c52208b1844c714d1f2ac6267404d4b2682acbea76444b2080acc81190aa18ecae97e3cd1a543077e9d0dd78c0c7fa8f9f7555527d02299cbd6a61d9135512ccd98dcb2fddc6c50278bc1c643fba1f27606d1753b15cb6a7ff2cc4cb1da4874d59da9223b1009fbeb53f8d4304736] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok42 : tested cfg 47 offset 42 values r42 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r43 (i : ℕ) : ℕ :=
  ([0x2df1645e5b61d48e81bbb745804dbdc3c85015d7d773cd1953ae3a92f65929f69af1a2d85cab730e75d6862d667fbb696182e98515db28b8222438b4ef47524bc1e78626870d27a9db4350679b0fb8fbec2109a00487df462c757cecacc5602f6d421ccc915ab482e5b27a26bfc14e8a71501e145087e8e85367e6be3c6d232353761600de583c2bde4fdfe8f29f147546e18606113b645286c92326bf989b1689112f34b85b757c2363c093febb30b3efead26c31906b21bb5562dbd4ff937f182a912b3463a7dd68f91d797feeac8cfb2e1b319c662db4a8acf5b0a0f1ddc9021d0b7ded43704cf08727628142d3b00fb81a8b70dc5ff35809d8f509fd4f0d3c652eb624547c3f114e35be0b9c8f99761046a45517e6f72cc294538e92a562dc5712d28d6843a3d95387177af470ae198ae8849d8c37a0a605fbc8bd61de4976485ced5aed78c3a011d7f7554b499fc13ac50cbdc8979c7bdd76f07a944523877fc2ff02dac,
    0x3335f532959eccb82bd8857613a3eb17d53be507f74d14e0387b759f6473a1a97207b955d8ca6860e1b34bf6ad227f7b8edf964754d7d2f6f385fe9f1262990f0c18d6d7d684e2b1362c2d3418a1c7443165d88d39c5d42c02465445bb2ba67c698955828f8c9fd85feb936da014f93b756abf47fd158735e4712a6318226d6b1d01e46083b8b0ea4a24b2cf93439db720759541f86632b6067923eee1ed2d08eadeae1aba62b4eaa21a3378c4369b8cabb6e67262e5bb3c15014c9a05d458287e4ccc3032ca6dbd054c6b58798e9ec60025c6b92c96ee35eb02f4e4a22902924c4af6014261cb8440baa98f2de8ffe2807201cffeb261787a31664106a035c4c48b3ffefbe428110eaeaa6dafa2f304404f42649d79baeed548240d84ea55b84798416bc22295c0785dd54fd8d3e5f0bbd2200dbea3fcca46534513a7fcd0ee189a71fe137b4c5ceed85b8c01ea80eaa6c234154e2c1fd169e7b143bb8e9366a2302223ad38f,
    0x2f3e5f99515f1735fc874070a2a523b667e0003b7491c788941f3c3a56244e4f9cf353fb57ed2c7f7a756db4148acd57d9f546157cbc1ceb44063661449db206f262ff9e11bc807dd399236cc4dd3bb02952ef6ce5744a2ba6083ada51e6353cbd0cb67ed631ad9cd3289741e3c4ee408ab5971526288678cb278afb54c96365b5cc5207450bd8a5d087405c797b26469fbed64c314f5161f884f64bff80930487d11f507091ca06bf5468b59249bc0db5a25355b9459e7f76ccfcb6f7f50cde9f63f9ff183f68099bb7a5a8b0f626aef65a29acf8ba2be49717ff14157064ee57993e92776c52cc93c9369604a644b44b021d110f7cf97573deb59169b57a0c1b08959b6603f8605b7a026675129d4774dfc934d6af90171d4056d64ab19b26835650ab204bc6cb1e7ade25e28ec95b53aa96198e96183b1a76d5b2f19c59c6df42963f528d8e7e293c3b3edee6b7a250c1ea3d7991cebff0f3d97617427a76296bffce67542,
    0x31827c80b1b65e4b2a32d87626ca8bbb97b726676c1bfa6a7d71e4840fa3f86f5aac245bf09c9bf7b6ce0316722c2753ba433cbd9118ca68f16bba82ab0739a73c406e8bb630c3a98907ce921670e9dd8153a839ec7426faea209e415539e4a594e08ace373c17f97c6cdb420cb44dd533c769d6a3a70e57eaa00a78e7043e3d93a3bcc2b3f9ddf4637d6a82e9858dc1b4544fed5927cac5b6b882785838a024dc84797d8ca87b6d2ad88dcb15ee528e7be84d7f1a6236bf195ab84c045b63854334a65295393841d339baa6446918bec540b08cef17d54f34a0f7ad576874794e25a808d77d43215661830d01fa8d8b1938c0865cff5b130aac8c0f78cfa0d04d082af4d2a1c573e5e2932e8fb783f5ee0cb742c9d3713e84b28f70a153d42aab7840999e9ea48c307b2dbb2106ce0d8846ed218a9fa7df73a9444a4c8914dd43afab48459bc03fca1db53beaff32da94846bf65149aedea7afe7e6dafb23fef01a8d5d1820f,
    0x2f95373eaef405597fee2445ce54d7c0bdf3a0768054b6d6bd814e6eeba2c027137f20f80937b60bbbd44b81f27040245d725ef08cd0abed2c8509c035035daf1fb39735fa51e3f4ccccf687fc646a691ce7b7b33cd9f88a0d492179cd3af83cbb4cafb4e0ff88162bfd4efac69c6703c4420fca182141234fd175ad655d7a016f1b83dc65c49a3b0588fe3dae87eba0039455357d721160ca554ce2f4b1792dbc34eae19651120f9922ccf42c543446c9737134052cce87cad355779ebcb640c171195fed4718d8c6e64042aadd6c12630044d9b9bfd9a980eb017feb59d56236311bc786c747a33a7f7c8c0092a9a6689ca2b0b15bec6bfea2bceab8f07d6abf3496d3a8452d2cd90dcb10c0c58684229d41514d1e9c987bd41292fd5ebe9d7740df9a7c19ab268a55c6e5f26d375dd46616010f5715bb0ed5358f621e26cfc6b100d26a5c27f506c3ff29b0b25a3e7d3134e1e8aa630dfe840773f94df1e4b2ae2a8cfdf5d,
    0x2f28e56de4e1fbf979c6fa43e1abd732d53efa9805f7d7b4aba3142786c9f441e49c4adffdd57a674f70d26fe080a0f2eb0bff341d42b1b0df6ce7688fe7078bc47d0ec71a5fd1476037e01d66466e0350e76ea5e6e52f4ed5b9d6570cc80b42ac3ee8667ce469307170608e48ebae08e2bf02e7e3b91d52d61a9adddce87915bba51e4e207478fa0e1a4fc151a5c11113e6621f155e950eb057d3605897b9008cfd475644f8489faa2c7ef5fc77955e2f9831ee1886e11b0b0ecb6272074d5a88c5743e18498739afe22c6caded594b4fa62c9237bd36598dd361a05c8f2ce07f6dddbf79810671e6f32120f2095503d77ce90b93b5754433735149bfaa776de540a8a6bbe7f272bead0a1558bb5f1cd686974616082b8a8d2cfea6df68a37eb97a3943ca59c0403f0cde63560feaf8117118f6976bb1428f73a7e89693ead66984c45dbe1a5a0a8b0aab5a306c05c15a3ed22acd49123c4bdf448b648e889668b493c91ab0c,
    0x2f1b95491f9c9acaa0bef1ad5f7550a196d67c455d8ac95e284badf8fa63e4d3f88ed3f79b1947f562be4bbb54d47413014ada3870947dec15b7a11b6540c501d2f9595134918d8a089d563b3db850191f4e1c19c9e70525a1c4b251c2562a757f4a4abf1efd65b4dc36ecd5395e976a1862e393d611c633f9022e370f78705e6b1883f1ecb1183254cf8b098c38ca3d2486c65668877ae0efe2becb8324c5a851fe8775fa23aad64848766198fab70736032368e22246393df6d4155270d585fb7a6c664fa70f97e076ab19810bf0c45d451419e6b073f6af81f6db279dd414332adb35de5d6b92acee6d45e281a1a463f9b14cb2f5ddfd3ba32a08ea83057ba4f3f588889966d471fb7572195bae55679753bec3d118651038c5f99cc4eb80504b020972efbe2b22f460c45c50dc0ceb02545036d8a2cf83f6896cff84f7407a9dfd42993e2edfff0ed6e7d08b102fd3854a8b61638554aa8cdffc57c2c307c9022833a7f06,
    0x2fc06196c06ec1cb02833a2190e9d69c515d1b6afb00a848cb861131a00945906fd41fc75f8efcbc17585e279fcf7fcb00ec6f413b09d39b304556fa959a5b31203b9e26acef8aeb3238d6a6126d270559d7e6c744d4e8b56c08160a41ed7d05b017641c9c690648cb8e152c47ca71d3f5fb4866fde44b95923b436b5a71e9c077a1c688e949dbc1363e550663feb18b593e32a26e0308ae9d2d9dfca2a99a6c8fae5f5e13f152c152e41652955f204b42b134194411ee9bec67e735727d5d5065a75a4539260a95ecc7ab17b9281621742850db77ec4bd8311bb806dc9b5cdc41fcaf228f0abf1c5ecd18e2b3edef0e6fc9ce5fede09290db874e31972834dc3fbef9b649e745c29f0f9cc5456f96b043b0946eba106a477513f14f15d055c6b9a36af4f8c302add55485b7f3c66cfc172e923288188f29d66664369138ba7d1b14f08283434ac26d79dd1efd79a7bbc6c9d144b3a5399883867c6a2b3bcadd7920daab9fa33,
    0x314d165c1225ffc5c9aa7966f7566a84f8f8afe5c9373e951951c5ac92a558f1ea74af8420114f0c3a7e37234f052b6bf0156f539fa1f20045f104814e0ed9ea611ca124b19fd9f25d204f1d7a5e2001f6b9b3db706fa4d625aecaa2d55347841a3f2221b0e4e5c9d1119bd111d546152cd9a63b629d08476ae6b2f6da41714b08efde3b258e16222804f3efb8e05bbfcfa99143fddc8282735ff1a0b8130dcdb0c827d73a70aba60b4cb9de28e4e8294137dce786d2a9ce10007de33cb9026c8486f56c106b38d66f1cb0db2d3f056504ac079390622e5ed37fa1f91a3d201962ec6b9825403dc7738ead1e7668a1a09bda826291fd559b1e8dae7fffd137698a5575e890bf31bd2cfaef3980697e7ec5a639fd25dd8fd339582da34fb80880d5c78f9c04a7173c816f461daf210fa9334bea7d41f0bdc8987f790e00501fe12a75891b51a537c825ad816eea1618fc9af79e19793176b43b8665997f197261edc86db44d841,
    0x3318d9a9fd71aa0fc6241f26f057cd40ec1553938896ba2dda405a67cae990cd2bc4f9d996abc69fe63bd7abfd45bb382ea6e4704a514c498ef7f419414536cdd3fc54a9b0107037da328fb9230c8944998d8ae187f1c3bd8e0815f24700698b836395a60eff78b77a578c61136ad4de3f15d70fffb5fe34eddf49e547e1bc21bc558ea6264a0a40329d5331f3d76777af1f8a28fc221f7c2f8cae02c932abf2eb7f75406030239d32b2ffa6adb0560a3376bc648855642a423a5ff0481a68c97d1374e8167f378183b9637c4443535c4e85f2c5334cb4a3e9a3a4d3f9aef5185a12eae8932c205dd106fffa5eb34f44d0c7f2f4538698c405a5ade06ed09bdadde31b62f45b8c5b655d22be2a35395a8a5f0ecff9ecd16b58a4547ab38e04974ef6d779146926ec43e70a143d14170d6b0d7535ff08404f43e718ca388f08a4d053a2c7a3f2e6740fd40724f5034d241e7804e438d65d3e7391beaa0f3995c938b578cbd8ec7,
    0x2f8db3df7b8ef4a750863437e25e1c66b3bdbfe8e9c68bcc55377d34f4a2f83f77e6f36b5af81fe35b680314ab2e15e7c5f56123afd2b4c29fcd469e1eeefd5d40ef416da6e0a8d8184fe9e3050ba3c8250bbc91dd02064fbe16e2d3efccbc9f7b3662cadbe7ea52b313b6e7a0f96b546621f4fb10225077aad88800aff5431236bf49ced88cd7006a80576ce52785fcb9a1c9ee1dae264f95b52ace70bb289876c679b415e0722877eac78833833f98af79c524be050420cd05519a3820c4718186ae27a03222693ac525923d0f9cde2bfe4bde3b851e64efe9ed3064f9929b9a0cf89e7eff9173d378648c68b1a0497ff0a7c06b088f95b18aca85911743f7c692bb0a9485ae872adcce792a2f4e3ff86b0b71955a2c098e776c64543a9955bfcd5de0eb7dc884328f72244c650be9153c1f4adcd64d47495eff6419d3dadf5435493967afeeaee4cf0618674250b4bb25c5a4fe15bd3304218dc8e012d54215fc80cde0b5e,
    0x30c9f36edf6ee0fa629d0ab491cf3bd666d7d3f980b087da0178bce7038453efc74c236d35a42678323d850876e36e7556cb5ab56799b3e7f100902fd015c718086ec23dd82cc6ba19d898d0b4ca6dede5b9474ec60c6c57a62fed46c5ecf67c365d310c19fd65b89d2e9867be217eda77d6b48d905c827c9721f69446c31212704c52a5099c85c0e86b40f39fd54cefa0eb62a4f26b59a06075f769d518ab661741da6985f157654ea8746f055b37def37ff4fd6e339ea46cfaabf319e7d2df4dd5defc30d51f376d1e4983a34b7d394fd6fd2f24471a8b05ac40edf987623058c7213ca1dd732d7386979f8d236507b6097600860686e9594c64cf520bbbf925042f3ff697595a08537969607d965f9244c9ae7858bb6935a36df1dc499fd94e529895f45a77366b9df31033e80906c64342ed79525e535cd6295a34ac43d2d1a6718704c8b2517fd799e9794b16dc85017eec8f4716e6c517bac2773c9b417a70ebcd0cfc1,
    0x2d2e73dbf9f8411931e26169964417b3901d06392907f8374ec6d4ea86269f3798658696e0fb1297f176a8550ea26c831b970b7da2bf7a82de1a569f34cd11bd90ce63315c09c12f6a36f3e24489ce47cdbf9d7e75de28fa6f702730c1d8cfb91002b3d435b731fd86f8fd35ddf86c10be0e5a537db29bed35f3e55d46692dc527d92b0af9f29a6ba952f81c386e3e2eaff529e4a7229f9413728388dd47f293041c231401f5b84b7f5896645b94afb1c7cf3afbf744cbdf6b7333b7a6ccb88fd88f5f28f2b4f2a37efc0085a99a83a3a0c5733f268f8ae8e3f4e7c1a9181e09adf6bf6b7f989494c35e22ce5d9582410dae8c80b519afb11947f39c6d8ae87eae59cb57e98d1a5b7319b95a57ca544ebe3b05ded7bbf6670af85973a1d7b6e0c99ba3a66639e5287c79d2849a1427c402697bdaed70c500443ca5e795d43f4238775c4285ec14d1c346c0fca322b5a27c2c0e8f062b32e9b558fbef957e345459ba0e90ba24e,
    0x30db78bc07b2ff50971217b80a3c6a64d2db5c3153d81a2253434ec54477a7d56f08b5755f955fb717eefa03b5c0fabc7fbd86a7469aa4e0eee7693a988a0977663fd6c6b99a8c7b6a7fec826cd1b0cfe26e0148f1901f718b87bb6a24e2315394ae4672afeb7d33b107db3e4c28cd235814883f443bf4c2892ecd78214484c95b8375c02e4560c926e84b8dabd19673c76825efcec4c421bd11e2f8d5b86c5c311cec3d47fea9d89dd6be6fd75eb48b8d92e157ed59fed102b1d49bb2511ea41382758b536fcf64b4b292e27011c2f1602a7f53f13c21960e9f75e198948b313d4477214da96610ebe2f9a10b3d9a040e78817016b1a5d3b2f65a0c8cca7a9a3bd7196e2085187a0323f687cda167bbe87c8dcc8dd207603a33e9f8cae9d41e39a1b7155c71b54124c954b9e59365d99f18253e96bd3e9d8959d0ab13bb120a92d9dbb6e28315f3e84c1e666544e230ace79e9aa4e0ae82c2e3c39e5fd2d975a7a55c8ab5300,
    0x2fa41811fc4a8d1024ac21a72cb34b2bfca4447d14c2a3ffdabd10392cb83e7edb8fd79c8f971c9ac9d700a04db697892c461bd9f627ae243999d7c3004dd47badb2df4df38d741d6630fdb36fd99da17cde58ff250286a1abeb3939fe4c77a3f1c9fbc01e9616c89941620c4c5fa055cae696fed67a4a79a7c2e46a10b6cd3c8460225e020d0e465f106ca988d96c32a12816c844422bcdb6840c524cf57fca3264e901771157d585779d11923e1c532b2126cfa7cbb777729e6697361e6757e254da255962dc318b91f1e74c8d959dbd629720930c1371973123b8db8ff33cff23c263b51c07cd463de729bea20be0e6844410e0ac0e2e6ce9d667e5dde6a9eefa66f3dc9b774ef7e7ad969938e9fe28de3712be16738b1b45ceaa7973b324ae5156bd919c0e68011b4d0dd660b4dfaaf141cae4372383d5c56fd5c14eaac06d8a977fa84815a897a520ca065933b5bf1df79145604d7fb364a074e6ace6f48068dfcd218bb,
    0x320bd5c7e17b1f2f7f061f367d4cc528d882ff41600c5578550844a7a8883a10b9b35c543f327c8feb80bcccba4dd08c381e2afa9ca0be551adc37a2f6ed481a18d66b8699f40159785b532596408ff375ae5bff39d608036abe512e2492e14b9bd03d9d8ae50e41140fcb0ccca7adab72bc1b340770c221bedb716995f019ee1888cd8de5a0a65e3321e0d9bac1457659c79893b0565491e57f342fb85432a2bc247ab6c56758c50b87c431f892ae299ce176f1dbffcee4d4daf69ec96e22e0e1a54de9ba1af544dee0fabbb7707ec2e7803afe21046bf7a8539ac8c5046a0f1c28eca0675fd939022a9111bd9d8273f55c198dc2ee1a9ff898a0788e8546d865fcdb3d79f4afaf36a2ff5ecfa63ea6ce5cb9514e21d4963c40ff9e9185164627ecb2104692cd88ee5661663893c587302cecf931fd8ba31b283e64a117ad31ddcbdd902473fb55b9bf02fe8b0bb4bbaba18d8469eca92e46487535f732f6c8874e6fd7cfd35,
    0x2e8f516105b4bf55510ae9a60ac0a9135f722464338a2bf8528683ab6d1bdc349b9c3e35697ae1604177f1e34f0f1eb81920ca8d7beb49cc180706d97a0fb78f386f7a4f2f042f8b65fff4d4ce00d564420e590259b20fe669b2b36eafb150b029ed5f4eac9f44f86a0ef415e2814c9690d7f70d69f48cd4fcaed957da5e230b1c8f6258425e0bbb97808fe790b431a99f4dd2bb16e692215d4209c3772da354a28e5df68cfd4103e7b4109ee02a6e760c8076857f04771b0e0a497d42d868f3d97aaa56e2f12db37cf1842c4b98ab79046aa64339c7678a04d309ef6f14c6207880550fec456fdc2690b7bfe9cb6b9185cdfd873f52cc869348170a7ac33a91b5631f953e944eb7e86f48f5658dc9c9a4c77ada60356680bea602b3baf7cfa3ccb18510c48c16c6f749ffc936990e241f2e3ea07dac10097ecdc613676577681cc2614021f010f9d06f9f4969c154ed0338abdf716a3d2b57a386c54051a6f0d3ddbab52bd23,
    0x2e77add36b21b10838ffd46cd0b2624c033993642794cafade0614771648824fdd90ff48530e819efd48b69955068c8afb786c4c20196e58cad406cb324063575cf7c3c784dd36f7e608ee11ea2973de228cb5b3180f94de50e29368af2d370eaa7f07f54a0610009151ae8a6b4d18b92ffe7af3a18b9166b579fc623b747325c077734f1e9260eecfb6d6ea4e3c503e46461e06874691f151d526f004d2f3e5aebb3f7abd9dfa43d4ec60cb40486f5062aad77d42561c50d7f8ab1e9a40181d13c3a2e7a9f3aff637625660a492c6958cb93580d352f9fefe65c81fdc0f2a735982ed141458ca89ba30c68e19ca4e5681714ba044b46745030bdcd8c98ad1771cb128c10f22a04936270572204c9c0b78360736d3078cf074e30e305dfe4aff5dc1f909bf2ce9f6c6b053f56969cd55366fb277eca999e4df38ae7b2da4112138d0d5dac48cf355d094482036d96a40c55a989819ce868fdcbb481d8fb6607868635a4a3cda8,
    0x3480388874b17fa049e2fc083b5bf8397218b122bcab0292fbbc0c942c696ada7b3ed36bb7af08b87331a830959c3513565b4c7a5f492ac3cd1ce65b61767fce7de26e2d33db93d1c3a124cac429a52060baed72e535d89d689f304f42550c164c99506d1952c73f96d9c6df301caffe40e572804d36f4ad9800849cbd68d477215deb7641b3e599943c4193f2f6f0f7a97177d15366d901e3eb176b5d1bc328b4dec66994066c73c98026defc85b1211d98b1b2dc47f26d64438e432e078f6e62f47d4c067479e4963a9b74495bacb1c748580d82313aacdb204af8d2021fbb2ab3db681caaea17e38bf3f84ca7b945ec28c42232cb3e94c845f8b13b6eccaec2a1590057fd9c9f8252c6d308aa51d5372bf0d5c529f6e9d28083c6b497d0829468c85503543ab2deba10f6a4cc8bf5918d207d48f58911fd442597fe1d8dd7b8b743bb6147989c2f9c6886a725791fd3bd1c2d37062462d81b41821267a65beba684abf36ce,
    0x31c0332151f39ea5cfbb7ad5c9afdb874520cb53547717073b7bac2946062245ec6d4c92256cfd9ee5391abbd513ccf2e91df1de940da1eaddee42ec9109f3cd58aec7f78b973d0ad0175c7146b726aaf7508e2bbfdc6a7c4bd18bec10c70abb18ac4388037c623b517a2953d7fddf428f43273bb4c3b4885b0911e25b9a13540ac725f777fa0b137018ea03853e809a12bf086db9583555ee3a98e6495332644ffd3cd05b42fc422e7012934ccdb601ba454bb8edf968cf17dde0af2e33a8ae08fff7b235ca2ed31ea3c654bdc947c5f232a9418ddb28e127f4701cf50bb16a03ff7327a2af621ab9051ad87794b82edb67e073f08131c4da251c108c89470d2829408d937e6b1141b2358bbdebd42f3d19da116a6cab79f07194fed4eb9725783877bdd9642dd8e941eebffc750781db655af63cb15ef844e4a00c9ee25cbaefa302f505dfacd44ae4807de3e09b9802326f51c2fe878636101ca1d87200278fb69e36c60a0,
    0x2f970021f1a4d7ad30e41b9036496ca7656714e7a024838962b09a41afcd459bd6d5d21510ef4650edd4cc7b7ee8ce0b68caf04152ce4fca35d8ff3e566ea66a414b350f17652d592607147af9273e0ad29de70c8cdbb31db6408fb65ae5ccdc226a1fb7d05344ce41b3d012b23834a66999da5929c0dd9080d27480c1465bb9111d0e69d0033373b314c63b1d376383d1ba9104b6c3fc8870b98338b473c92b561b3c21e4d35f5460ea933e59e5364f89cc626eae323e82245107bca61ebc855059bf76403d0b7e4f3209e3d0a38ffcba808cbe1cc50c356246dbb16c42c411634f6c85cd317f53e929771e2143c873eee882817fe1f21e8cb8d0e23cb9d5f57e33b9093676d5c6db447b93a03a4c9a3e4abb36492e0392cea07f002b3d58847ee1c0760f3f89aa2fa46aa31bfd7ad6efb48a9b5925db4818484046003f89ff613f5179f3d789a6987d30ea10bb9cc671f71b2edca1e10ff517b758d805991ba2350f40f074b,
    0x3271b969aff503515424a4565f9fb68538b3b077d2cdf97876874754a39bbb90589fe62cb3d77e1d14fac38acc0bf0af0fcfaafe4d8d540408574dad67ba16824a2feb61d7db9b2e0146194f0004e4b257267aa87f625e8e7312b319cd31069dfbdbe1e4da91767bb498174bdf424dac1b9a3e454f5eb9cbd37c1e1585fb58982f76a2a7702fb3444ea1656e3b9a8c405702077695af388fbe61eebb92624709873e256669af2ff7d17434381f85db37a0d9272f5d4b0952f2794005fd000f31e4a41c42edd97d7ce57cac1abd51bba42bb705f8166fbebb90df43b1b198f0b64c1c8a81c4e186d864d32612b2ee724211ea78aeea2f8f24dbfcac59b81ec356024600b15b807a50969195136254fe4828fc4acdd424643260d37a27b6ffa22c110883f077c7aaf2d5292896ba24e6057b120295fd7cb162874041af0783ed7c71b28b7a971c7def15fd2979789f4c3643894928e80ed1d1cd023196089dedbd45bcfb5ee4045,
    0x3121e0f40dfb48cc96df51c7d78e90885b0316ad4a6f43529197867944a7296a895b2f1828550561afa294c666c4300020b300e67bb7aad8b5e64b0e9f9e6f84c46f2b1f02b70c3e3bee1dd614437940a4a92444c2992ce077a0aee7481c8e59ea96fc8979a99365f628f0b2bdb4b682eeb1e32ada1bb379b66f03d859954be127f09bbafb88b5697328a95b84f0e7a169c181835dd122b3cc6aa88b781aa6c6f5074c2b8e0612f29e2d4147239b74c0046ac5a83da0d09393b96397a729f6e4f7365047be90cd092f39965b939f8b5aaed13dbfae479ebafe071d4d5d71460bf88c3a4f4bbe517fb3f7373926769d57de06b5ef6861b2667d4b26ebd791bd38b10022e27dd83914c681f5629fec9169c937469b2c21d222a23e33e7943df0531cc8af8248d12ad22a0f45e5a8b4c5d4bbc28c04b24fbdbd7920406b9cf5d1bfecac1328fb9d5816560691d520ba97506cecec62a33eb853a26e0d6732e3632c5ea6aacf3d587,
    0x30b978a670de7c999a6273eb5298d1f4398f1a20f5bb777fa17e9ebff33024150cc9b359f632b35cc9deab3d760d58c13dc02c395ac81567f9e056f7d30bd9a1f853bf13f9afa9ef98a183a94bcb20b1d6a958a7f8f3615125181449ca4d91b1d390db637e78feafd392b99c99e2ad0d0ed7f4f2db814bf0516a174934a518a67ba3f8fb837941c7e699825b6366686bc11d43ac94f4d9b5b8f7dbea2c5b71eedf75efdac00144f9fd16280c89c5297cfbcc36f67af79b4d6d9a3c046833e796ea09f891679e4fe3819a46f9b936529672972dcac6213d60dcfc00c7a6c281d95d19164fe92a385e6383d965f00c118c8548614c90198f98b74743282441aca1d1756d3c65d5006e01cb3c473e9e43e7fe4f91d2c4eb63edaa2c1f9dd099b4a3cb07e8a15dbcdbee8d49db07c89522793d64a8a73dbeb8924fbb0cd27046e5ab9218de89f41267ed9d603af9802f0afca9e6510cedc9c2e2aaf419905ac704d031f6bd3dcab81,
    0x2e41103e2370b8b3fc9aa0eb3faaae9f3c167fc7586ce1e208608c8fdcbe86ae8dec2eda1f2686cf8eea39b212037302b57b0ba90eb44ebfd1715b0801b2709b7f44c69f2461bebf93e731dc0b4493cf953f9660781e072cebab4d943bf38eef552a21a35c4ab6c4ad0635409b2882264edeb5b363ec7354df31f049a71d2b889f4ee5c648b399642bb89c0546c58d2433f008f867659344bbbdfdf47f83d2f587e4bea05959f1cc0da45468e57d1e11667a24c6bc4d784ee6eecf97d61203196c40bcb32aa705f74d4ffbf6c626967e99560f2d3a28f7b2103056dabd9af91ea86b3873df777f23329e7c5e43ed6ff009e36aa4657e26d706f607c11a358fbf1c0f67ca0a8a394726db9d0b6f2a58595ca0023ce9ee83165a94835ea35808959a215f1335f7c191c79b4b405a9d12b6169fbf40914bdf4b8094fc917747e5ed63f5263b75d82c49d2fd411e9951940368864819e9daad88be2514baf9106bbba5572bcb06ea4,
    0x30f1b4cc557ddced8f181f343c634d8c56bfb908aa806cffb704490b5c493368084817dc8f7c4a35489e5c63db9ba55d131dab68bf70dda6e688f115b051bf950abf7cad97439d1c58453d3bc70b436d52de55fa766aab1e7cbf30dd079437a6151fff161c68b53628d71e62e771227c53dd22aa0dd8020b5fa3c3cda261540891faa29c37ae4245727c968481f49eda4eed44bfe802f45c611ede63151af10d464293707079ea418e1e612775b2a5a65f637e460473406120c01d3c313b4e0fe8f66cfb4b6c5c2bc0d9eb4ac7a4b216d479101c6648814c889431a91b934a51ac7c6508eeacbaad7d7f24c223406ab8797c0a092f6326419e492b8466321e7a4109e9ecb6243aa1622e8762e6d589febcc23a9edacb3c0bea9fa965e736281369fa6ff46a89399427efc69c0801c3eea9d385db22ccffa40fe6ecfb4b42884849e1e7eddd311fba9b61859a2ae6eaebe88d77485784b7d6ee88558caadbb2a5720e07f64981b,
    0x311ab1ed81af3de877140248e5fcb1ca160db42c6018b593939655c7bde0e05499a8c09e1b58ad6b6e9f4ccc0e49ef254520dc0e1cf392e0af962722b74290d96f77ebd24ae5384433719c8425595a316aedf088ddbaddd3c053b63c63630567fcc334a03b204a11a38b0ee376bee4cef02a5c025d866a1c4e91bdd2bcc16c367168cf7a328bde7fd50767653860172e9b2e4d1423707a743f5ce127dc02806fc9997d1d681b31eac98c8f3c6184ea3c89b6852d501f312d9082ec09c3a530f100cf5ad614d1a5f903436b48d950a62bbad057603f273a66a33015f0639f6f39083e2cc5eefbaf5da43e93799f1cff791726780aa85295a8dda1972bfce8f088a065721d42903f37215b2ffe52148825fc7e58e4e36957d174470445f12e1d2333273b07e1f1c1ae2c4c8e0f9f918b9967f8acc050e9c8edfdb8130f0d21ddd55fb9aa48d1a2b38d944f462b256703b70f542fd6d9f50b5f578753be707a40d586c66811b4d89,
    0x2f5b94f91f5d2efef93cbe1a4e7df391be23ad9dd7b176541d50d416273e6f6d3501b624392d2403e24f747f2b1989db93c95ef1a057607aa942a0c1b95034fc746b2b182e14e29c5cc13e77775ab284ac71e1f2f4bf7ed76c43fd160d5771d14f19c0228c8209ee4eb17beda69605db659c0764ff51191caa6f52c0a743cebed3cd16c607b055b6d60dfcca05cc03ee7f491a2f9657f64220182398565b8904416490305c7e411860cba9017dce7a0b74d4296ae3980b4bffd9ed65a8ff2fa57851779e4cf3f19cd321d5e329061155247ac9917bb8f6104db7498bab59f10528c61a8fb508942da32cf276146f2fee887ce998aa1f7aa2757dbd88776b436275a7c723b7d7ab878275b86f57b1e4c026e8ba2861d713cfd4213a276db64eb5e150ebcd3bab3566fda0beb48f270cfcb9afdbefabc89ef11a65bded0d2b19f6b236049f6750bc0e0b6e3acf1c0b0ccec02014cd809ffee8e4f32e65d16f2568d07ba79f844e8,
    0x2c6a3ccecffecc5553f3711ef94be85294c066ca4088fe034570bde5d9817d05945b9859b94416e3a952aa82316da35d93c8a3f52f3722546ee17536f71007305d860b01aae291211bf3e340b2fc47fa4af08d4b87f05aa0c9dadea499e242786aac927f8da09b187dcc9b090c972986912d40e3c31b41a0afa37d7bf70a4b788bbdd277e21576ca857650f8a3e4b8f2dc4438637213244614b946211dd71cbe5185324f9a352c15a8e3982d9a421c8be59360dd0f5a6d23342a7971e97c66912edbe52f39bb21a01af53ea079fcebf75c8de9b1f1e52972023ebd27dbb6b48447881e9ec1266142ea9750d43232ff3899a1da3c0603d35d109c44c2b6bde29b6b036da0071a50d45604d780c6c42efdedc6ebc0d23b899158608e9608417618b4042f380c1a91febc49612dd99e99ff4b4f3dc895a430365482fcda2d710843227f925f272cfc8254fe9b63cf0d7d6681a5adf202a12be90a78d12904f8f650228867a0d490b,
    0x31bf61eecc355470b92230d0bc8c67c07135f102a606d229c00cd2a935d7eea25fd5c7b791dc9e19c267c5361eba12d840f31c8961515cc9ec4cf197c96ba8c3aedb0b408b0d3429ececab09d2b641a9542ef4159cec818410cb76d749bef3fe6ea8b8bdd9f32f3693bdeee43f0aa1354db77f76778e612de0173bb8c343a91a11fa66c36096d7bf1edd635a32ab5e148d94575dca75ffdb8fa9acfc4f69a334801223950848ce03e5d31c70c2d2b6bde447e2927640000cbe88a1534a66ad909c25f4263d6fd18ae7f96acf34b3e98a408c7191446742fb7a94ff894cebb093b3d86e99589caf32cc7caf794f2dc3067c003811321dfe9bfd5573b69c49799220d8ae4c056d1b8407ab7476c1c79cb35c5a8dcdf1deead1ba07670dcedeed4d76c9be1355cc75b12d106962ec4444c48c8b9246e777bd11c180d3fc2ac43ba30ee6c930da1193b1b8d3d0d782c1d2a9bcf38f3847a5bbbbd3d398acfcb471776633b18005672,
    0x2e454e2fd6a0a7353ba0367a1d4531dfb0859cf650dcb2c842c635ac9ca9aeaa94cf79d85f3327212a3cc51c679baf2e48c6a5a9f2a8a42e10f59afc2e15e4f3510b3037d7b0d92416fd2094c67dc2b5e270be4259b3aca0e42eb3a7f986ecfb51ecc7e757cfb8e69ae8bd8412aa91632d518ababd5560294e839deed26c408d0954bee0521e1c47440755165276ad95dff139f592ad817938ecabd8d5fed867a784273cd96ac0d7837c37232bda93c9c480c320b585abc6c66256f68330a25badb0dd95529183eabbe91b3f76e28872b397a225942ef5ab4497d3806bf01b04d659bcd76096b35705caeb0a99ca393d64a465f50538eda4b11f69e7e8054456ccd1077c551ac8a2eb3e65e8bb459b5b5910a60828b5e6e8642fcac205cb182f4f1def06ce1af7d308c4761e1e444768bd6eee6cdad8512275a737a271890c2b37c0bf13c1d441f6bb16682a692daa8ce3273b44152a3e86b966bb5cda141de7b9387dc20f244,
    0x30f76f15b7697bfcbeb59801fef30125668689e666452de416828408edb24a089af79d604d2076435d41838d7bf8b257857773369dcb0d74ba6b4d2178a30eb54ec49fe816a6d5716325e7ae3445bde7392673144774300e3fd30d8e28e2e055e6fcc18efe258b044b2b84dee8d9f485c3d69549546de9280cd1ceb6f0cd72a03d0fe93664fdd1f981ae983249cf2f53315425fe679aa1ade3d7b9b08d0d4dac9a6714a801201e3825c1cca93aedf206afff0c6add9773564b9be237cc0a298d93bd2d29870014a7c9d875518c64a9f0b76fe7e3ae0c0d2b1c63a3cb1ffc5f83c6e31a84fdd3643d249d964d53c3592f9b7c0505a3d75468cf68cfc98876ea437471a32c27b847f5029861e8d7df7ff983df418d0c8461a774044a7b3914fced4b1955f612beb9731ec2a0f18f4a81577e163eda4893da241ce2bfeb8120e95cfccc0316d632535324d23e6919d766a0830160637f3e3a0a5ef75925d483bc6a3fe53baf0e799,
    0x3114acc4c59110001c0b95054b4d4e623768f62d66ac3e22fc4fd53aa2b008ff0a5b46e84f262914753018551fc70d974772aae7471cc4f25e7e49d59dd4c84c698db7b25f70273dba3a52fcbc1065b30d169eefec85eca8436bdfe900b67dc6e260dd3525aac7f731de3a3ce3f79b75bf07e8e7e99f69fc519622845103d80757c1bc7ca1da03df40a0cf7c2508cf3595f708e55ce7e311cf05542578488280ba1cd586e2239c82ab8da237220f8090fd7317fee93791cbcf0a4ebafcf111f03fb6775ddf664340450cc6ff3a1187d511f23f2695e47844ec4af538466150ed88f9cd4d76c39c55e01535426411cea01c29996ebb6a5bffa129341af2f9d2aa3c9977cf05567865a5a041a2b406c97e61c9a9060013fdf67d1aa7bee45063ecea975ca613df266ed2d6c378e43f9696f8e6cbdfdfb3597b680c190ec1a6531dfd9f9564f23bc6c22d952403b99915654adf405386480ce252a5cc442c2c21cafe61dd5620d1f,
    0x2f980b8bf3bc36353a1c2546bf4558ecc4aba548b96a4a5e7ed152388a0a1e504beb0cb930878a77911ccdbcaccb3394877053522d37ddcd9a90dd61a3588e2405a862f5512e043e42b7d4c8a79ffa895781d0b6866352c2fd1f01fab6a9b0bc0ce472e03fc7fc533cb063f21d83312b02a9cc73937c58a5caad5f6fdffadf35b76d424942f511367d11169c5c64415087edf92bb50f0bdabd3bcca422a5e0bbb56e61c1b98427220ffcecf28f8f08e8dfb0364eff31cc063949428577a5f03cfdcbadca1517f05cdd5e123d1e97d881e029bc6eb5059fff253dad3c549ef53e685e23cc008a737c8e31c3c7485841d14a1e67a51970b5d00e2f05e8e446930978a428ff4219a435565ad87e79d48a229845b6f407aa6d2692418e145bec94a29360460b173ab86590c4d16f01a07f85675754bcdaf5ad4baf8f244f7944b43f322f4f3e14e37f6401b017e808ef991b8ab74230675b48c17a0afe6d35efb7c755436185b8cfa,
    0x2fdefb8628157c014a6325be908848c52f41ba3aec847a433f96c46a30a7093e43b90939ec9c956a6679d50da01e219fc0f78e82efb764919b12828e28960f8a7c756d773d7b1f52d1349e6bf54087d1434a6408a96a9bd443d50a887c38019c43acfb6e16cd3251df3e14a390d3894e25208e3c6a222b03288eda8b8ee520b4cc87a30c57db9bed0f2c20c08451a9508fce73eb449add2edbdb598be974ce2fcb1034d06334b1fc65b54760f30d41bc056e9ff258f84f863849738bd31e9d0deb26cc26f708c3cc244fdf7990ce8fd24a57ad5c78f0c02e41ff1b2d3f995bb04fa024e43ee6206926d0de77e83b977297bfff042d50ecaeee4dd06c16c59577931c1e9306c8a70184a071bdcc8a08e4354e74cb43c20319ce3f1b7238b3d03b1ec0fa1c8206b39cb37d3c45c3fe792501a07b542302ec54873e8ba266e64dba96ebf29e479d9e780358f268be83fe6a4ac76393f45d364131a978d1c6156ba969b1132e138f9,
    0x3167d4c710afed528c75530c26611c28b93dda65dd7a7565e1f944cb6ba07ad979537dced3117dd6e01f96b0e849c22994afadce55c092faa0e720d2bce7345e8356295e1472f5876dd12e14dc9fe3a9fb595a54325a55cea5197489555aa4303881d452ac0aacaa9908b3c64a9e69840b1c51fe7c7fbb855590089085955aac9a957343b7d4616e305e440d97ac566bf500276badfc84cb291519c01729fa8de2a3095855acc3de5dcd459b03bea27bf33805798034fed87937acade5c38c95be33e6dcc5039bc08ffa346950343913c2a499b6a63d8ad98dc7a8ee27bf16a2185e2adc8f08baeb7852419e7b53ff0613b9f45cf3b8b20b128bd4ba72eff7742fff81293c012c0c8c004e7c9ee232bd7b3a29494fe44629e4f9be6248b062083729a46cd12c1999fb318b8e4e18d0968a206037e1beaeae8076dd7677ff2b36548920376f872b321618b9cd86ee01ce931bfbeefa036660b902adb67c2d97487b28f2ef0e730,
    0x2dbc4c46dd5a2989547523c429d9805d987efd41d128f769de8179cbf0de9bb3baba65c5a0c2fe6b8d9315cfc9a44eaa53c35f7c444103ef1bcb9b36af8ec70d8096c1be353e4badda6d2de4a3a5d98e32921966211a4d466abebde50e8cd5de1f02b89126e3697344680d3dc1715995fca686df1cf1291d206c3817967a2c5be456dc8853d1ff5872358f31afd24c91acab515d29f6e9a59b66913335b22f2f99edd139090e6f4655a8b5c50700f5af467e4866d028db8c24a600daf48c8e36656e8c0428fc35c6e9d67f1a7edfbda6e01840f52e1486d1c280d065f19f5bfda697c3fba27d1228e8451b767ac0d507ba4b22051f398bc1bf2e394beb50b8f3ed9851f5cc0665b58f54a4f9a91ac08f4d2754dc0048a5c4787934cdf1cae9314693892dfef729cb0e4211c12598fb022240066d3812e869af4813d5b3b0f9d69a99d810dc41a08e4166e622bf403e9b8253090bf665fcc32afaf95ddb93297f85ae4c26c4739,
    0x352f78db8d508c4d9324ca33034dec8deea5351d47e6372f0ecb6fca547b9b963b8a99a228cb0bf8118d9d457a23d8ee6bf0564729e189c6350d0ee2ff4e023739ae5ccc31b17a433ef6b2ddd40e2f726e005c2ec0fd2450f3ae3b4e839760243567c0f3dd4211b7623373f3caa32a24e8e69845169955889ba6b00ac999b1921d5276511e38e718d287ad730f185bc93ccb0ecbe58aed867ae6266d8d24d47e29ec8b7455595235de9d412b6d37c46965d385ec4f5ff38ce48185f7134d9413b9c7d57c69f58f80ed74682dbc743f6289703029060aae081b757200663456716c4dcfe922a11ce7603e40249f0fb6885655ab1fbe083633d00d90afa4d88a57c8dfe507d156dbc54b6bafc5978fc28265269b8f0d4d2ef9ceab4949f2daf4c9ca2b2ba95852e9b04d97a982c82121753a8dd332e242a8ebfef5a787a03d3e39b062658557c1bbf9e7ce1de0704d9607ac5a4a2591dd9b0051d4eef6cfda1474a2a3e007e0f2d,
    0x2ef2315d91a31d72ade1eb07946be35dab2304133ab9c9e90ab39a83fa1b5be3348d22970f771755659b2adb36a8c4ad8577a133be16379ebbc37fd46209c26ed0cec6645818812fb6bf8a95fc4759fdb230967e287aed5f75572e0f0a86ef6c73182af5ad73317b5bc38bd313b03f6e8c289142558bc679cec8ac45cdff8e4bda1ebbacd38a67bc9a07874e44eddfce345f7032431e65c4ac6f4b11e1fa5e33fcdcade850c49b7bc93eb474463c4eb593f620a7f888b8b302bd4a01b9fddbac181d9384760af8fe50d27c3e0087bda60c991c6e3c984c8ec2a58abaae0e8665603a414de8eb24a05245fcacb372a66eca6b50d320f51682f4f22dac4bbe5db4fe193aac78bdfd44113a6eb068b4021f73fc0fa8409314a8dd211446fbfa8760c09685d0969bdefd6d5b9b668b06053af93a64c07aa54bf961e41a4a3cbaa3ec5e79ee24afc49e41b34fed191efe8afc0148270b95f62f654f9b87d4aaf51dc18907d24a3a3d8,
    0x317b9d256b7f0500ef906512ef24ae6b9818aed4fccd47a63d4bf1c017ab350f402b868a13abdd68093106641ec740cc785e5315769473eca7792ab4b58f26c56585ffd719ceceaff01a7976dfe991124e6f8b73a34102143d51d5e6268a25d0f8881e42f22d4d50162feaa3c5cfc484f44c71d7cb705782623afb53e0e79e434399536095f135b3df4a311d22c819434ae0d34ab36b02bb39a9649e6930ce2538c03a335899135853ca473bb95c9c5c46fab0a4345921ae946643ad81d673de336498111eeda650f9a9cd4905be2ebddcb88d8554c2380160c4117b24c048da9f792f14e95be3f20b11cc5e82b61ea757c5ae1b7351cff433088ac2b5ca7b00e27c7c4d2443babb47123a50375da2dfd1e1d7543c7f9d0a2eb86c8bbe43731356a6338a8f43ca996eb25e7ef48e2e47f0279ee9c768c8faaa13cc314997a1f366047f4befc59c95d1c49f6d349018b648fd79207cc5056627c93743f0b4a0ca27b57baf6cd9f,
    0x2c5663d5f00144b27a3dd18d8a27e0efac0f69812f67f30ab9b20a630b4117c7406e39b55f0aeb9249656d9e35b06a3908ed79621728f4bd9ea136ada37d522e864ab5aa2ec707e29298414a2216d42652b1bc2e02c5bf73ab7b2cdacb49ea6716b8ee772071652b9f8818dc7d86549bb54bf1c633bfdcd6ec121d7de452b44cc4ca8f4f064f86d077065d86a16d3f891cf2001e36019f06b8e562edfc273625a010ed48298bd1ecdc571eb640334d166f5028e7b899d61db9337004d9247e1f5b66199fca6d2d01daf0a7c37d9936ffdd3a17bc353fdd5193576143da6c0346386d991bf03b8513320e5f4a2bf706b626b0cd3499c0eab30fb4cdc66ee9da23e30ef2f519f060a29953bac25319a17cfa5f4b64d5a20197689b88234db14df7440ead0d36ff43cda50ce3033127fd8b8fa3890fbe4f24e16c2133f6cc65defcc2b3aa6c94066d8be9e194db2c273e61d45732e482b40a5b779dde9b0291bdd681fb59db9bb69,
    0x30e2e010a6fb8ae5d44e1304a89121d5796189827c76bf4cabc7d3211bda58fe88e76030ed20d213814ded3f6d1a48ffdce915ecbd4bdd700a55d4449f6cefed50cfb1d63d02bdc4a77a73dda19341068a557535618a46fc93dde02b8b079ddbca84772b4b9451c55019836592cfbaec1410ee365b594604063fed51ec4c60d5e5b0c6d5d100fb2b3ffd066d217fd9e0fab18f20af268597b42a248062b5e7ea16e573426489aec7cfd5c307f3a1893f50c839458108c56e8360eb70b8cc2de44cc47e9b36bc99eb5e8e930a1f96fc10105299a5c86942ab110fbe97fc4a95dc33b7deaa3a87276554100b669e24e701db64607edd7e75ebe3c7270e958ad7ba02ead696a0a5202e13c39ded66dcde626688ceb3b7dc4603ed303acf2c86bfb9e166c305a88922d1db18a419e76a16716525b1f31d2b671cfbc872586b4fede1d91dfee263a722561ce84c0ec228825eb14e4733fb54d96f0ccf8b730988c84778c394477df7f,
    0x311385adac95c7b09ab4dded0fc045cb964f91e68ec3815b4a8e3ddbc5969395f02cc5d94d33079f4e4cbdcb2f0473b23e0f8d41e7eb05a17b9307b13ffbd4ef1774da6ecea7027812b03dc9b4e20e5e9338b75d5bd68ce6d61df4d6e940c3d79b052e4775a8dcc3dde74e75c2706891028fa4f665f352a7aa83361901d5cea71a787374875458b0aaaf6e5e6593a078419a6221e2397904e275f575e551f9c88d94d2b82fd35c04038ef97b4237fe8cca25c585fe6ce08f6b0b574ebd720131909ff30d4dc72a3f1e414ced3e9479b453b33c9e491b11d9ee87ca6faeedc3c00015a5d177445f621651b3a4f227ea8b903b8d0a5aa2e8430b26e5adad1a7a02c213798c735f18c28ed39336924b07dd7e885f77077b8f38808d028851d9bd9ab984910b391a8e42cf0a02b51b24e36b62d7357b2c3587f65d5e4314cb7e12bdd9226c2cfd3522fa79b77968a28a02ee9a0892987653dceba59ee6d451534ad8fed937885affa,
    0x3123cf783b0ac551379ca532b995e22f2d6a92c2c066aeca35daf93530f3fb845f661b1b8e4d7134bd33e94650af1ee5ec74501df3852f0300a9ad3e8bf6626b721abfc73999c44c4c251c8efdf757da419ecf7c19afb9f072a84644a9584d221650740bff6454aa383d3e7e9fd1cf1c031b60a34f5fce7819253919e78c30149ddeac56dd7b747b8d42a0705472af64068ec259aac62a4b91232d0f9b964b1cdd7c59e2d546ea8b1651370614223220bb7604fe07f8b34d2ab07e4e2017f711216b351f7e4169fef82171eefb3a018ea0da74110bbf2687b86e7be1e9a094644aee8466ce7a78eccc96814fbecb547b356e537edfb186424676e06258431fcba5c36b87611e986be1465aaf9ac042494cc6c9e571a7e1861ff241fcff68e5806c7159c410299a8514129ae0df05a746ff6112c645f19951702d2a0607e86502d98bba133ea48de6db622d15d0c3a32e473fd5050282fab8c4c44adc6f7c7d822959837f9b2d0,
    0x30480143900b5c8fcb5882f2550f580d5b7819eb1e6f138cd0cc7385a75bb5ae3116e31fb1d2fe4e70edf594cec191dd466d462b307c0dc62c5e83b0aa4848393c56113d03b72fbc475f457d33456631e70b919e580c00b6d9ea08f67f841f50a9795fffdaf4aa5ab6da000def825fc7206f3f4112d0f28c13a7dd98d4e097527459ffcdb9cb0e4116353e9c5a99d31b5fbf50b760f4cb29ff99f148ef870198aa922dac13f41a0c706e764a5c6e5a3c1995125a5b34f00593b8c40abadf552c2d6b8e63d8bdf1a1f13554acc59861b4bc54561387ae7a4d3c3bb8656e627b5ecee0497da013e6c35a992094c56a84f44a86c72ea014fb9deb15f217c5674712ddecebf97e9d90c455a4547912afa6077b9814c3ed8f331fc5e299c850ff52b2b32fc0758cb46ae1b0d5fc2a50d7d9ce61519e9190d3c03670ec9b22566ff716f7beb602b054992ec54f7a11600bec9481952d667031ec2425f61ec5b5bec29bbf6241bf7a0ef,
    0x2eb054acb389aea7038f708a097abe4184f38ce2ca012ec9e100937731eb85da512eac82f9246a95a2206a8ff0cbc63913883fb70da0ccb858a8ac49ce425e0d44d41317fa893e6621ff2167efd146f8a5cfb039d762e1045347807ee7f8bab125d647a49dd2cdee0aa98df52e6b2af8ea46de75e36d108bf6199d2e405d4ed352f86988fd60dcb216c4c348d276523e23fa76504bdc597dafcbd0544d57ac70ca5240a18a3e4aa49c1740845d3424f46df6878688f3cda9a7b80b2b11a549513325dcb377681b292ecaade9c22d2e996f2eeb2ebd6c19e7abf688c140bdf06557d23b626acd45a026a3c69302d105b0dd3c3d25d02c587be759c8051ea7775d42140ebe5b9497f9d00c297d09dbb0de2425024b13357bc1d5094d09114d9266b265b2ce2b7269fc0195afa89aaf0f6d01573c1e029860563e090c0b2dd618a4383d281ce30473551cd160595b82325577305208d76534dbd533e0ca3d89297ae5185b68c5c15,
    0x30754bdc25bc195f2d8fe4ac8b49aaa6aa36b2f100fd4b0aec0e30650713d99826bb0526800dcf8715ab28d4d0c9e4427e385ffe2ba9724bf371dd284e434a0cad7f3f110b13591fa2def83796e6667d628f32e59369ff3340141b4137cdf0af685a762958bd4808bf3ca1cda3a7502229f48619ba4b5f4bbfbbc5d5222c357610323b589603eae1c22af566a3e92e30951095672a069dcf9024428136cab610615937a70bf93b1465cec199f45db85125cc344512032dcd33a9d6931c394fe16b1ff574b418d999e9b831b938736684db2d84e82440c6276fcfb651cae3f7a668fa8077a5f9f635eeaae93fc54a03b415a300d5ecfda1c571a07a9386aab9ff1659299b5789a7d7d15f3d6b59b835ad1664e7e4911e7376d4b502d958850eba9ab513efe6bb80362290cb344116c947558bcbabd140f4c58ea61b10f74d7690645a2cfd4245c456599c3277a7b9c1a748d7ddcc9acb3a447c137c39d0795d4165ff62d76ad1d] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok43 : tested cfg 47 offset 43 values r43 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r44 (i : ℕ) : ℕ :=
  ([0x3037410609c789b3363f905a978ed8115d24333e2161cb36f00189343d1b5f3aa04a7c373a3259d31b5b74f1e1151067f822bb56145f7f12cd6e5c1e0f3a185a863f87dd9162cef4430d2ca2d6085dc82c1fa5271b055bc87cb9b888b5c721d422771339ea5c3485ded604927b3585a03d5826daa846a06e60d44288db9069007ed3f1b760573cc4d2a3cf95de152dc26c69c4a5c0af66a0a92f1def7da53ece0d2f4143a671d9c50a459ce10fc5e11b2a3bc433ceb772b3b7d567159eee148f17c4b795c4e54f596b400ccb5d47553caa5e01f9bed9e3250789a5eef53d0fc1e5f57cb4694bace7b8a053ebecc4c802904a3132c30dda16a4571ada80ecf2a2689d2636b381e839ca043d15a4499a58317b07dcc41ca26a603223d9577bb3df8b155f2ad1ef1efc0de5bb5fe8dd10799c09565e0e7118b3e97fc2a947c351cb7709c0b7c29c7389e5b13cdb501c33c2273bb6e293854b11958e49f8791d6b6237ceeb10a1ba2,
    0x325c1c38c7fd7e4b1ba04831e70dedde4dfbfdbee5a4b90ef16dfa463c46a7da80090419d0b9dd22b96d93e99d2b71b2c9ca41a47c34a5433c6a6c4c1b68f71bdf830f39335a1ebdd1743fd576da214ff95afba8dff7756919e5c7b42cd40885f34bf6f50b0c6ef4b050e0b456a18d46d435286de77e7799fcee6270421a36797594afa165fc4573e7dd2602af2cc9a46654ad9e2a1112fae196569bbdf758386d986965744e51069c23dbed56a679792a773e0ce1f06cf5e8898de91667e4a0be71d5fd1afea3f15fb34154481654724a632a6f05b5a09cdefe7cb5c72ce1875d79bc79237de6e69776e9d6d4380d2e3779b70ab85a7f3f21bfabe243123629167148b325c0b66a426bae37e3a1acfe20737d1cdcaba7b31e0b08f8447b66dd20e947ce222c9183bb6d5fefa275b141b8b3426bdaf4b52704198cc320c1684ebdaf7d2ff24313d23432ea45baedd08a8ca3ef0b2212cba2de97f44db161b54efac9eada3ff4f,
    0x2b8e679307fa1476083fad21cbc962eb379fb95ea198f80746f1c2f47d6afeed0a52a6df1ac1ad82f65360ec9af1475fbe5d70cbf3245f0c5c22bf33207c63550060c704502509a977a61dc5fbbe6280a9a8cab65194322eeb3ba7f3bc07dad4b721382c224edaabba4011a6a14064e686f41590ba880c72f28cccc71df2a17b0073dbcf59481cef324ef598e5ab8fdc409db65e0e3ee37c61adb2d653c3e96b33a9223a8a79701ef089dd9f97ded96dc43c97fcfc45efef671fe8c8c4390b6a0396e930e61643b70482d1b6b90c89f4eb900f07681cbed35bcc9cf5d6497535ca3f29b4a1195c90b183159d174f5ac15329c4c488e0f27ffb788993f6c5910dfd08b327afa7e3bbeaca23af9a0bc8c8a175200da567fbfd731c7a6f0ee869a8c8d452fe5a238dc2da2c183dfb5cb2550301d9985663ccf6809b39bf87dec69ca4bbdbe18b13733430023ce08c8fe1c0bd571961ff947e1fc58d4687efc68bb76a6ecd6ec76bd,
    0x308c1a1de44c3fe704dd311f05cbedaa02629a669a303d003fc726cc7e7ba7ee95842caaec4839e8d4260f690c361f63505abe9a56125b7bed7880743ddd2cebd20998eac8586d4a442daaeff84927164481a3447d97e9cda4ba9a2ccdc5bedda3e9cea890556327fb4b24d376c2dbb29e39c32a05412760deae94770cfeb7ef8a9dd6a76169fb25c35572dff66d22cb2cd955bcff8317faa3697276eb2666ca8bfa69f17c9f1b3730e1ef0ab07d9c38034a37db1e3a336a589012e90115bcd694da1eee72772d0fb13ebe0347182552391c60afb6bcc33f2a2262965ea060e4335f295a3635b1fa9d2b9aa57bd31a7c5d4f16e61b611412a85c6afacce7d3182c94c220b3cd5db4530a3e41b8881c11379a038c639f1e12cce35af797d701bee5ebeaad221a32929d449b50e39901954b2eb9fc6e569c33adc9acb7d993a4662ae15b0fa75a59871d3761ef34f82116a24628f12f608f2af1684b0cbf54484edf8f2e1df18d9,
    0x2eae9e410cef09096adce21e55176394f3528d1ca0e4ff5cb7e158d2e48ed796e287d4a059da4d222267ea1dd099673bb1e904b42be6994e1b2476954db6c9e362038aaa0426da612f6c829b562451991030b3c43e059c0da32d11b907e1871158fba52b1af879199613ee2fa3f93891906f992a557cfa038dd11999965ace964ab962b1a0738e8bd487581dbff2644a468117b281e26fd48ea7656b799f4a2ee302b042999b6105f996cfc50bdff26bbdc363d03ddb023bdd21f7aefe54abcfa130f88657a04e327c8cd02eaf250f5b36802964617dea79261c70b147275980c22b6764dc0faad4567e0810395f14e2160b5b6892c2dee0ff0fc471b346383ba59a9572c25cebbb403e188f362797b9f76109216f66f6c8172257988b312fd8bbf9f2b99c0e11e4abfb54bd74e411e88eb2f09c312f4dc1c36961a6164de8ab47b669420a058b3d9deacc12e8333997fecd80dd7cb38c8c5021b23a0a929667b4401e2e31e7f,
    0x2fc0ac4fb9a6a16ebc14c69dd7fec6d930a2fc228ff95cc15f26abfa800292a56643b968e03560f77cb6a4c36bd1041f8b17ae8b7d39548f6854e58203094d769c9c1fae317cd8c488b4b93329ce11c41f547a9251812593d8836e568ef1df08a34d378bd2fa5e970444a841c1533186517c82ba9fc3c31c31a3d537a02ed63a8560f26c9bb2060279c1cf9865c6664d64bab6db3678a6662eda406ae41eede64ebaabe17a4c164fabd7137fb2d097372e3d9bc2d9c0612abc95c3a50df92b8f9fbae48a916f428bf31d19f841f229aaf4ab6b20132be4a333434061ae1682ba4b6974c9d7beab7945bf06cfcbca2ffd140631fb98294d8ef2cfcd35d5c7e140c43d8e7fa7118cbaf44183236debb5225b6b7197086d94ac07016074d62bdd3c6b6c9ac01bf444b68a5a11e2de06ef5526f1c914fb78d895fc9094f5b5b9b1bd58179ee03d3e4e4f90dd007f8c851232884a12f81f850ade9df7fbc3ea61f36fbbc9a1ccaf5b9,
    0x2e27f578f72b2bb5f7a49e3675fdbf7fc27bfe3bac825c2d310f2ff04990368ef48cba267adeb3d7e3d27dcc89c17916d6635bde82e8b0c40620f3470978dfdd6bae3b199b21d4679f98b8615930fde2748aaa1172969136b5da9602c2e1ca88acec68d0984c2b10ebf638bdf5d33b428fffa279182b9a54c1a63ccf466f8d0df28eac21f7124cedf6197fd15cbec65ca1b24bb73a8ea0e78817d7d40a256784fb820197f742aff6cfc03b69de8940f6a42068ed73be5fb96af595c0b4af033c89a0e3a5c86d1bf8d8aa4889dc5729e858681b24e62da708b01496989710d0995d4b4c491be80d475cbab472643e06c7a5e8ac2b811f72ee1ba9b776e77691da81804c2cc56065def1648d212200c0d88ae4b1c81667ccb63cdc9fa814ac4dcd6cea9df2e32f3f2c8706827a332336f9fc2d8006a61964132d06e3df8fc97400f81e0bb0c1a1ee503f9f7202c25bd3f2b30ab3d74cdbd7c19764de0d634a88c5757c9a60eb76f,
    0x3036e1b2b5dbb545d10f7837420d5089dd6513a13659b6a422b8257c05ebe94aa29c3056643cb63f7b41038ba19ccbff130bb9c34eff3ee012771cc277c7d6af3f7841eaa1ee047d03e0beb3be7e4c37de33e4eb27351dc63481bf72f47e7d534986a3a1ef65baf4f153c8798f010009b9404a02739996acf1df4a3e4c61da54d66eb014f712a36e773cf338184b2e32ab46c3dae777243e81c2eef72582891b7c60400d431758b9b2b915409178b0d96b2176d0a178a3d72a6258ed61778ba5144641b60796b5a6356023a96d50e859bcfef04717bf39c8766b8c6c407617f46c4b766df641aa9eae61876a711f9ec41372cbe51cbf4b836d2b4258333a3896c00198a6e437c1d475e0de76fddafef60e19dd70fda65cba975769ce7d15f2d810e4fe0e94c3bb9c6b387dc263e94cd54359fd287fd187e6692c66cdc5ef420bab459dc9631aef1560d12437567651d0bf021c9514824393cf6516f62e3a9ece238c91bd109d7,
    0x307466d582eb4ca0831f296dac5a450d457da923c9a0f42d071fc0d53a780ce7f80ba295e27d5d3c0e8a2ae895b5c23a5fceacc21b2cc6f6d756ce35685316677a01cd342a893ec570a87bfed4b43809ff3831cb7cb1f10c37fc66c795a10f973a281e4f73bfd265150cd3604949fd82721e4ba4882c4b1478e771a4cdfb727f43adda87e8c10cc4a3e3a68e1562a46908ea9adb7074a2db8226bacccefad9fbbfd48a5b67b29b1efde7aa6f3c5e5ffada54e0620393a0e8c610d65c1cc835c7f66efb189d557fbbe16aecef3e4ab59a0859021d74f705bbdb1eacd537806c5deea564d3f9ebaf596be034e921d391b370833f707ca080d36fe5b82d31bdf1c00fd307c3ac1f3f741eefcfafeda4dd94cccf525f7268e699cdae7eb1a498a3ee9af85f6f6ec4c206d3e1c7da97a04954bb25900074fad799165d10975be1bdc6362e08dd45b683fdc50eb00dbf34dd9245d8024f41cde5c2b97bcc651c6c87adb32df99d51c95,
    0x31ebea7bd0aa7c90a96f58a2cf7c6d1541101574b254f4b0d9376a974f2548ae5f264525c212d804758617f5dbc0d7b3a392f0a0b536d38635ff022151d9ef7fafb681afa8dc10ef602af97ad36c60a2793859240d3fe741e3e4668b373e78d4c1d29ccf1c612d2e00eaf10ace048b4c8c3d1bf532d1c2695a13e3c8929e27555e43f4371f7e1f145d94195c6307a679b41b0e276cf1ff6b37a14e184669d2cb99168afb95280177ebdf49c4e48a3306ad0b24af384c597bc80dccc1b8a3ee304616991992d889e6b4bf0ad961579a63bc59fffd90321b4b0e86ba14b6b09c7c83cbc29cf916e0e819593acf65331640f2fbd07367315d83a8e00dbcb3af7fba938963918ec7ce0fbffae6416d73034ced639d8badc9ba0dadd79e08a70d481c02f29bd952334439ba23f74adc778f3c2c21b502d4ffbf477fad05a33999f54d01e65c040982c9e03176c7880fd7bfc219d60462bdca34b917e4a688d857e9276b512ce3069cd,
    0x2cd61d9bd8c92880b8ce70fe884d104b73fc29bce704758101614ef009a5a2e6061a0b0b1b627476d86991a77a43ac0ae684db486e74915e9d5f4364a71d5a7eacec7b77b0fbafd31e25a470453020c67c2dfaa280f49262e886769d29b75bf4f04c2e5ced3c3b0695d970b8b7f6ac7443320ed78adcd016c9c74936919abc29348336f92a6c04563bee226edc860c0961725ff00886d67498a90d403bade9b83b182546e975ad1377cbbd82c2cd23a7ca8d4f0df6f065b81b7a0ebec01b5b4a304bf3b3f8312c2609b857756101d218cdb93d29790129ded799cf4deb3849ce27e9d1c9761dc8a3cb91205db160da4a08f909aa754395fda152bfbe091511c4e55e4247d6da834d6730182abcf905c973042b5a2718aa9e1e351eec47fc736f95f1efb1b6ee93b725449c71da75bdac6af79b410013b88d3a91be51fc69406b453aaa2894f030e20a5d2c96d9b22d1e870f328e6d26e11c99271815602190486b9471be64c89,
    0x2e7a207dcdf53bdd579d4016c7fdd4d83a0742a48750c5a986bca02dcea0c7553a2e672f9865f65a450b251871d7c832e6a85e0b1ed2157a0627d601b9b5404ece2ca4cb7cdd223f571f2c055af0f7e5ba34666831a52d8db16ffac89ed2b371c8e630f2cef3b128e97a358dd4653afa6112b8c1056a91c8cbbd9aa87e514941154233669c730c43d9e8326252c401270f0aa865564d2721030d1ca39ec41aa5d21df62805f9df15d73579225b24753ac16333110a95bf3feeaeed3e4fc81781444fe3bbcdf90749315dbccdeeed054ac298d5e47d3714288b62b3c4799174db37bf74664ca06ba3543d9a569949b4a44be6f7297b159b32580eb228504928ce80cad55417db6628d08f08e3ee2adf6021c93dfcb03e11aac2e5c04574372851996cdb7b93fb02d05c749a2af9bf1455d6b2bb7480982b2449094a58594feae054d281a947a6248dfeef26ea1cb9f133843d98800cc8ff3a6dc6199f87bc81d183acdd00ffbfc,
    0x2e824704917a45b13d4fecfa4b1a92ff685d0927faf0b96906242fff8d750461e7a52ce9d41bdf5c491ba1281c6da0472787963b516c18de25ca1b7ae911b5eb2a1101d587f9fc3937ec60c4b63acac25b4f4d4b64bfdda63504aaa43f14ad4395749cdf33af46c3e5ba6f71ac264f14b13f6189ba0524185a1d78302b969489c034173c0ce5bceaa0158d096293fc70fdcb278df2b79fab301213fd2c222f5ad3b3a023a5f4cd02d227c36a440c63bc836c14792a9017c3acae9a44253002a4df99860b94887cc840d94ce941ee1bc33368eb057c6eb7e6688cd9e3dd5bea234e2474515b4a24bbb1b158a3b6bad959d4844fa042a31f96551154293b9630dee82b331cedfdce8b3701ab1fbff04ae3d9f3133760ae0fd2e3af7c2bf0a623d02ffa21b8a2c2f96ca9fce422ed1eaf3b26b2a119d5dd273c44052ef5636763803478349b821e60633811d6ed99a97be0e51916b0c458be279bb9adb8489f28246f02346bf2408,
    0x2ee4e62ce6aa15ce7e7adfa744d4e3e2abab5defecc10d5e91e5b3a18bbefcc735a5c88fc23a34c98dec0f80d9d04d7cd2fff6b0c3f8f3e8499af9c15584ac7ebaa325c8ac932a8e5b699e70513d86eb1b9905cc0a59fce12296d783f277bd5d85e8be047f8ffa3921e8f09751c2956eea24411a16fd31d67938de3de6e73dc646572e7100585067ba524adf13875402237274ae20b97e5f3bd423870d36d4a70caec35d7c4e8501cf0b5ef5e8b37f0632029e4046fada9048b06143e9ba8784588650f739acb0650b3d1058b06c09533052445eaee1f84d38e34dc34e915f3b30227af55a49317419fcebd81386fac7af145f073634f7a57d32bb4f62b30f615cd6504ac3f39a623945b6d84f7f0c7b71554bac14dd4ba6ed9c2191fa298cb8f9f9e778be8c63a1e8a6d40ea3ea6dafaf5daaf1dafda126fc82cf274107c5c54bd768fbca172df3f0a5c94e4e9710a8b0ad5cbf243b68cf6b20c9ef5af1c88079cf6937cfb14,
    0x2f77018ab260d4ee919fd7489449d8df474789bb530ea45d35a4ac1527e006b20e1e3a1ef74c9365f7d58e5ef0647eb6f1a8e6ec522641adcbd2d42395a4638b95cba733e4d20ff34df7302e7bd3abc38ccb3ce111ada29dc32e9336e93870f83ad4276e1300021df76854817c55e5b73edca04c1d79701e041bdbb525a77236659734843c46f5aa3703a8b6ac372b3e19840e2af730ddfe8127ccfc51ecf7c35b73829163ac00f2a58d51a2116d3ce529ce7805617353b48304991ed261e78005005a39f97de06796cd5878d74ae4784d6f8057cb31ace577f60f02a9aa74c96d009d322c8c6c01a426906ad1b2774fd66c85098204fdd323b8147ceae8ebec41141d98466eb7bc5acdc1ae97f3036eda562804dbab47d08cc5d016c9975697f2548cf735d8a52d50f1d3cb03f4b901d90a1e166f2639f5ae2f22c4e6361b39cb6fc6a011b74001cf21c2830ab565c216bed75f81cd75ba5d60387f2a67a08bbb8011c1835a6,
    0x2f835c73719a6d2bfc8c2ecfc8bbd428acf24a86b554d76fdc7dc0ff7997614a3c0a90658f39aca7836f0afabca9da8809ed507d45e516275c2cc5b83f51ada46e9361ad1b4cd121fb95e0dc6b9d02cc19bc81e9e27921b5b28ff6ae97cec007aa7d5de8dc49a49ccac0ec072999e702dc9f7cf28144a61c09037f1543212db08a231d8f939fac35ac7ada4dee92833550235e67e57620a7b87c45f43afe26039c86def733936876952e2e8a9786b8cfef356a3ede4b1b2f90082dc1f415b52cb8e75d755e175f9ae99a32a089627bf1c32237e582e71aa9397009be283147288f4a9edde356924423d1675ab3dad13b8be92ce77b4ae8574f2c1f2a3b926e000d74d20e11e0d7143ea7a935e49e495a870d5a121f8065a5947a883a33dcaa762eb91b97af580959a4bbda0e5274af7db16715bcf7c3910b60ba136f726713d806d6393bfd76832cba0e97094f7a9a3a99af2b0d29f150c70d9835ae182956ebf31190fbb645d,
    0x2ee538d0d9251b97640fbcc9a33d4dccbbfb10a71ab27989955364faf7b4f95c7151243ffb0cc39979c025673710cf61b17a710e5289f1e7f9f27f604849e92560d7c0e9c1e20358412dc393dcb044fef8cfea89ec0fd7e4c6b6aee2e9cf82cdb9c9eb460f2d8255f731f18ca80ea6a989799352c8827eb577d8e4f2f9f51b539e00b425d33b60c55c387795b472ee98ba6a81dda67a78facfa4cbe4ab80257ca01d8696c41a15b997254e2fa946f50fd38728fbe50689badc8fe363173d059c4c4dcc26836dbfea5bddf451abbe35919b0347ea7ce022a45a3f0de1da8564987a6d9ca7fc612c11acb1210996c40acf7b9a8eaebd34a72550fe5debd3704776982a31376492be3509bce5bb929ae0beb9eb42bbddbec5171494e64d162218c086fb33d7a77acc2e1aed619b0c6e91ace61561564cf132738a1bb7dcf8f0a771d3c30abd28e356a6e5a4b6235ae9f6468c664dffeb40e3dc9d814bf18bb5f3d4a6d4f93bec042,
    0x3098e453ad5a586b61c1daf3ede463a638a4d1c2a79d948f9853d3dd6ce48b38f83083c778da093969df911c917476a84164a83de01a35fb55c354afa69159f0b43a3273968e3de88d0e7d55c10a9a18aa7c965d17b97de1fc4d0d94629dca4885dd489e21fe1ae86b469260c51c3f3f11ea320042933434806b704558b334c2542d2c964f263b048984e795e358a623780c53dc1caf5e41ed7b3d2caf774e7c368294083fe49a3cfe745bef9960a03962e68f55d4342bea7c71fbb07d1a2a77190fcc4492f07a0a5d78d9d339c662e8f4e6411dc2ed42aa0102243ab1edf5faa776a38ca0607102f31803ec5b57e3a99531c510b4af02a008790d648cc9237b2d7707f8896c18db616bd6d0218833188abbbea7a13b649d6574c921757fdc26356ea0561fd7fd431b800947b4459ee1939e3268c2a060766ac19707829677db4a9acd4350a0c51c09233aa6d016107a394141b5d6c22ceb4f57e6e23264006692879e9150c2c,
    0x2f9c16082197bb63780e76ecd9fc3d75761161042b6895892efab5c160af06863b79640cdf69036a6af6746eda2560e65e087174c4bef61aee1c8b2aec68249c5721021614832aa186c5aeb4f48e040b403056962be345893d98137acd6e8cf11207caf81c9bd3cdc94744ac617521f18138c2e55ed6717d79a7b38c99c0918f58f2ff2fe4ffbaa0e758495413c986fe90c2199c7109bc7ad33601854fbf1df5c4f87d8b5f8df2df1c927bc10a0f62f1eaa691b9e6c7e5372f2f365302b916f0308acda73dd7c094a68b1503b5e3ac5a5ed4102788e46f78e61fd11a21fb45de4a17cc3c68367875c6d8e08a7e4bc65abdbda99a3c251468190eabe4a096f1b07c4cd527c7091414bc4a017113dc2a3e60e319a7405ac464285b306e5b7d9d37be45078c642517b057ddf15d2f53acc52353b865ab2a8c2e040309c242336128bbf9380b072ad5677903021cdd706f3c847b676f93824311f07f2e0341e4ab17d6d5c43696c3d,
    0x2e4299fe34af99b5f6e626a03065a95f5689d99e0bd644b3273efa63c042e7061f375dd7b3638f362e4c2041cc51ba2be3460a0462f59ad75592042eb8fa13a45e3523fdc9cb2c834c2b9f89b6d1aea1b91f56e15d90912f7751bade6167b8367230a8b89bc0802f0d2317b4a0f3967fa80d31a9eb7339e29ec84e5f9a5514467d429cb8ea6a6948913d3b1999743aaae23b9673675264b093d45c87ef5fca69f20c57a62479384dbb552057bc5e9fe197b0fa910effd0589e7e69f2c3bce342ec3bf2acaf68a00358475b3ac18564b3b0d095d4fd6012f351cb7f497044b5d490d9fd5042596c31c61a58fefafb78eac825da96bdee5c7d3f2229d7c558c58eb91394003e18dfa87c6f6b40b3e535dedf81a298d5ff46d92e534aaf4576c9f59e203c9d0cd2d699f056922826e6c5dace08eeddac06f6bb649374ac4b7f6420787dea6b3475f9641b7b9b9699dc685aa91f45b6eb133d63b8782446fb032dd34d6726267eb11,
    0x2e7b82385a194cb0fc74a8c15d17fe96d02921e88b7df78f1098d7a527d3625fd4113034ad5e92089332fb13739bcf091afceb6fe35bc02e5bd16650b3518502331cb3669ab5a7d7a875c299559c92b7fdaa88c29f57c99062a09836b84912216847fada0185128864f6bf35bd1f3bfa31a78edefc768e3b96c9e3d70370df7025406ac3f092ba2ab8d3bdc7ab36bbb288c685ed94131dbb0b669696cca59f594f20d60cb8d59cf9da89a60a67070efddc5390f85988c6e457be3639a8fa3944bfdbbc72cfcf390205143d24b1499f8eeb08de0697a389fcd5cd6bbdc260b5e5bf70c8f460161c7bcd16324cab7aa3f91d11e9a211c0bc82cb26b22945d24fbf55e760473cfdb9ed71734d992d7f28959c603ce5d1cf0d91b21748f290fa6500faddc453023134a9a44ca5115c67af75d6155faa2433f2daa6779ae4569a0d0e865ca3c21d66a2337f46e8a3df01a60ed96659497192f7ddf15edb4c2dfac0e9c3c0383451c15,
    0x2e179f620e4dbbf55ceb985a22d67d162a0a0d99858177041c0aef4533ace84874490723c5717af147803c98c54034331ab5166737f52fd211daa30f36ae2db1d4ca26b05c4de139893f2d2aef7065a551a55a45fc4aa2262f8eb417f13a3a61360d2f9047c839a35c825f0c51349ba13f4eff8fe3e0410f57da18d1613474ab053648bdbbbdd830d2f1fd57828c7febd727d3f42735cce55e13f4fb9cddfe0555093f8596567a3d05b6a636a2f4890c281288a19e596e625af457e670ba17714bbab40bb9b1700750185e09472c56d2d592ac553d855b93d76cdb02c79f309cc40121cc37b5b645c236e5057f0a41eacdbc244a2e415101694a10db0e3c17f187574fc51e1940c046b6370b6967a9870d2f37bffe5a824fed3b9b06f3a56c1c1a753564e0e224b01ff14c820fa831990ecdbf27c3ddd00b498b803efc947a5d4d9a1dbd53f26d5ccfc5b85cb0d59924e5cf65b8d8ac9b4188c035f5273fe7d389ab85dfbbdc8,
    0x30d13cc1bd46b3c6ee81cd9fa2b7dc91be3edaa355f5bea58d5fd6f46d21cc364c0362d318f63bcd1bd204cac51d4a0849d358d6c1620ac517f1a4b1bf559b49e1d6b7168b1efd83c533629ea85c4fc6d1aaf91d74c6d10d01679cc1b476af3031474bd418df76fa4a61cd0655252bf9e1b33e145c46501618936d217412bc81d1251e985bbfa537ddb333643ec56ac7da1e61f47d12e8c287c80ad4fe0f074d866ed332b7b57802693682e3e84f18d09ea93a902ff22d126c98a786b807510c809eef829116860e14dc3088faa783f8d8515c1b98e8534d5e5c3907e4215e559c5460b8509bddff431abd0f8fc73a8182d8a0f7397c51b753b34c87abdc619e2baf7b65e2a375da88ac36bb757f80037e797dd7cce500755b2ce7b479c3b6d63947428cff0c49f122dede4cf24c056fd54235c4f4cf732d4f76e6287d90073fd0cdd46d58f0cebb100750e7f42949d8dc5562f6a22f9b7c688d4da2605e28aecd8b2822853eb,
    0x32352b97715f0b1991ff79e7447c559250ab3b936c6bf2db92d62c46a05ee5f59114d21f3d085a20e586edeb9c5a753db20ad52bb4c4fb3aec0f87d67b7d726d9ac5870e61e9876407d68f53197a3c993e7c5fc76989dafc7ad171971b3475de91b66de7091ad518820f4a646428dfa8c5434ad64cc8104c39d4909a8f065821cc329c6bee844282c63f8cc059c912a2fc508cf72c346387786e33b44390f36ff971bba2735bed13d957f31e7f056f109f1f2167776e7d9e50d2807301a36287378838bd6ecae9f668ee40571b8ade26612844382fcf61620d9e9096c6779bb51e996d1e65a8bd663c434182ee053ccf9a765744840d8617ae8bb302548f6513066410770f12d782596f45d939c32b82caec461130004614680873bf985e7208fff3641f8f9ae53ca00369aaf601890e198409d0c56ee408e8bc77cb4d71a6e399f27310fa4e247b0df2ac3f904af6f50b60c03990d2988e0e2cc390bab69b4b68f20fca86e8a,
    0x2dfca9e56e8355a84ea5d184f7790b495f49a3a0fe02c082c39920ea2df3e7755e2317429f4c380fae4d7b6d80feba7f9f2ee8411e7cf542d5e10cbd5f2bb3ab672e77e268352b8cc6791011d21e22725a74520359eb7d5ad6fb35298cc5093e7b171160f13a3869e95877e70442f0597fcd56bdcd22240985014d3ecfdbd3885820e2e18fa5d806bf27d66942e01d5210f79dfeca088222745f406617f9aa50a025ffb4f40d2dfc2e1c94046b321592b98f396f748e729653e87cc38635f79fdf346e1d8d4e449115e43de5d499b9363f0ec8aaaa4c1a7cfb62f27b80758810cd742807745cb4a60540cb199558d348ec0f1bf82edf1311f1023258cd2069df18577744e6f58e9342a8431de5eac574197b8ff805d85b08c6d1f769b06b39386115dede8831f1a48ad56b4d837f84d411fb95fba4686ba014d253bf0217f14a6c7867a187c7164eea49150931f60a0ebc5b8c773edcea8e7fddea20ac00f655e43fbb014ee25,
    0x2ec7eb58bd804ba4c07ffd278a2d9f01b6ed41886cd021f29990f54e78d415fdcde1e4c285b677a56f2cafc3600fe20fed47b51d61a5698c31577d20d424f65816c19d6d36d6e6aef227398a00e1688451f56112e493b73e9fb63fc7ad5bc7c6ae658b954bdb5fa05f17193e71b0faa79adfa91fea798fc06378e1e1320f6476d30ec992f6d62f04d99e825362e6a4b153961cf0aba04eea77be23151cc5fa39473b2a19520ba0c80ffab72e10f072c1ca3e78fbda72dc1d056d2d4d69fda2767c69a5396c6c3c4cf19badae2148ff23ffcf02d6358b41e1221ff927514f1a9e04d488c8465ee48df8fa70dcfc5b1e31d9cdf33827923199e7b386feee3b29fc048cabdc698a26365ca70d3f76b9ba4d10800263472cfff7bc291a255db41615f760c99dffe9e271027d25c2fd9f44f06e7399c50ff4524f02f639fa2a651eb2371d82fe6ebe9b22e00b56acc8f5b4a049fd99d29e249be017158820b8f21169f6175fbdce1f3,
    0x305e52e2cea97949de426ab43f241dc928e6c72cc74941e808277ce32fbaaf1185ccd6d408397d600726f26ece75643c7734012a71d459f9512588f31ed178fde10e742969a6547a0f50afb47ffb7820582c0a09c496bec9d855f3d3b3761ad14bb77f7736117e3f46acf68afe7d97e6e752eacd4a085b7b6e1e33dfba03daf3799d090e1865ca27c5a70206e6e56ec4ff85ca74966e9ca570657dd78f22428f4a9a31499b34f93a6c5b8ddb9eb9ef9ea6a3aee4902b29c3a605b34130417e7cbfe294f11d1ae86ef4cc7e452b307dc8eb27c7a4e9401b3142a7fbb49c5ab1a3f5ca46a0aba96ea067e5c29531ab24afdcb27b225d76af299ed4c4bc99888709263855393008e2fba98ad379cd653ac7722547796aceef9843fbeb38c06ad3760ba39b5fcc981f269c2b2bc1857548f6c3f66751c1d9a354a53acc154c603fbf4515c77b85c450bbe5f11bfb8279d475eb45b250794515cd3d3af92573cebedca3d381f5002d1,
    0x2ded8733eca3628920873b201ecfce49747e1f1239b5b14361cd36349eb34180148820af901fccca49e2a016af59a7aa91079a375bc60b589773c9f275eee0bf146412fab28f823f9b3d92c30bab6fd77ba8c0b29c785f9a51975fc0bcd19eb27af3526e4236ccc2bee5063411c239fef8e7ad0d6de47d866f5bb3ea4641a9c686716779b19bd7bfc3fa3ac09e856e39abe78d7e43d5d5cb4cee8a17b3f6d4f5e1dedc1ed26ed143370c521defd0151c07fb937423bf073c4298a5463c549f783f3aba0ff7164815d266a8e5c916c20d915a444861b6806ff1f61cf608183264ac32ff9bb4753967ef01fd19a591fe540d98ced72a8281e7c509ffff96cd413c7d898279f3038763f8c5a6da5a2e9ca0cc9ec3de08c9ab48c49ca818c10ffe57816302ea3aac0a1d7db9afd79389ae433642ff2cbc8979dc734b33e626bafa201279c58a812cdef4a9331a9d607f09ccbdd07b59ca0e918386c7767021b6d2a83b2b1f8c4a016,
    0x2e0ed41d035c0e5b34f8f43f99a22ef80124ea193fbf160b5e2ee6eb0e426d19d55cf603f6e29c48125265473a37294aeae90472cc6d5ccb690b704533c05cf73e0349c89ef8464eff3ff48177a7d422ff8fd0f760ccfa30069190a8b5a0affd39f191823a92ebd02e91c51e985ce0cd0f6055af899c1e88f2d5760a94676b883b62b1d2b326c31f856538cbdbd349e7a1d36a989955eb223e4c5a29735217d9d84713e49a6df8b016d8bb2183e2604a3bf046bde128f9347aaa1322eb95c01c3b85fd2dfc43c156a708520098cccba1c107240aa720eafea6f835d41024db8bf1950a2016e17b67a742a40de476a96caabe82ae17d66eb4c37be374e8cdb5ce88633955fb1e9db7c4af7121e8b7cbdbd0f6f352a2cb73ba8ff92ae0a8e789b1391a0f0ee1e1bf93420296968e84437ce195f09db018d99930393e4e8fe8bb6720b26adeb3ecc4b3edd7a1150c2b6821ab131df4f6256dab174495e9f3eab5643c4cd1846163a,
    0x2f9ab574e2fdc4a06848f5e1a3168cdf2b928d14c7d55f429d2510431a635013b8773c87a956fd043b5f7033be69e0d1c137fef33c7d50608654bc3137ddfb265e823b2d17be6da8ffdcb4e2fdd6fb947b8f7018166b7a2144411dd6a31b2201b8a3cb167bb839a3a982b547ae3b3faa9a78ea39e087919c3aa9684d682cca54fd7a1ed967856d9fb3d7c65e9c95d80d2cb7adad692519c03c50dbd8e3c96f1b7258ee30f6796435fb1edef6d6d26134608141901b6fc0360d2ba8559715837c24b8b5e2b8653ee5ae211c6a040c022204feb9b75bf3144cc8915717a3f7c018e7cf89464eb79ac5c4cbd7ec1393a9b4c591c06cb8af3fe28edbdcbeaaf811ab814055c59d15e529db010d6b1cde4a48d42a078ace20a331150bcab7bd2cd54e340ef924f9b37773392599b9b26c634b88beb04297f19bf87d7b9a8c1d3d340c6a8eea674281948015f089cb38dd6af135f0744e4f4c63c7b835bd71dca769aa3f54506491e6c,
    0x2f7342bfb26e71f13d27bea7a5d3c258b7a41b6cb4cceb2d6e897ebc8388664062aa8aa767035c40af9212d67074c1f0f5ce207dfd912a927a8b42e1862c28311787ca8f01149248ae45436e5ffa0b3f0d8c88b48a27340c7088b70e23c2079e909357093810effe63930ce390e28d2b6b07d4acc4fde115cec2bacdf6d3b1ac9ecf8cc63885a0eb54b2a1262ab591ee7940ae30c7da4202808b745f86168700e21e2db11db07bf4fd817ee7483b6253b15be474510643d6ddcc8156d32189c543599e4ae93ee945b6f03a644fa80ed8bf81e9dfa613b171cb35d1f263799fe393a3f6a1201bdab49fe325961149a8f01d7c5b398ad9cf0b4fd889b2b1be9e518a6911235f607b1ad26810ded428fc2ea26f58ad429e96975a92a12c018f7e880e323d562624cedc1e585e7629d8a0f1570101b2e042f45028f393cfd768ab4d5fcc579b92e65fb4bf397598036d7527c2ef82b4f069f43a75baa7b5eeb0dcdd6ae0e9c63fe04,
    0x32edf35702a1c3220442c83917d89cf9c3c769e5d5c98bba24650ed1d8abb165af90b4f8fce7bf5599cfac59181d85440f1b0465dfb6f0af4aa7e54ac21750277859c008ebf2d1502635f031b6bc36d647c121ab4a2d246f5c30dc6b896d733a812638d58a2e43b171e9017ce46f14b6a8afc0820f5bb7421d0b90b30152e4f1cfe43f1d49c502ece92b32f599a7e0f408e9e056cf01f453302500819d820468c98bdc669e17252d2eb3161f9347526f4bb4736572a85f53ceab4e8b303fcadfe46864812e9e37df7fee1c6d2d80a292deac9b43394eeb15d899310b5fe5d163329d2ddbbcc2bb26ddda0130588d9062cf6d001ad0807149bf2d579184f35ff517a33c81d264d562dce46980f647860601f1d2459aa44a93c04cde6abb7adf0b65499096adc8db34cd390ff03f58f455a3e630c1b503ba15cd79a6145fc79bc26e529dea577a6f7e0da06857c3443145225e46c1d505baae1b1a669a9b92834fe95bca23caf4a,
    0x2f0b1e26207d74b1776f33ec728d315a6ce4e763c0fa99c021142b4ca11d43a16d35dc8df5ab6d9105f0df84ef2076821e760e273001f995dd27a7b972c31f02ea905c13462ead0b46f59e9c71633baa1ecb08e4bf35dbf2fb210952494c61c2c4d00b4f09ef1321d05282d571200c0fd32183ebc4a8e9b5491aedf70b077bc2b07737776b1d8bfbc164245ccc357d294c289cb4680635a456ba3627b74e3d38d31a524e7a87b7af09daf88191fb62763ce06e9d0a2d1e596d03c4cfe06a0d9f57dc42191f80b72360b83826b6840231e736037f84a05f9cf3f85f13e00494c8144411dc29f0f2366c47fb8c6e0a877f4b8b85b6d5e21f6e1beecbd5e5621e9aea7a29339c949e25d287f74913ee3c524f17236024458da0e03d1302ac23c2a273263160d4af42b2979e5527f7a2644652bf75d97d81edb586a5d62f365e2f873fc29131bdb84ace79b261978d7f31724e83f5e92babdd88bfffdc53175f9477a1c242a12c4f2,
    0x32b040ad029055f1bae4968bc2b6d1ffa493e47109b877aa98bbd0ec8694d2afc901119707ae451870ab1891252ccc5a35c11ad4b778e2aace4159a3299624df62022e73085083b0e7146d5e417e8dfcc8c007c1a5cee43788c3ebab4f96943f66d9c24d8b177a15ab3d56773dd7c5f3adf4942c91d34a46a221e6e8a60ea4b56a64ca5ccc7db4ae81bc14bfe949f34f86d98c4154aea891cb6b0b8525e092d360a32e31922dc91de298b52d32b046d28eaaa273133f967817ce978f0065ef9e0e030eba932b260dc57c8ee79a16c624ca3ae693b7041779988ce20737c8194650a646b6abf1fbb821c62dfe50f345a969d245753b4be0774beb1a3be049a258878f60effa14a0e2dc78a3d3f8aa194f0f85dfee35af106f0453e73437f913fd03389f456f06ede819182b75a5378a06e72038a36de5a2c4679cde33111f81bf31ebafe3b3aa94a6aba3feb90d269b720b52dd2e1b6a990354b875e68aecd33caa2214b02f988,
    0x3219dbf69e48635ec0e8329130a3bf191813d95dcecc102a7be09de32a2150bceafe8f599ee16f1b8290a779253f32af020b782a6eec097d856e6c336ccb40a7317641bda0ef62905972257cfc7db99156903eb5f2e90b4ee72efb102df99f90f9302da37303acba324de29954581d8540b33d3629f8fc672b0562f73fd1222e0f883afab94fdb93dc1feb446bef589176bc67f0b2b95abd76dac7d8d4fc42e2eb3b047d7347758155d4ac8297c951185abfa5e268c409ebb3e7c714b873558fe720075703c1bf174d6c6515ef61900ced85c0434daeae94515b1c14f1bbe3b10ec193010152a6b09c43471bb2d3605f16e63a977f30f4c7ed8d679edcff1f2cdaaa1effdc9777a406900d4cbb9567d5c7fe799955b7518c068fe018fe0f5e001a9088bd790b05572b4e94d0cb40085f2786b9a239fb513f9ebd560ef1751baddaab2459366c8ab8f7c97009e12534220a1926aac10172b3c6ca5d66df194eaba27ce391c9c0d,
    0x301eebec0c2526afc2a754944838d4b7bdee45208fc95d976ebb6b196d6d2710c1e2d2ab8857e01b99e05ddf1a61c446db212bbf1dbcef8714eb1cf5c4892cc7f6eae8737f48ab2cf4a94f108d68299b75fe57e4e25b8415bc70ce6dcc6e5f63b94b35750a284c039a7db60d0716fdd4efe3aff71cff2678550d9c334a7e1dc6c27e680a26ccf8e86e4aa2befca7d863672a1e996e3b7792d5c3fa3392d9bfa73f66e8fa826b72a927b72a6de983b8479769d2811b60672797b35ec88f121df120d4d891682b8cf757baef26d5fa61dd3ff26cdf2ec8cd53558edcefb5700a8e2755126f7e4e20a7cd7c6680a399957013529daba2b881d542dd9c1dd5f32bf7e90a8227cfaceaa1e2bf00a6abe57575a168b640308b1641dd28f4f37d30b8b77755915ff8d004bc6efc35ad94136da1c104fd943b2f78a8aac607e4b55c264a5a3676671b22d36077368fd7e031b1cb203ba9c3ed4bad4b2c884ae24425de23b51574de5ed8d,
    0x32be9270f31852d39450657d541214c1e8b092d80c7658b7072167b725aaf07dc0864d5a05a823dd19b225a3caadbc24ef5124684f090192b9f28687ffbb420f5ebc395ff6556c7ea91d8f5d655140508fd84cfb20940dd46f8db26ab97647883c55a31926c67972f6b0e96c74bfdf4a3202f4dbac161591ce7424e11cd5179ebe8238eea67c9a6358366563830e17209e24d2d5931574abfdcd47a808ecde7fbd526133093c27d7bcd1ebd8a9495b9ac4af7812d5cfe210c8b8c910c48b6d6afbf456501fb4b37c9558c9d349f15d47d4f5294afb28b6b499e95355cae4b061d14ba47af13d4f1200ac2846c8bb9c39944918ecf6a4ff0183bf60b2c335ff17ef94d620aacdd030179324cb7abcad269fd58221d8a0e0bd00c7a5e09c495d837ceecfa39cc3f7d7d4de5e8f48b79f96d7f37190cce399c96804f077b5fe103a41c12c25a5e178de2e0f8aec280c1ba70fdeafb947375c18dc324a445b49fb734d71a6305c7d5,
    0x303e2be73a0abafbeee253d624cd9106f03fff18b0fa1fa6e83012f395f5018afed571408673fa1a30af3d7cab5e3b5cc0f35823fce45bb8e91e76e52db0331e42d7972ef77104cc708f76f5f416683e6d1b402f4f24164a8b0c82c9f8358b6085c5d4dc0eb73e50e41ae99b9e856c0053ec1ac47e010f1f50b2c1f8c52040a83711a617c1c931d801dcdeefd22ba29a60039f5fe45cd79ffe7633298921f19760a99a1dc234f967588664472508ba98257332ed51523c85eeef8f2f1e141fe933cb4d6529557e10370261e8edd5975450b17a990a6040e05a14e2fa4934532b2d6149aaca3f5d6d9b86e68277ce86134921677ce1094567bd9d2cb601400c6b42667b89997322326f0669ff26dccaee0353862d3177a868d30233870991ada3a9d606effd56a687608b756bfd85f4fb315fc3f8b1b8b995cc1206d877c2aa70112c1a8daa410d744c850dc774ac3aee7be899db9a2bdadc8543f5c9ee55351d41b30c0c6c2a7,
    0x2f44b42dc98b352eaca6102cc437b6191c3d36e3120081c36172af3a0417ac5500e8523962d221c68979ec64025d4ce74c7fc598a6306ba8a273b1a1c23aa51ae98fddbd2d11700c15e7af0053ad75806f133948ec322dda04cd0b78c74ab5df1861aa8c1c7c86051866267892c0a7cf268f11d1369a38bff22bf42bbf835b9e5298b9f2f21745b93c2305a60523236c6d48855ee8ab2b335d79b10584f2b5ac8de7956dd520ac262fe579efa9733350089deb6c4fe52d08c2d5a92824135867d1d4dfb4d11e58759bcc36f0c19764a1695814bd264f42bffb90503fe24c46ff69c71d7af6eb10beb4d5225958a294986281d4a92f19fa993afcb78a0a9beb461795d2a3f494139fadb74c9eeb9a39c77cd414bb67281c36a04c4e72da0f44301d7a511abce282e5c8938be9b66993db36536f5888a092357d14b267863a8e05269a5ca0cb85620872c59ea839a06f856bb43a86b6cc941ada4ebd4b2bf3ed8a6754504f789d5,
    0x2d0976b6994904c482b6ed33388d9f16c7961d4861f612db0741674c92460c783c5d788ce0f99cbceb7227fe10a071839f0bf0b1e6f384fda8f1537501be4b3533f9bcdb512f97e785319e80f11da9aefc8263f1d11db59262349d233f0e02972752f7465ce3ec0427b369d090d0c786cb193160fa0238ca5a41e1dddf921b9335743779c615aafaecd450d35a79166a7e2af7e7f08f8c7311c940ba1f51e8544c1ae2f5d4ddab384812df240aea5e81a44adadf16c80299e72a75b618c3424e1795d0c32f12dc69a0d6c9bb13bd26e08187162561235680efd86c8832979c98bed156b502e8986c822b443bcf1fd86ea1ecfd7c022d6dca2cd34092dedb5232e04d593fa96e2db3cae87bd9cecd4125b2160f735ceaa814fe77f04c67164033f4af3ed2671325fcafb365292b800a7bb8082e34f41b2617d0d22887eb1f4c8df728e2beeb079744a61de265a543ca92f5710ccf1ecce7b4811601b81e4a8658460c9b7342e76,
    0x300c0d9ba7c8cb9aa5c4aa2a69f33ed4c51a6883940fcb3581b265802976b64fd9cba9f1403347738a264f910910822448359388adcf5ea554fe1f9fc10d89c7ad23c03953fdf55bb5f20fc097482b511b623aed36c6987204ca17b3787b081811d86709a507e3bdc2eb27e2bfafbfd1b28651ac5e7b74e45338c38967a9f44fb6becd63e735950b6c6915be53f74614e2620fc1f3c3484b9c8739f3257b3c5a0c5a272208b127c3c392b8ab6cdd8b4340d046f49e7df283d3b6b10fd3b8718daea751cfd99fe2cb591307993c2afa2f4eabaa0b2f9ec9ff813de72115754432310dbbd7a7e3195141ab289af3c81a48fa894ddc6d3b3b2282a6399ade7a5fcb5b2cdc1518e4bd63044deb5ec2fd1d302a8598a19d3b2abd015f4e532e0332a31c1a4628c08172f7ff5a90c9472c370da051cff088f5563bc608099473b92c7027beaed40f6f0aac7dc274b3add1e3e6aed590150432e9e813fb0f3f87d524a159ce4cd29732c,
    0x2ea6bd92ed5590e9ce7fbe165aed0bd4a9f55abac1930dbcd52f001bd5c59bccb123058da00b183a77ddc71f539cc42d4027ddaf9a0be36823df894f9b514e9026aa24d98ebdf25cddeac7d39af246ebcd9bf2c792e7c7ac4bbcc7671dcf7e9f2741dd88930de619bcbdbba8a29063b1073be0d54ee02e7d8c145abdfe54c34a9d1f3308e00d05686267cdd427fe6bd278dbe592ed0252d32c35f2a2ca3960287a20557655019d595d0c384c572176608e21b6323d6f5c5f87fd837fd428cf370fa7708a72d814d2a839f6494b85e063afa105570ed0f7f65ee51aaef7dd4d9490c67b7bf7da1b700021d1e8bdf8815f5c5cabf7e7389599aa71f9853a25e089ed60ed570f2b1ddf4b88d58b2eaf0c4b82d5b3a95e836d74b3e510f0ff3f1e1bcb67ea6393778a39b9cb798d845e2dd25e9b144d45a593008aeb3a644cdce74d12f180fc992179eb40b0e083021de8ea7c5fe3658e21bc590903bdd24eca74b776760284d30c3,
    0x2e07655871cdbbd787d740649d9c9959c39244e96e99a69bab111d05c1907d83f9598be6bcfeff80521ecbd5de6c44dcbac045fddd02756b881c9a941c09b54c1020ac139df7c8f2d12f570f55df4aaa8ed3c9dec1734a9025ac2c700e36299c0a07d559c3bbbf3263e0522b744cee7beb8ac353c1f24c3fc155786f544311c4cdbdebdb5ff7b6509c8f4d68001b284fd7c8930d516b1b1cf81995da981f082e03bed319e6cf7d02a8701901a9d16a09afac738b498651c1aa15a88e4938d7a4e791dc7184c831d6bb81ec182b6ee9c4d95126acd592f58fafd2b77b0b9c75eafd9cf9054a07d6ee803a584f2b804a04dea33b5f6b0c1e8ddf9b7c5ae5c9f780ee3234e3f5093a7db9d5f11c3ceaa08bdafecfb4a6ad96d1fbf3c78dcaabc7f8bb75740ab1cce2e88e529a10c72d93178c157c095f1b9ec5099189a6da0a51c1788e7f9ba68f7cd65f83506fca4716da4d8cf4ba638a1b70004270be6073cb8898e6d7041686b,
    0x2e60cf129d91745c34e692e963596984dcb1df07bd7871a2e7a97113648e9abfcd32c3871bbb11e1a6d2493953926758474888def09ba93156a98d855eaa2226ac93222cb0a4394a7c0815db3039c6b2e0c241296025b533d5dd5929db03aefdc3aeb4a870754af5c4581d7fa4492d606fe014b7f462d875f7250fc3ac06f0c1c532e199f85f0ad9dab9a1f9a4d803129f16bd99367e0fd0e02669c70610f5d3b795021124232251632dcf9f0d4c6eedd1a7dcf907e53517346a3421bd9364ae6a78281bca7e1fbb9b72237e3c8065c9c21c9848c16ade0c4169fb7c4c77a0c69fb16eba9850c7bcf12dbd222c0db930ff7033e79b3ca84c3c826f21ae5fa691ca91cb71f7261d7b0668f5ced4e4cc82bc94b6121234a4cb6b4f7f2329c1003dff7bea8bfd13f917a356d4681fb7bf5c3a675554b62d4db9141d0f691209bafb6e93159ee20c89e6b1804b03a5f233b9bcacb9c42bc72911dae43a3082cd236159c1cde6ff479,
    0x318627b381a3310eacb8a0894717881ba43caad5a127a493bbca4abb224417922301dbd2ba1a8a5e05f18f187a9df8a89b9429c0425f9abcc6ae9d5ae1dabfb3d1b09fdaf5a510624e114b89a8a74922f51cd0d2cc3c51ef9b244762ea91ebd501119e4e7d2f2380e50ee0a2c5f0e6b52622198e399315cb24a19e8390e49b673b83430050743254109ad216d6efab0dd29d3b2c67917e88b598a63d03d9998d4f79a539ec8af30f8d8ca08180e80dba5889eae287d549c63b808e6a3cb0800d7b8bfd35b86aabcc4e03e86dfbdd45d0c1154d4629d5982961c91f56bf6960c568d2c56f21dfb682bdfd2b08059b5b5435af5a4e9c0ef67d19ae90e930da5f1634d5d0ba5a722f8a9184ae65cfb4a7921333abbaaad054f83cc2e7ea9e8f4f4c25bf09c6368c6036217731b516b5fbb26c564b4de0ad07b15f2d9f12e4ef55b0bcb8645395776f1ef53db0431d5e24dcd3d88d382951dc394a2061f3fcead97899d8cd0ef85d3,
    0x32075f134039f5cce5c72e2de60f755e2cf0c0b5617bdbece9c80c40d36b2444dc7b369ff4a161988e0b75702f0b6bd35e7a4acab264b82d68b6eac006858b0e726447210401c5c3d886121dc6e928df94316fe348933bbb6f6107394fa288a261551af02a5b84ee0707fe4632e9c9fdb83e139d924f2ba136033e3998633477668ee10f60e0dd97c7609a703f7733dfbc0702b6b08b6f750d2486d7d96d0b2b3fd626d3c35d29df597388b16055dfcae08103d1adf187cba5c9435dc287fc6b2658afd3ff418eac112e71081d414b673331b6de08590a22b9d4db3b9e4966f10797da636648dd316cd9f91e52e33f0834657716080f7b6b848c218465530d8eb32cb43d6d08ddf6a401872ab5da020673edf083a4e982c9cfcf66f4bcea3151da73a20fe1b0670cb3fb577c9a63d9779f6b055c3baaabfb35d452ad4b828d846cc2d4952647260365037223402c5f4f80ffc78cb27726d0aed41ced848470181f56a7858b6e1,
    0x2e684a40d6ca5afc8882906e33f59735d8bcf3bda43e92eb9d1b0bf13f7c7b8d281b0efdb56462a57ee1b6643f95aa5113d92d58c9870df74bfc844b7543b5a8673c5bf4e12aa080f52fc08b18457ca1f67350f568a65921625d6427a0b19da90455f8d4db5dd2befdc288f6c16bed44c003f80c713d2d37622ae1d15bc27b3ee972649abef88fa0fb8c08e7f268c8c585caf7e568b3e084be9257b79f94d6214b92f338b13456617a96d68dcec85be5a5eb9a4b54869a121a69b286bc87c31245731abde66ff81e5b41ec89872c1bc8e0e7de7e0e27174c18f928a3177e407a06d944a2695ad6efad917bfed0a3681d3b6e6e8d6cc5d9550b04642c1c8859773683b185c5cfccd9783ac772455d4b8eb28abea02c0a72ea3d4f30752b1a9ca9f7f4bcf7e2f9111f51c4ccc2027b1a26cb34f80f729cb2f493ca82948a96f70bc72a65e02afe9e8c822b6e9c4407bdb75a1ce28d81a20ba51942c2aefdfb3e76c46c4b8b33f31] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok44 : tested cfg 47 offset 44 values r44 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r45 (i : ℕ) : ℕ :=
  ([0x2ff5196534108152fdc2a8ea2f00cb1054b75267df70d7870ff486bdb2274cdde552d7e3c5827aaba496b3fb3d6d2ba8f01d02a6f6af2d7db91663dd6e7e49134a0840c55cc2f3af1dd94643794519147ef37f9ccfc3d02f73a0ef296818596053930a63c8386788e37e64433873242f6be09e718a3d8e1515b9cb0b9c27003f57cb4caaf295460ede6ba9cdae679f55c095f8848e25f40bd6a34cfa0d452304e9fd70cc6bc3a6f6d432fbf750a015afba7954a70ed57f508e2f7e152a35b17695ad3fb92e76ae5db00fb59682a75ba605657d2e94a8c1b7f343e65bbbd5273769fee7af368813c7308f1654e7b9be9fa20ecfb441746107d7f57f21a03ccfd98a461cf3987d0295ffcc173787b0d280bcc8aaba38bb575de3c8eccfd85e171994997a988291611ea6674379c36d3d76b6d1a2833b075886e045fc441caf18e09a7cd93f4f945d54c0759389233274b20b8229993fb9d4ae44937f44b9a571cd9bee702a42cb0,
    0x30a2c821c2bc662dc64ec83f3ec30fd0bf12e1a1e75e68fa943f92ea73e0b70c44454885b1bbd51bbee2b37bb513b37a5925c6532b491ea7820f0b204209435cf5946e0faf3325cc1f13e1c65b612d2704b980771806377731c83ac2aa9109e1de86cd437432c71768f8a5672ad82b5b0381670372175a54748b2f896df6374edfcbb102b9756f88b517521bea64078fe0cf1562053a957c35cc64e73c920949a68ce67d99192e2f3eec10ea817242681ec8c6cdd558b4619107a12ef8bb286001babb0d368289f475c9881b976bf8adc8ba79ff4a61e1ffdbfebcbdd24a827b1f22ba54e7f2eb5a44bd909ff81efdf44d7d3d68f837cfd8db28fc3decfa01d9242f22a6280d97ac08b309f5327e902a8d0ee6066fc89096889e52df0e2079a1ce9f9b9f29df2508871061554fb2ee4fa5a0f909a7d0355add0b390b29b95aa897fa763ec2e7be1c9c962bd6f5252256ee4196a1d40c7ec0e7912065570f05870d2441abd216a,
    0x306c6608d81584db69f8e9adefae6c8b333ca888f3734697982e09ae0308e5f08328ccf566a62c03aec09eac2bfb81615456a9905d156a4ea2f3c8e9cb977fa4084d4d93ce6513c5f031e088d0508550130e9d9fc2412208d8f02d4f13b80202bc44143152faefbcb82e03dbec57d01c638b3526e5851881c5854c34c294462be994330403528feac8ac6063b89920369ed91080c17b338c48fcd242d775d75433d0f023c098eb8a72fff582b3275696ce935e6419ef18504658e07a54437596dba3b8f6e7d25876c7ade365c90fde26ca6a70e48b41656104099ab12ed17224aa277c5e6dc03eee8275f554ca315a9c4e2f8796d86ecddad88b1b4fb7597cffa2fdfe2627fc036d92383d4ebddb17f1618997b6e84b84a757b2e3aa74606b06f73fc19d2f063ff07c53dff04b1923cea8383a89c664de9da51e5fd2244a492c398737212c369018b202e90a0a3ecf683762cac79c28f1d9bfa2167929ff0de9c4a6b19ff1650,
    0x2d009f14d3536e1fc0d1ed321e43bc861e31e8c5ebbff45cd60d708793d37eecbac17e413914f95f86bf873cb37ddb49d9a42d74210a70ed0e6f267f93814b9135359084cdcb2b17bf38559137a5dcce3c88797f0d125de6ef83a4f9dcc9073d283a8af4d02b4b8fa0216436a51977bbb64b86faee33988d29896261ad616d58cde851ea576ef9fab0f0527e697b202e9477b523e8d6e5b75af6efa988adcd25b91d6d1b1bf9cbf3e12b44478128deafe3936dbd37e5417c22727d3210da0a1a58fbc85f3b125c2905c6423714545220beab2d40f6e2dc2032a009ba61cfd7021d8f379a0ebb0f38222676956dd76f99dba522724db009bea0956cfbb880414410a597cdd9aa56679cf06bf5f028841a870922fe0d97183f5b560ca50fbd10531b6a2d3c912fccdbc57d915910c5a27b694f7fee48a9f538262f405d2c82aa519259cabbc74ddb1fff59ba303bfb2169ede33c1be2722a338c967fe0b80863048c3ec1adeecd6,
    0x30f904f06ab9d49ae4b4450a1e2083b26ac6d9d46baa7d9e676c795ea1bd07c8de2e4cc9300ee240dda5d47d7adfd901c4805c3855ac6a6f77bc00ceebde7d3815386bd9d0f410f505900f28771381608b78102f8ea6be700fedf33b1e36eb598ea42b39515acf4ca65238bf5a8fa90af521fff48cb5254874a35204ae1fc2f28f6253ba3df296ff2c4e3f7b00e85244ace1031c2696e44e83231ddb9b0af26e2ffeaf5757df9a90a8def58aa474aaefd8a585cac930e47ae71f87b1f7d71e7c5d6e2cf29dfef8a294b35d6054d8b92c9f1b4e775d56455745336f2d03a24a6934e1dc7f779f89b9165e95e68e79bad54ae56fb683c90e26b157c2a01184b775921ef6acf9fc4b9c7a465265b7f5659f91b3775354a34fba7ab2cf0f962d307c7cf9b0f2e12a5d106aad33f1d384e42a4105f627f49d83b0e2666b16dd944fcfebda86b70657fd774a805376cd0a5c0b12189da93a41dbd447a3a5726e5343850ea5c7e4b24dc,
    0x304673d4896e3dde890697ba8d69192093f85a27d17a5cc62c150acc8502fd94bd32ca7346f16129c24e9399d40e0175bc2145484535b6af472113abf00623fc7774cbcb41c984087057d457b5bf68de21f6c7e551ddcc037cc6077c99782b1d7833bb92046e9eb27b60d44a2cca9447fc26c89e3dec3def52ce09a3ab9ba8c122983864dc28af7a812ac28da9b7f4f61458b0937fa9d7fd2fc0253e17e8cc18a1b60cfb39e2d5ab0e77d899da49d69e10c90cc94cd884a0de8a568fda45c040cccbe6f4dc5e27f311d7778072d9d89c392a534402c9215a2cc177ffb77d73c3db720ae562a757494c3064ebfd599ee4ecfa52f8f23253247fd67b22cdcfb80c801492d74f42cf67e78de34245f5c69db4cb109ac95f25410b05daa00a06bebaf8415f173b33dfdab37e3a1bf19d13354d355ae571527c8cc7851f39ef30eb4418fbfe7d97c73680c6b2e0b6787e6e7b0cfae8ec1c08a26611b61b1118f6810e6eac14c95b05d,
    0x3086e080e1a6e7f556bb541c57ef124cd4cad087d4db9f5c9343c5776c493ae6ed1ae727dbc2733e0e7cfbdafd41e6ae22075d78c64ff53a0129d6b6576837a20e1f4f00762d7fc0220cb3b668ad52dbeee36b72ed7512054506846f04190dddf2d39e1ded281bea58b49eba7ae847ceecd421ac39ff2cc1f8880d50ecba959a677cf08b58c24fa11b729b7df3af57ab012606afef2999ea54ed3c4ec02767c824131fbe6296c1a05159e222b34ed4e0f4e916642a36052da4e6b9339c596109ca6f99f1af8e499ba28be5c39bef953bf5b80d1bf3edbb34084004633bad397ce897a9770e7dc52c3883a5d203a464125c36a685514016b76deb7ec56f134a6b5aa3a0110da6baff36afe12fb46d0f7e5963d4fc5794b907628027a6b5b3ae4841f004f1166a04bc9c89a1db6c251df48a394b7fab0f812f19bb44fe77bcc7ed6e5b8f645e4b73de2306c1258545ae42b9319d5cac0c55796acda7bf86577b35873e7d3783208,
    0x2f03c24b93a13dde123b1e3be6375a8a253c790eac01f569cb2766732a219a098b5a945b56d4fd22759f35bcb4896e677cad47c57cae187f86ef75ff4aa570888336fcdd35cda5df20e037c6edc6f97ea823b94638123ea2cb9e14825b8d0b8e94b14c3200ada5752ea8057587b6baadcfbe564799a84d5e6f180ddf64cb55ff23ae37a84db4739d5915cfe57edee16efd32e3277b44acced0548694883186373f90d78d41bdfd3ca8d60fa0dd387569e6c3069157c4e1732d696e7eb88d446e57e6ad495528ae10df4e0d82753e95167e43096264204fd85762d5ec625f50a793f55b53abdb8d8e648f7236d5194da8a64893f0cf2253f08f2d830e4a92f80cfc580c888f30685a3a062d4217613f3e6d846212653a8332b939873b8feaf5d5914dea91b65934eadd6e80d4ee8700dd47012bc711a07b81556babe4c819a9c1cac99e47ec2823b6be5f4d2c14e5a93a7666bb19d4139a6911d37ba816ff3ade386dbda8f346d,
    0x3047d59fb6f7ada4a95e82c9bec9738692df1909bcd401a939cec21fd18f0f054b5112616cec921444bee55ee27a9d9bc3658a35e89ce0ea7f0d577ecd165734d8b8fb2252b43a4ef65334a8c0806fe09ea00377309d993776e530e4c744d1e1b42023a8c787f524d19cb4ed71a9fa9a7be671cfa0b3a6fbd176d7e3b14b788ee9c2b486f68a0cca176887c7a08d3c38192bc163edff1c7b971908edac3a50232ddf20b8b9f3a0581b7d673a9614368591862fb1a1c308771d2c95b4efdd2cf53d988841cab0ab30d883294d229ba9ba517a3212eecd38d9dfb64160d293ddb2721629d2d4801d508e98f1c3a9750a7966840b5ddcd9104f41e4e758c484874cc5e29be77c65e4158ab0f2127ded40e814ad3f4b928d244775e761e5b95a12ee4a93f124ff34b7c1dda4319df84cc6c268e7295535751b4b603bf43199af969682fa618ac8abd4a1afb7d2d2e53b5a0f63220d256246555ad34cd20989e13a6781f49b54802b5,
    0x2eeccd6c40bb260a905acf25e443d7fc34f08f5d02c05ec554ae88d1ac05926cc02f3dce71186481eca03c4d8662a4be6ed133ce9317856c866f2a45cf297cfb5ff146f4b9d1ae9290f0007be758385ee791b91269fc2dde01dcf42748ed730450584b1a4161471ff54c7f6deeccabc28e8586a890fe773d0974d74d4785cf583b76df15163302c655f69d0975794fe4e534a14d0a915102c333183bd8cd800ac35bcc7ba9694bcda8c431871f00b48c557d985a5da24d5dfeea388fc78fff23663c66a90623b7aef7a56d9b97b657addf8e3b5e08753d889cd605989150a2465b68fe6ea3a4425076d1b10ee008ae2fe7dc695fe2597248e6ebb65b5d6e97ee9b4852e3486efe0a78449ad3b7343d5a3600f36390239c85a4806f5c6228b085999a7020c04ef8474ea2b25f265ee84461c484a3fb0b73a67592cf54c8a9e7eb3d0fc3bd2beb8d57723e6183caf47723867e59694084751a386aacc6741c0f14d023e311c763e,
    0x32b489b3eb274b6cd902aea87e496d13edda413df02d6d916d3575737741eee2c0ec7feb77cbf74ea4447ffbe4b96c5459553641c5077c684a55f67e7c118a677db68d2aec795d7637e89c10248d4ef40b8979a7ab0bfecf88162205e44b0214cdd2d9561291692063cfeb1fa4f8fab4915c8e41dcca2f76502b484d74aa3b882e05274fa6e01d8505a8eba4a5f6cabd9a89ae1c3b4ccbb88f5c1a002f2586a56ffd0a647ffc57cadcd330ef52ac0362bb30236584dc9f7edf9c0375adb693e467c16e1c0cfce65bebdb32abfe327e22834e927dfd52e83f315234256c08397037ec874e7dcdc0ef6fceb53905bf5bc94285cb26f640439f2d08d4bc649484505e04380b1d4051b5f2ff05fd8bcf80ec955c658ac63c5a29286c75c7710c946441071b6d77801b23489fadea9aa328f739027ed19da1317d6776f9c854c4fd63016784422ab06fcae5399e449614571ff88ab5489bfc7848afce9c469a3ac5d24db69dfc74e85,
    0x312b97e36cf859dcc12840d541dba2e6323d3364b112ca57f344b612b409ae521bda2609dea59b1884a5d30260f2da6367a67eae6b98c355bddb49ab9c0b9798ac03cc637655fe3f702139ba3a53833c461342d7a732327dadc4c3267bcc78cf17c8e95c37ee440227f8537c7837b56b5529c521ece090d5305a2040eeffff0eebbc1b9bad7335ba367c94e88066f6ffc3ae6f83e73a5ec336bc43a16fcd73bd0041d661bdde100cbfcca8314ac88f5e8e2ee675181b6d0f3392a699aadaac6895752421e30c65513363fd592241a537f4ad4f3b4ebf8395af57009dd0573ae23a62e098822cdc935e8aa1f87f632d927b53dfca75290085cb5b1ccff472322e163dfc639f28a5fe8cdbf826fca6645dcf2525d4f08b0e877743a818c24a354353b48b643630f755a26ffcd3b0550b848aee800d003c815cd932110530d3120736644e7c6d49f1a2c4cccbee08ec70915e70f5709554dc6c0e5794a82a9638582d77ff2e6754a,
    0x2e3eb2efb08b5737c2ebbc297e2cbf86db94129b5a55c0358a45fede7b2efd60c2098c1f7242bb57cb1aed9cb82280127948dbb8d72f61038411eae28224e87782ed8814e477d8196e28a474b815cb8b1487ca403074bec2e46f27c4be26ead2553435acd550215527764e0c4255d9d037689c88f554df9d71f177eaf5fa1b6ef5fcda43eeb58799345f45fc7890d43b5ca74990cf160dc15fbd9242c8becb7e962cdf472a3452b4d006071f7a35f0a0a16e06440890b890d6c6b9e20e4a458a131838fa5fb1f436c98e190876cab25afaad4dfe7707c9d1e4f141b648e1ccb5808d603f16ddfde25b82977902e854bcd88b185246dffc761eedebf6368fa1169c617bff4418959165be88e590da088b59aea67fe7b1acde0e8d56b632ec5be9af4e417b928c16926e6547b5122f2443b78098d8827d772896ac7866228392db0f123367f1bed756777cc1b6541ad6be8cf790201e8f9a8c95599ebaaaa4ef3e294f51768a1db,
    0x2ecc47e5210f43482e5a3a10017ec2e15bd17d9f90eece7ad14ab1c72065f0e1469500f6c5243a87402b79b657de4d379f413b3b67ed68c23e3f2526d5bf2a22f7d6cea2695e773499dded3988ed3b910c871eb27c72f58967dc7f6173d752b1af91fee94d39475bd3dc5b6f9a7cf1244fc2087e81da37f928c6c919d6d57d7811ffcd1db0f5acb944b61dada2456851bcaed153fed90f4ada457c30c352260fe930d12188ed29fb7892e3996ada3366556e56f4476854e33ae9e6294190c61bd0d9f6b219086ad68d68e9171fb3f902d877602f7585ebcf094778376b003a2d83ac8a9983c03b3e7904fc917786013564640e78403d7d93e4b55156eb557714a54f774f2428b5acce7d08a6b049ce903f36f867655e9de46f3a448f0b85ff3dc02609f2cbae8996aafcefc6210c6f1ee8a071a47ed27bf029d3eebd1f1352d61c976238ca6b20fa0d7d9f231b5ccd9abf45aae559217af9da275a37fd3f2cda6c57c8df32e83,
    0x3176ea04fc6e18725fe3e4a296ddc3d5e051040537b3072d42112832e05545a3222202c64c260d83e3dd67ce67e21ef22e0540aa5e05b4fe570696b8dfef7f96eae18d9b93fffe044e3433b3249a6245c29f87bfb45eb8c1b18a995bb63bfd27f373e0208cc9db5cba20b12f7e29f2ae7ffba3894774730d072bc6733d9f5d2dc3cb0634b56f9cef7be17a425ceebc6c70ce9090002bec0d0f510f6853404182807078fd06a33760e5cc4aa413b11d31b87180809110a9cc02bd2894637a46ab0098e133af7a0d906832a3034456ba2c2b5fa00dc2da8baad7cb37ea46eed1f8cf670c0c49228c418a7201d3c792ba8e6b08195ef33fbde08fd824782436e50775b0dd93c3757716a1a74c127fc6f0684fbc5fddba9658e8aed5d9100eda9ca5ed6f22d537eb9dbf59f1c99ae365703999d4d0541640650aa146885bfde91fd7282d292369e9c372cffec6707db765321039d67db004863ba4ec087d05842152750582a70636b,
    0x32afcfd02ee106440c71399e6ca5d0e0ac8b64e020a0d07ddf8f1b3a1fab5704e907bae83bad341acf530f8057405f319a9acf4b07127ca53f442ba76acceb83a6b1fcd055ede89f2d76ccaf54808042055b3bad6b06b0823de5b307518c32d29d996d7715944f7b51435a19123632282efb2191a9187253abed6c4b8f8092798e9e6245fe0623b2fd8e18072fd5904c4de92548b2bd15e44421b56ac4f1f1a43328de49e2733367ce7e3383c0634571f7eb84317c31d5b0a4dd01a833a80da1292d8d41bcf8b03888b752993a35ea340433c285b63cb382e6a6120bd4358689e1228544061c07e200bd6902de445dedd5b7c61a898ee1c535c57b751016c4679b8116a8b63af20e74f48625f11f66b9c787f860b1ca409958456798f0583c17722c2081e43117d861c2eeb1b468076e2dd35038651be8394b3eaca017fa2c2d4371de13cfb7dab4edda84d66acba550979b087e909326dad9a20f1446d917d4ec1af6d277ba0,
    0x314262be606dfd9e2a755470fc12300901cda600ec6b56540f91f25078f98607489378c0a124f6713a2cc01d1ca4d4c09ea050fc139c32527e97cd2821eadea54915955d44ad1fb4a3c429e205c5fe4ebcfe62520ab57e96e566eac2540910bf5b05b85c5a1773be78418318f088f92288c510933412052e8c4ccc83368711d7f6ca22252379a9eb9e0395483b96e9da1956d8ac4596fb97933f34043ee3a37973c0097a4f41389117518ba3669c21a2fe3c34d8cc462b3c25bb016eb87f7f382f3e1ed2e49197ad6944510485366318ed19f2b2f2cf470d64aa3390afdf95b2eefc6c5701e2f994330a93ae3934b981ba70db5a10af911d23d8721aad2dbd64f99dd8d6967262d44fc46da9df928194665ac8d2a5e1ff8a8ee7503010fe268ddda9391a34dcb3818648c6a69de83c76ad1e6dd591de1b67b8a75a80b704054e2a1d0850bb9fa8a62a396088baee471fe01a5650cc2d99d1e44d8dfedbee55cc4e6e8ceb37c16,
    0x3068b6d3fe5209f16feadc423a7f72585bcdf2fd78fa609fa7c21cb9334f62768adb9d19e8c18522c9716a9753e99c056f3ee9b41eada177bff0641a66a84b97dba63a61d5b10672625d3376ab1f0bc870601924ec4377546756ce70cd9d0528c74b9d7be032440533b7c980680f927ce2901c14feedb11a032133ffa63f6a4b9f5aabaa69afd697bfe4cc8a56536781be1cd5b6c8d6c7ffee5f2a7ee035dea9f3a4f41f992b862ec2057fa9731fdd244053b386eed6209dab5083a8920dcdd888f3bfdb3069f4614d58720133191b372bd1dbfec04f78a1bd7f6a3a4b2e2b62bf5faead0533820ba58a8b2789d6a8c0b91915e917a2fad904a5ddfc1cd21623e1f9c5f4ee7689e8df21f3679a52f3cc711d39e83329923171361cba68cedb050a0db835c5bf70dcdc2678581fc22ca09adaa5cb1c601058711da9cf21b3164580b0752a206bb40b6af33b73d29341892a751edf5157ec9fc01366a7d6a87ba1c3bdda565a73a,
    0x343ab89bc9c4f12cbd18b7351341610bf93534f6ba11a636c68aa3cc838f548a916717348b6a8a4ebd3902a1f6922bd54a4d4b443b87f708a9ea2a166c369866cd0658e385de6cfe708fcbba8ad0e54f7653b8cbe0351759201599c6af41338774908727f0f596e3ef0ccbb2e15f7402928f614fb89abd32030c08a6ca327dfcd7300e739e0e1299defcc6486beeab68289b1fa3233730b364af88ddac5d017a68c22b5650f3b99371f21df72b00e539e40f8c15e9ca908918a8a24f1a61e60ad027053aafdf1c4f087a16c015219d04e98d2c0fb9ea3a2b3945a87387ab4e47f1d213dc7a5d53b81117dbc7325c59c00c9f783e036cb233a2a649a582bc8316f486ed9c3375a1976b5fb9d8ab6c52476535f229d1e2f85405d7255197e526f24b4e19b829a4eba0884c563a8931c7327ad2938152a3c2d691ef46b6a7edc31808d65bb2efb40ae81899d0a8445f49c283de41a696fafe456e6b7c6dc3c27876566b36ce963e2,
    0x2d39be45ae83cc751900701a56956f6f3a75d2e965001b9d164f2ae57e260b0d542fc4a8904859bbaee041a05ebf0673bb21c8cddad807ff43ee75476d1be5a7e7d2b1c21a262ec5fd273791dc85905e1cb4bdebd424285535ff28c08616c1249fdedfb5edb0dff1df3db3883b5d43f95d593640c6221e2e8df564e388403a5dda7cd4accc85e43de53422231aa1ff9765893a8096f270d557ee23e812886e04e3e40e6dd7e8bdfe2f9bab17d62252bb5b6c3fe4ca781d4090770361c41ec912cd9335c8bad2a138923b23bc1254cd70f76217e9a454de0e85abd767d2e908fe2bb3dec2c410c19f454b645c6fc121efee39530ea75fe52b67faa2c049eea4683a5d4ce3dbc6ddaf5b2a59e4041bd63ad9b102d5b03e9fa9432c07f07afc55276dea0b592030e2e73598bf5c7210ab3b12bcd5d54152bc508bc87e7600de258b0637bfb4f8625ebaaf855cdd6b7851545ff1ee7cae4a7c7ffd27aacedd656525cfd00c08783e8,
    0x30af210bfbfa2b5459cfba3fd7145436450c605453109fa983a55f28604ad696a6f8ee898fc212876a0b5466f0478fcc22708193b8826f2f1ed43db7619003bd3753539d2af3fb6e9149e6173c4dd8fb284565821174e5ba0611e65faf6af42217ad221cd8cc29c4eaac98182f00fdee1b7190a1fd08823355f261a48a5a246701fc34715f25e2cfcafbf509eae4b63f19ebcef0bd621f5f6a1f6ebdae663d7368666945398048052010ac55b1395b4b57c56946fe7a9e60dd97ae9ca67b9437486d461089416eaf4704c9314417c1768ec6a479ec6ec9311db9bdca73293d687d4067c366d25304fe29637d7b7d2bb422c2f1a749646d293772aec2d9a76293b515d5ce9210761512bc514956b5c741c3f8b626d48b7cbba8933550bf9ffb9163f71e6b4466e3130306056576844ae52fbf92a11522ca059a15afceb6d9bfd371f1cdade16bb384902bc87564d5ff9e8f2ca69cc534fb66e1f6965331ef2610bd258d8cb2ce4,
    0x30e29bad8f934bbe1b49c093ffc9ccc8a54015b13804d7904948db4055131f65b6cee8e71357ad285dd25bca1c185e653b06ec6adc30b8a81a1f95ebf4f8dd621b42b7c5b159f9fc963c401e6575043ab258509a9daf3ca97a4be719ee6055de4f2316132e2ff5cb32af78f809a5d8d49a679e9cdefd8af3b6fda2e19a1fee60fd9fcf6ea18845727cc28d5a482e28e43553adf0fbe4b8e27b1bd11d75b9801117972bc4b00995242912a1f2ef852c4c85805e6752746ca2749d51ef30124dae5975055f34cd5df102af93e68876ac4fc170760649f2ea7a437ff8e02e2c450dd2ef700a3b4cc4e2565eb9451e22121d72c22d07c47c568a06c18d564351dcc2cf09ffe78f6526a9e2633609f69d116b265eea35c3528256338954d7822de62d76d86786ccdb9cbedd0e58e178cc2874c55948ac69c54010e72c0ae0d2c645e0f7bd89617a55eeab9f7fa3d982ec7de1f3812657dcf088e909e23042c2d9e5bdd64fb6a02b0a8,
    0x30e7840a12d5f889268a511edc44ce9a50d95adbfc936494d62bbed6f14722cf058d480b04a8a3b5fb8c3a9f97056c179e8c4a6e5038d4a1ab566445b2789a8d705923ac08dfe61d46c6ee8a57d8599e07840383ad4bb93a440aec1dd9c469ae2d29026b71a83e0fba8216f87e37f005c4cf66d4483444288e66b8804d167d78e67eb7e984b88ee874dceac5297aba2708269c90db5ac64cd13fc3be7c7cbbe15abc2de14bfc39a76ba21c4763dbbe4acf0a7860623194610dcd8a060bab9c7a373fe8d143dd44e741bcbb48a89b61c3dcb0710773574af50fc798c0cf372982a540ae2a1ecdd731bc32420aa52b36b444ce655de59b86027de90c6cd6b3efd4ec6804fa41f98bca62454a912b98e1d96e393d67b0eb0317eed98b58e6db93f696daed0ee367fcaee657f10cd306905cf4d73552a4e2d98986600a7cc5422e4f2a03c45e18c2721556ce79a2cf6e6ee84e949963f8eeb4c92f1a899a78178253dc707ff92cb23,
    0x309e2ca461f272d4b467e12a4133a6721193959abaf67005338d9fb559ac91195a352955a1525b020598a50f3e9c8dff1e98ca2ab4b03eef7a2a70298bace97ef4ee1fb966f9a0a67f32963fae9131a36c6278c98fc88f6e1740f4536a416627e06a375593d6b1c28b588f37c84188c2fade920693663ba262919b2817174baa759be349d026d3f23ec73de5302385c40d3de62c8fbb741186fa225649541f80b0241dc7a865e845604df4db456ec61087a3481f7d66cf9429bca2e032acaec5698434400751f8534ffc174022b9d6f2fc9d1812119b5d861829de058da7bf03f0896d33bbe105064c9d09a3945998f654ef2edeee77352be7a76eba850960b541bd5df70ff36f264fb4c32a6992bde466369c2a97b2077d97df3fa4a085b4c966c7b4318326d05a8e807c332f835cd58f60d114a72ea562fbec113a60358a3ef199e103d8b3b64f5802260d023583fd8250f4ad6fad347856c649c08217022fa94d82468d95b,
    0x2edc3780d7314e1548a5f4b4ff434c56cf45850f7874863fe4577b9891f6ea59bc4db869bdc047bb7ee4ad9be9d9db3de99f11c3492908fb8f92ce1141a25e69d753ce382a8104a716c0efaa7732b9584f3bb3c6c9403442a72f03f2736d267fc1b36340d09136c742c0be16e511b652ea2fa3c7f7df1dff6ff68881281e1b3c0aec7cfa0b7106495579b6b2362c103ac75f1f710f63991af8f175a22979e4f945d3164de5086e0e749f8a3e65a7634cae2e27b6e65b170f4aaf5f9cea092db38f43f8705c2fb5a1230ab1c945fc6632a3afcbd6dbfc48a7c6ba49cd9d18a8307d81feab0ed53a663f8f47a7011652f53ecaa1c9b0d3fc1cb53513dab6f08b0e86b82bcf5c99661d3c56462db8dea2479747d6687d5f444caed6c1ec5b866b40ed428c79b3f1613f185918d4d6d1a90101f25c8da0412ee643ccba941fcacb9bd7afb877ab76b0b62f9c6e6e0b42228f40620d446238a8404dbf674bc58b8fd7fd63065952d25,
    0x31cd9bea6e253d234822d4b011d4c64125a81d6bbf07e8da2854d19250c57c2eb023ad4e6a4b7c55ed5526ec301a1e7b40ce581c07be2e45bd9f26fa7cd974e85eba0220ef4202a2f8e4f3a7b76faee86ea6c4e2fe4d587e260bba186c3238c30d6314dcc7963f21ac2651c7190003bb75cc01c7b3ade16becd169e5b7eb5d656cb40132a7fb1407fa80e0d73aaa15fdb84ffeeab2a744749a98b2972a1c4e276714b00af72f559d2451a6b2ea19956219e0f561ab2c654a131e5c862639c667c8ee1718ef6a8b6fdc1be136556fc66fd0b81c09877176be1e99eb568c88c34facae66928333de71181f6f673ca77303ebb96f9739edcf57b83c2c1edc4be242bc9b71710b560a44c07e62116147db3e4903a9350ec006bcc2755bc2c8f432a9bef316d4655523cc76627d1a0f8905bf26fe06466d8f5ce00a6281c4fe68baa55bfb5245aefe1f1d166d93e990dbe18c9f684e5e9840520646b8d02c08b40f486f5383a33fa14,
    0x2c92d2f8f19e21eb456ddf1c47acc453ad7254f85b77abb3eb74e30f3a29f94cc4ab8114e0835f4e91856b76a8bd982efc03eec0c44958f328fbe3a8942388e7267cbd25ed0661e1845d679a5ff44542b8e3b92f3b3f4f963e443e738a008c0feef1dae5e8130dc7732b433e987a55eaae1753ba300b14da09bfaa884293f14ae7ba85cc62f5e7e0bf1e58e41b9e4d7317d9b123591a539e4f7651f76fbd7bc11c7ee957dbb159f0ddb159e928cf747e71cb15bbd76f1602b8b647032babdf0fbf49a5e363a615ccfe8cfcc9962d509109f2c9a6331c222fd133460e6ef792e2260640d792395b399ab38ef66b1b8a285292f11b329f1aa57eba03b17f2fa7958792cffb062ecfa8a44fb1cb4cc34ef67f6db57e5787266e53b2aa2a4672805dd49a3812437d122a94cf67810adfad4ef126b5a99c41302c54fdeb592b2a3a69610f92a89a80f144bef82a5f2da1db38d795dd6904fbbb048db4277050657a68a89fb497cb667,
    0x30e30d1732d59e7c00b31c18e10e1298b203e18622b579a1cb552c2cf5fed793ae691fd3673cf86e1ccbf061596d260ae0fdaadb7a48c05fa80ef6e3ad0cc8ab54e334cc12e5f9cce9e0833cccd9f107f5634dad2e6acefcc1bd0aba3eec7e3f90e909bf31cee5c8a43a75b48543dfb7bc7f217075e796751e7ab8f873314a4ffa4ce836271d42dde02ea4ac216fb44f6ff4315586719d69b30d99e2cd02b9174fcda48b8aa7a36b3148f7f5728c35d9296ba4a86ba48c9a71d4f0c5c44761051a7d0c13edd0c0131f48bb5c07ce49ebbbd1a0069c674235c6db71b3ee4e97812913112c8e11f35da660392e1adae14f5c6f072a176fb24eefccd54b73d942688e537d4a655c4c6ee9261bdacebcc54355f8b77d717da3a96584efd0e970792e059835cf063737c27b8abf84bbf3e5abe16c9e078efef04e6cfd24928ea8d01444497a4be7ac64e3404ff0ce36f51017bf9b6dcd68e52c496d5d63101520a29b55cbfc30f3466,
    0x33511c8b256e2a69802d221524f65e2dfd6834cd24223f235a7d900e78bfc3f726da68b77a6be480d9316c3c1c812666fc17818aa95c9ad9ddd7d961aca4e2f46ae6573bfa4c2fa2bd379ee2244511f71db67c0221a40d066588c74eda167dd640ab4976ce63cded4df89c51ca81a8c36763f28c5dc89f2c09c229dfdd11d141247937a0d276050ad0fcb3b0838699394ffbcf6dc1e8d70032cba99e19bbd6d6ebf05fd45af2fb2e4a6e8d15eff69e7d917e5a3078b92b98aab06fdb6f8e11506effab7312cfa77efacff3fb7f830a868d77d68f5002442d4e9086059a5f71ba862b6febe830487c0ab1bbcaa63f334a47442eb63bae957d1689a33d44d3cfce572a7b34f71d55c2be62ccadf969bd783e21f449a22f151adfedfa6c4e6348cb741b3772e752218f0ebf2616059ebc488693ad2cdc3403a08ec228201f457cb6c793a7906f49aa6c6189c158eb6649290ca0286a05df38e3e309365e05b9db476c632bad032a6,
    0x2f9eae0338fe7f1a5976111987e7dc31c0970be4db3505dc490ab653ecf7c252202b828f738972d3fe45575c46d9f9ca271305cc3eb2c148fd9e54bc4006274155b0cc9812e53b0825bbaf286f331274f1542c525c05a5c1fc1b94a4dd8b841197e2aa1bc2722b5cd440119f0d5909e0457c05d082b1dda9edb8e9a8b8e81222f22437d3a812768c16ddc37ff8eeef6fa466efb4cc625bed88e86058e93fad40edc9515c178c71cff56ea7c2e449c187a72c53dddc2adb6a06599056d8043c1d42b23b2c14d019ff29621577e508ba97c9909bba05e2f49b479d66a94187d06f01ba65410732b6dc3b9c7197c1a32b40e59d083ae95730a648dda20bffc084dacffc81c4e137eb140fd30ab0eec0d7951cd6dcc9e4c4b26c48b40367c624b6af32f4ebaf4f45be3e50cafe1cbde22b6042624005bbff0bddfac9a73c6934b2c424de83e668bde4043304617cf035fc88e124902cb52c7609a804ad4f478165f892eaa9824fe2d,
    0x2dd05bca5715f6e350eba488cfe672cd1c126e26eb5dddd4330c987dffeb58c560b6e894a1c89f90072583836a6bbcabc19ff79b6d363496cb5b9cd1bcd3c8c95396320b052154e83515c001d620b0f7008df51e4056874703a7fc3627f278081efc46b2f0ecb932b68a320b704d8fbdf203dbcea50c07fa848de4e74a3a77b06ef4f1e8b50af3329a4b9048d2fab3b64b16301016ac7a0f69f9f9fd38c8be404a0d379ad24e297c5c05638e993d08dcd97ae484f4c83f9dab91f701b9f48bacf772cb21ebe1508f817a61d3c1f4e8c819eb831749190fbe4f1ecef6c002d87c0808e50f950b2aac7ac7988288df444b2e3b8494d9494fd2d2fc3ebade7832e00198e90127220e21e528773c3255c175330fed4b69529fc83f335d84825649e67fa83e50b73202991cc3622d89a05e88b8fe9479bd75d4040b3c8d53a04e363dda4aa2aa9a7a65f0397ffe74f0b62bf16560401202e5a3f2332fed7ef3d50da24693f06e05d46,
    0x319846208e186799f0bc0db5e6d6db3db1aec3c5888c20217d6bc54fd83019560a4b9ee68e3f72f42d2ced9da4ee2a2713e3e11b9b98083bfe89f6bfaa7552af34d588967bdd9b1e540869f2ff64843618390d0ee7fff4cc91bdf9a389c6227477044317583a047b6fec71eaa63b8d31a94fd03063a28f89d3c27055e840f29c3c73efdbe2f16e6b3b0e2b0cae9b73f0aa86de58a06962b7dcd980937b02f294890cab5d450ccc3a6efa1af4d4591a80436fea6db088d1a0eeb72ec2728a97cec5d27b7e2f829c918b0791bd54547c78a99e05b18c2871dbb6ecd7e912a341d3c4910f7a94c7e91696352b2ff8d587fb8988e15a8af56ed29ca5232dd16d5d5ce0a8da5c0607990fb48e88ab336a8d62a8cee82abfdf3d19c3fd61e2c272cc94c38921e52569fbe47d88ab4a9f3b705f9cbad8b6725476b47055d4783c4a1c0b8902d0a4c4526e14419b4a47876cb58d5af183b83748340b0644ca12dc721b876045ae6f34a3f,
    0x2cad627f500f03187f6e111eb62b39afb21171a1fa2ff13cb980219abf947a6f67e701250a5c0123b9c8402337c15cfa78366856852914b0cd5b610399b9a81db12d892c3b0c625f231797442cc3cce698d1aeb883db4e4d09108dcc2eddb8f1c596fb3de2118d59fe53b7d5004b24b41cb16884d9054ec56011c46ab14b3c2d436944afb09b20a9df992f801f6b0c34824851da925b010d7b84964626d389325a93f42d5ff8ad93123f1f49abd279858d8facfb94a446b0a3d2025b35078add85008ef04dce730bf25502cacdae41f8bfbe78d8ed026395f5c89059c57e11c731afc54a389a50c511fef354e09e1506491ad511d72b34ae324376483894fbd3352632efda3fdecd155516bf365c68d57d311ee46c6f41bb71c3e306b2fb97760bce4a4916f622ff187c41d28afd333a440b4400f6ad87933e5e8863f8935e8d876a34c837296aee6d996c1556c243a7c7355596c38db1b46791a47dec30c66fde9b8f8d050ac,
    0x313881828d0b1cc75570bec9f5c8838352babd4b405f2b743526b66927323914819581a2a0ccdb185d82f9eacf0152bfe2fc9cea808e96b8ba10657330d6502953d563e6dbf5709b7935bef71ec658a890c3b52fb1a2e901d1ed2207938de0bda2b7662a7247ed6812bc52b73f7b161ccd9e68626bbf3cc741aa7010e33549199640d5a531a3065fc0b8c04b8b06fc9e5fd1b134e2723ef45315c839729ea8805d8f7d29db6e8b55f43cb63475b5f9142d6bc963ec3586d95401486013525bee1a9fab7b1f2177734e1e9107723b93096fc10bfc19394bc0d4c871fe205ab1451015509030d6b84363c99f785d991cb3b64c520eb719ae9ee9289657e5dc54c8c6c3c1d92bffde370c55b60890e967fa570d7f40ad5c81a95e77acf9778c28fb1c71beb2066241faf97164838d5467d99edfd3174c5c219718f9db6c38ff974707d069c6ffc3afc7c5ae3e14f253453977dec1a61dfd2df8707c214d52c5e18387aa7d8f6c21a,
    0x2eb16f786f9f6de4b5be586a86f4b146aa5d5b524abd9ef972519bc7281d5e9247e8b69b0e111d643272708c15c760ae4a0622d895eac6d891f4f72ab44eff181af585de5578cd7f4c5f07a14bc81a61665ceb751d0777f37010137df5e3740fd295f21f819d492379695481fea2fade0080c2d003b58e22c8420d7236ae3d8c1bc6d7945553d27edab5db8bf2199efa61ba7582ea4443c57a487763403c3e7b31310424c9c5cbf6a897cb36f03c726ae0fcfa5c4f5349d384940813a7755cc00e3acfbe08a64efe436409da3fb31e7054a59eadf39b7c18283c2d77d41c1b9c90e199d0d5f439da5cbca26eb7cde968b321f31636e14849e649e1e70f2c19a05c73eb2fed311b1c3ffd27b5f32d47836ce2e2d0a9d7eefe8b636a7116bfd24d5a54ddc7f46e6754f5d152154e861266d45dd1b887a93601ad04954677c8257e1fe3695e6aec3f01e649b348f523547c1b2fee10ed556075a4659d90af4be1708d1ad6247647e,
    0x302a1321c0530368b7894366b44d7f88af31cf6f994475b132b468e998c94718205c4eaec2d0c8b030f0f0d939b8e936b48d1d998fa5523767f8b12b8c920c271921eb10e265c7d215f5ed0d0d693697390893150fd796a22e072fa9952c1fc27deb60a6847b1592c5bd4b95e67372c1b033d6e91d00385828adb967808095deb1401666348d25cdf47e9ed257a250ac9871afe0a9dfebb4f1626b62bee482bbffa14b47f1bf9c982f1ee6a8ee1fce1a2c1c46a4df15d2e3a43014e93b692b2cdb6f441b83810f7389fb176b8df15efad1be36b4769702c0eb414e7f6fbcad685da5a961df9fb52339e0cef7ae1809c643d2855152787d8ce1fabec79808ce0f97d89dd4b1f43ff176efc7ed1729f6afe4d32f7fbbbf93263752891bafe70753b4dc32fd08d9f0c5fed2e154565e58c452ce4a49027c81e263d93baa3cad9dd174d8ae3c11537cc837e3bfffa5287f44b50734c20c71f723e5c71427e70feefb873ce52b3eaf6,
    0x2f022187cb119cca32b6fed98b652a83335e178750c9a71464b60d77d516b4941a81560bbae357abc58429792cffd651239cecb633ef87b30e58e53b3784c41875624fa64deb68b19d3a1c2de26fbb66b0bb028d36e1da604ff58d1ff7ada7ad9a2a9a2cf47d17999f66c26e0027c118478260f647800c19449b42ed2b420b714321d9ad23cc8933c519d6e53bf66a412dc2e36f02e95458f043044f9b0c1496b042d31f9d1a1c14e69a09e873a333a294229d7830c813d2ad1f80a2d1d7950001ee8517f8a818b920c6a9b5e5cb19625fd812449bfba54c9907edbcbd6c4bcf11c2d7f7c2acede6044df190b70b2eb6879965c144007a5e7133c563f4bebef60a749ce30870d59db3d8b107316af2e8b622ee2cefcbafb608f284fae3f4645f397b32522220f6d5578230657169c4d8a08f2946eb71510044048d94c9ee21968854c995afb595343c43af2c91674ad0043f6c135c345163d2a3aa537d04a8519a03b1f22a426,
    0x2fc1a2aa4dfd8be923d6a09119e2cdf7069fa9b1ee0738c144245e5016ec84166e423fec00b5481822ad84e083eb04bc0e9e24c44e5236282dcbc26e0ce19b9211009d2a5eacf869f9a7fbd0f2d7162a7280b8e66c5c1544b37d40a65cd2e0b2ac4b6ddbc146bcf2c1d5e36504153519f5a46453e26024d488408862db72645c809bca460f1979a3e21bffc0ff5ca777fac686065b2e88a7a10b52147ca01f95d5b28075695345679ab34ca6221e06434eb5673399bec1d427bd36f378fdc964d4eabd1d9f0768f34e02978f575352dbc3ae590e0af1cae4739918ae56e720fd0be500570dd6e1426cf00d50c888866b0a26ea3973b44fd85f27417a3164c27a4eb95e23b3820184a7d003986439c177e5ffb46e6e07602851ed78f7392cbe3992f7e35cb21ee9609a67c7a0cb75b2e3c190d76b4dfafa134ff451e0883a887ab20910d44f2506b69c333bfc0400f986a62fb31360da8e65ba47cbdba15ebd83a0d356d2b7c8f,
    0x2eba35edab5a93f8170bd69cc47824075c8b9f128114426a3a01c08fae73e41749e3784fa7b73bb752404c64029eb518c797a33658a8256fd8b11df4aa86ffee1ebc66ac84b7968f7dafb1511bfcede5d2843b73e34cf55833cfa7a302c4194c2f7f198e698e7502f35153afd23e24cfce2ac1fbc40fb016c66295230bda062e57f46d4e305f76a301bf13d4bb060b283f795a5709f0e16cb0ab7fdfdd1077e5768bec6d9a6a4fb405d1e2aee812e9e79fe6e7b75cce71533b85c5d98f849beefcb7c19c96e372d208c36494f807505f857554b9f996e5e22deea082fbe186e72d7d4298b4cf9fc66b4bc7a0217bd7c1293222cf67905042018176a17c0607838dc11285389e2d4339b26f421811f8c6e57e8c33ef02ea4aa69eae531b1390eb9c54910ec295eb335f24cf9572816d0ac20253fc4984f70cc5bfca3e816a911fff87b309b72dc6729a7dff1c192215f0410c457d51eaf619480872a0929da59877740eaf24fc2,
    0x31db788490e5eb8924eb6a94f3f213291069f3596e1871bfce1a657ce596a73d902344e807287298534fd1929db55cf39af55d32d93661dcc87a1c570509d7bad14772af57f3b323d77550c380552579efa1e176176d38e7019c1f4fd5f555ff1602a883a25ad030f49dac352431d28c109ba7944decb3ebc31b14cbd508f2f9cd84bbf29d411d73a98b234c991bd02897e078ef75c0428e565794aba50161c96d605b31e2c3281d5c1399869467b0213941108efbe80e7ca563111bca8db7d997ead9f98e441130400c2934ac7de9c8a44eab4f1ce226a437aa335064b792e6c60049ce6904b15e3c9e81994af0c4867cc254d54a1354d9f4b2d59566a9d24074d01c9e0ca5ed96ad215b0ea876131fb4f639197090ef37b326744dd73b67678d484197cb920d7f5defe8e7754e602c2696372daf1c27f88eb3813fe0c6d7fd86b099ddb914be9a5c53c61d43461627ff72585b28e3b86be433691df950cbda0ceb3f1abb832,
    0x2fc0a0d469ffe663b734ca19f1bdffa1d8bc14a2de59b9a4905cfa91baf26d22cf01e78cff55f70280540580419b39fbfac0f02f5c0a03a1ffd9a04e0df8db4f0d8b83a2e359e9a6c70d74d327993110f977a52c90225a208930f8d620315438b6003c1a7920e8de5e2999514d5e0e0eafaef8edce8f71badcf65365ea20d47d17ffab061931eb92c9a9db455a2b66673dbf1a8089c5afc7957475cd50757cfa2f5875d3b2990cc2edee7e896c68fa45da743527366f26060bf568fd66d259a71adc9a576d7a1c801e1fcc30bec93f4b35255f33be0a671186d5ad4d593d626cddf96909a5f63457b6a01e3b17e29e839e33949aa8ecbaf80e415b227502941a7aafd46d384df85f86761b8a5f291689cd94e296b9ca9a132366083560cd266fcc2e23923c88f671ff087a3c33a75b4b001fb2721cccbb2ed8df325f7f6fe3f3c86bbfdf48afc89d719ea12fdd829810616a50d19ee53172ef1440f98dfb09b9d49f54582c154,
    0x3060130d94322bd0766686638f53217af88823c90e7d24531ddbce67fa794fc4af235b6d8a1f3899968bead056f3f849410ed2f6a126fbf3c3e12dbda3fb055ff3ad161fe4487f937676c26ff04238b478043ed2cce76e7e063f6f912f5baf416cd9f525a1619c39d295873322445cd9ccfe6549445abd0796b94f25aa3c04456a99b4467cf7d495dba6fcc87fc86d81d04e3a359fc7c71c6ef0d169e4ab6db9011712294ddc98e414bc78c3b09815e5aa4e9fe9f858251f6736ecf13f44f4f2318bce4436b9fe0bcbd7b26777fe950ee0277c7671a7ce31706404f6ec6a712593be5e80a95d18642b8620e75ed15e65451355103353d1057f3a5f4f719b3f4228cc34291f5222142faee9fd2eeeb948ac35d2988292ae1c82ad17aaa04d5295432abf5f16dfa233f8182368498c1fa62aa50d2c19eb2ed02d776b73157ebc0ad39ab01f7eb2745cbc17967ba073f852642d33b6c7b53f936e320c35a16986f6f3ba54c84f2f7,
    0x3364eb2fccfabc0a7a3480802d8d42c759140a33910f7b1ba88b20653aa225684b8aa343575f0cd428446ddf965bd751bd2fd2d6f84bd8746376fcdb8a52b97fdb66b92654d42f0436117640e8e4443f257bd69d4c258e9532789487416a6506d8960d83488eea9baa0f701693633bf761c6f9d3a6bf6fb046c6c039c7b4a08bb6af58faf477d2449596a896bddb79292be17447df03ac0727c681fba3c906c77354e93cf077881668604344ef804f7937b556acf5a498f329307438486112638a9780cf9e0dbef318ed86d81d708e69792eb8b5e1983fd51dbd71b5600b684767f06965d565a5187e7e3a2cf453b34859f4d15c226b8d9fd9b3445cce02bb256c636626e627696f41954532ec78f6d9ef991b63aedd1814dfc08c91159ba6612440e8c896ab4f26ea2443634517145ead436b794f88069a67ae50a48639d33fcb03123f77e273e6ae653f994bde84dbad19cd49b9bb384ace8ea98e5ddf1b73d06aedfd03a88,
    0x3008189d35e0cceec5fdc176b68acfa54ef15cda979895e0f40412a8ad050847e931d9603cfabcd279bc751e46a2f4134edf01b3410e058f4136a2d19295bca83c1a669341017fa6d6c2a8a3b7e8fd03b8ed92f0f2ec9b19127237f93104cf11b12c6560f643cc47a99c5a1154e7950b5cc762e59d076b6e9b7b8c476cd355e4f9941f19193fabbf31177100f3e9bae35be663510e8b15fa847d3e8e8730ef55750cd8b04aa990fc8e05341ed38c08fcfb756f66c87d4efdd02d85df65c02ea6a071d7bd9bcab8ba25444f283d698cc1f578f864680db82c3c80c46e72080cf798427edd271af7b8290672e731da87b90eb7b34f94099aa183a12515b48cf74a6fbaebd0b17ec1680689c9bdd003337e54b147c8caf8e08995104c34a7401bbe3459dc21f7c69d214d6d13b2797f71f94bf0e82a58667bb2eaeea8e868e42d59c00c418ecfa781962ea5b5262346feb3e8ab669d6d194f3ff075516067f1afbcaa772aa3f6d3a,
    0x2fe48ed7874fff862d1243425e159d8856cc33d2c826fe7fe06232fe5a75d57ea56360b09e56507e8167e5a1a3491e5edd393d7f560bd2046de687d89b6d22cc827a055ca88346f060175a70602e7871b532fd264a6c42bbfe08f81171592f4234046edb895f9c014e67b24808511dc58cf49e73e745a6b0f995cdf5cc61915ed2e2a6d2c9da39c557210967876ed681cdbc1b92dae57aa30a67d949c507ceb86d79b11e3ea772285a5efca2f017d1e8409fed729aded90b398eb55185a43d3929280c1c5ee6586a4bdf5456084a6c0ac2fe844e980ce1120254979091f46846870e04645855c1f14bed2564c352bb12cd08afac03f6b94f8c9e76f7a0f302291fc3abc357e849a9f63a8bcf70b59ede62c8f588e93036adca71043a2d248e5a9c0cf5ca31547a6fba0afe3c205b7e26c9dc7c47ab51ea3ead8ea06786ebdbe6435eddb5050d17f41c983de4a77e610271c10d06e31ab6e8faaea06d5f87b524b5d924c670103,
    0x326416ccb680cddb004e45954ad7157969c66758f5f391804e38215ca4b7abff0859b128277a11d8365363b976302e8a8741f488e5e7166c63bf80d5a58fbc6784a452ec1f85911ac5397f517a89b94b1c4e51c3e7f0835ea5704b6960d744ea4eb70b5549bb82e286a8d6771aea9702cf02c168d05824e71efc3c032194a89134aedc370b5b7e8f02db4e8686653486c499561da75b833c6d3df9e7acd8abc3ca31abb95042094b4bc5fb32865e68ef35b822f139ba96bcb24f943bdd7832a988e04bb42c5516d76db4210cb7af459d5941b7b6e59e5d1a8e6cec8ac06703832fb73e9c5398427a7e8a3f6d3de355fc28653bcea5b8fb066e65872c53aa71d5ea0c013c3e871e4d18834c475e69c02cdb3720cc887e30263cac4472730917a37b5cf13e0024fa6d43bc5537da07121ceb9a225e2d30d00160d9715bd4dfff77e80c22e57b7749f12432e25ca6d5e76f82ce0a52e281b8317d3830a8461b6884cae7f197abe54,
    0x2ebd9b1fbe2618d5fa4b201c6881ed6ea7b606840581749056c60105945bf09d12a3b1dcf490ea93e616285e5a903acad47d7900263a8c418a87742ac507a948f171598bf17d3033af5240f64377d2d5e08963624be2695e1d66892e1a17b712162d9fb44e42e6eadb65c8f59733464aa6fd56647df79567f8d5eafb9575106a57adc66ced81ef2e8341f8e519d53419fc83109b9f199d6e06dd7279b6b7e35a3d76093218089691c6662048991fba62a2bd7a1660a27ddaa31401661c12bf9da309e2892c0d38db072562832cfbdb5fd8f6be38aa9a55e03406c3489de211d9d6aa5414b93df4ecb5ef5fb770275f8318c8762d2a96be0c3c12b90dfc73067f08058c6093f20f33b4de20a8c11d7002c96497ae1516133e5cc35549788d7763b654c7deef22c083b403a0502b6306ce498e8f4cafb892debf2f5f4e3fbfd7faeb10d5b538f8952f3f4d67a3271c06adcc68bbc1d8d8564f9cf26c154473c11ea241b1353d24c] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok45 : tested cfg 47 offset 45 values r45 := by
  unfold tested
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
def r46 (i : ℕ) : ℕ :=
  ([0x3111a044659b22cf217ba53438f93c97dd516fc4ea887f21993f03bf489a473bb185aacc2077877521c5e538a05cbbafce1937e507fb2c1a30f1cb52b2d2d33e93b2c8fd700466ddf8d34fcb904eb1c9e927eb2ceddf1bbfb227302fc28260992bfa8e28a58fdb64769e4619ab503ef688a591c126598a3bd74af0bee733b38645cd543b869245c9515128f446d3e705cb386fe4e271998d228e3349646888792a777b5c828577f512b514f3669a4cdf84cd71ffaddb060dce520db34cfd298eee21b398958d1cd335b9bef14b614a47b34135b7f216a141a78f2fd22539948fcd9209bdf12cd28addaebc62c141c0583152fff8b38150ea6b24b9c4c3ef31c6722eef0d924dad09b13203b155d6278c28615b4c381885ba235fce2e3cc19fc6fc3d94fc42f5590c12e3b195f67d48c2e93eaaa68090bf7a9223996604baf6e4e9891688b6be822c9e106067e740752913855eb9a864a863c2c5f9ff5581ed1e429e322ee8767,
    0x321afe9d5cb1542502948f867ee8e4c2a0e934f144d5001d23bbb2835b0a03f7522571b6f831827806f571d62dd78b9601cd8e01f911a298666f7d6480a9bf989e9c42868ff5cba405247d4d8f9488ae399c4ea5e45fa307758735f560702c9799e288673e71c7a06d26c8a9c405cf5337ee7b744de50ec4820ec4fe24ee1aca04ba48d84e306d0f48e83a4ecad49c5f235979ca9dd174e7d3cda08b246fb0f18b529da9d3a87a8c003961f298a43f186a63657c2af303f268a15a89fec0c650f09636666b20b5226ce02eecf1be0e9291ac0555a033b979d96070471224157dfbbfd1ea3bcb602da84a7636efad9bd46f899067522b978a7e4778904af269974df929c485e155e0f9162aad1a6c8ef1bcfee651e365c5b4c7a1d3638f38c2574e207ffa326210b7b3f667161b86e50d8248e3c73ce65cbd44223f75e2dadc6b43b772f3299537a61d1c6ec10cede0d8d58e42672f05c557b45a26c5a79335f14ecff155fe74a,
    0x2b6d3d41ad7426737552ac3efd1da7a87f24a7a6a538f921de173526f6d92625688adfe8f9efeb03a50afcaee6b3fb437186937b0c729374b2dd906a6998884c042ae24e0a3b99d65a2681778eb657b08fdf75ca404403673810391e2ecb2c415d8e5566e0b8b4b7aa524245a31ae4d13fd35659324e9420c3c5c85b10e960e162402a592b6cad656203cee0c3dcc83998cc9ca925347926bd4c13e8d7712553513e56a3e6510b141b0eeac9adf890145cf989a36aa5bdddd43ea5c656ee088c8788602b13fa52dd504f6546f8772e255791c94f9e6cca878c4e9cb1c283bd4288f1a8ca1c69805accec5d0aa7523a246bea974c8355a9633cf72ba811d6b6bae93e8fbcb652147186e406c6338c6a2540dcdf4f94ba0f933e9291a96efe4944f9afb225ff82413005cbeac63aa3aea3e2da7c143a1deef80114d4ddc06765351f5342c799a80ae0adeb275345b965400cfdc59e111c22901193f09d469cc4dffef92d00d891a,
    0x2ff1c1400e08c57dca1d8fff510d74995c7c67313a25418eab9436dca9214feb43f64eed4273e6b4318e64c4cf429034c6bd2925964f3c542ed087564d79669b2b87327a0bfc9867da6f12c366f9355054026973054b2a8f4341b6301d4bc15e2cc9297b3c327beb6c7d1ead47dccfb7fa76d12bf790563eff90d88beb1e213e8d337ea7602ef9a52030170d533590914df2f5a92ed44aef1dda591a66d7cfbf52be1ae335a131ab1d9a302518bd2ee2baa340c9334f604c03f13dc390f0a29d96026d4446be88feb679fc6cb1601a392b9300c3102959773b3d0b8d43e894fb051fcf2885613109a4abcd4990ab42440d23944fc794c75504e3d6f5941382d0707336ce46a3c957f7711a611a2a375f94dc1ef6f97ebc9ca72389c74c4eb52b86bc66b3d27e0a533b166c4ae4c933a894e091360a5cb4ced648c0bd8d0ed9b73324b451d3b97c7e5b342da84fe3861cb6a9d24391033d1654d2f09eb670c7590b342fc2274f3,
    0x2f63e2bf5b5f7c6b615b199f4cdfcd834f69cf3db683518658ef66d8c8b1976b519a03bd41f2ae2cc469439f96be5c2aac991b718296ae98375cda21bf7d41c4aabe36486ca123dc2285e544ee699fd622448afef20defb2cffe2ce0cef9e7dd1bdd2d2c9df1f3df8f042263b78fa17c06a29359d6d53804e341318203f0dfa6654cbdb0953300f9f34dd731ebc84d034adb5bb3a1d0237283afa540a4ad5631d8aa2b87600bb436a63fab02b76cf9f39dde4c533ea473c910c232249be728c74924cdea9ca4653c02e81aa30eed225a3001cfa74a81806d8aa2cbda042a9b840a913e82074308c79c4af0be11b08d97c2c7ae1e05f4bbf7f65a9d0e4068e91917a4617a51c48dfa95d439b60254be3b969b984374e46d00129a490caf3b143738328e1b7dc3c7f23f636566df327dffa6d56aeca2a27fab8183150a5e3203006a6aa48c2c3a5d6a44db92f59ea04fd5bc5117287e1d1d61b5215c6ea921a71c00c1fa35dcb98,
    0x2e555691e99f70daa27b1c149b1df9bbf72d7bb90ba734c77dcd7ce4c6355c9016e6936b41a92fb99fac607d8aad8512c8638ebdff66b96c9a50288c1466d667f1dae8d8c299d958605a35eeafe5467cd95340c40de1d6de19542aa32aac5669d271db87cb6510eb34b6fdb1e4ea5948197871de6d224e8c4ffb7110f2a5b4d0983b09999f0ce844f91f661f7dc0f2fa7448e2517747ea60a9eb8bc9bbea9341f0da33b162e60197ddae34f35ec44b49b66baa8fbfd2ce312c77427e9d974342f870b05f857f7873553e871a74c37e994019eb91293b313dcdb47dffd16064f12533da3550c46a2588b9cf04f827c970a923069c8aaff95246327439062dc77baa083374718536695d9e132403c208de741e9785f21f14c66a5de95d669f96401232df0a4d1c27fc169541300f451691fe3764147ab1b5d4e97ffc60be09d9e9542dac73e17a9966ce863e5000b1f1337800cc0c57f4e20db80bb9c1ad66609f2ee58338877b9,
    0x2d96a3012ed629507f95a485a276b51a627e4fd59ca6c02084c95e9a20a58da2440421f490e39ea172b1f5f319a00e68385a590a4b953ba7bad18c1438ca155c9e25c094253f01a87ac40293465bf2787a82c2ac7f8d6bb5b54b19d039bd35231e3192e4704d9ebb4c30c56ee5bdbb0d293cf0213703777090b94b8a2555563fc14a8bc361078c190a6a4bd66e2964c9b5d554455c8843c9fe1ec505f1cb8a991b6b4069109d32b830eae037b10dc78b8d9a40640508dfabe19cd228cfaf34c8ac2f14e91fdb79a3b75ea6be795f43e2e00b15b9540cf9bc2a6552e35d99bb0c0d49dec00d2a81a46f3e73152e630c263b7d1b4aec376631e10d87e420e262a7a3acdb0fdeab8c4ab9c69ce245780a26bd6c20581dd37280056d5c45a09d1a36f3f7da5b2b7fadfc347046868157d337d85fc191620a1343c92793f508290338569894e70ec46f89559e8709550e464bac8b60569727eca2817ed2c33b9c0dc1382e372601dcc,
    0x2e787de3f490d4f3adaacb4228fc8a11308bffa13bbb71f1032c8cc4de84ca04342e112ffb50c54d63111e121ba69567e1f323c1833ae016be3c8a95c5b282419e6e91b54f5e9f19f4e4d3b6479d9cf96156cd4c6aeb67c002989cfbba0ed8eb8a47061a3905d04b9c2bacdda0c72fa4cdb555618bd0b47eeee2cdc37b1834bd35d190aa4eb939be62c4c4fea2b24b001f81e660a45545f3739d6827638c5243f4f6b07289b71b383cd0f1784595ad01c64431add397501860d82f988611cfe6ad12a915320e609bef4357330bac3abf863fc9098d0b7405a77b8a6e494e0dc1e4f98783e2deb53de9084bf19c9f1a59ea214a6ac3bb61f6de590c2b3ee5a5827624f0310613267fffc3d1408b783ec4ef643ba6780bddee507045909cb5de47230b5099f0e0db8845a09a64064ba7f13905feaadb338c38acafc2dbbfb93c427d1a25da04db75bfd98d566593b76eabbee4b3a270e33b71291ce13c3382def387f9ea9825cd9,
    0x2db3c6c206ec5ecd6c5d9f674e34568b80275c88974bdc1b57d585d2ce03b382d3e0643c58da7dca6870e92d84e7026a0a4be7ccf1315896af4d80f36abaf80a5f57a8adc7abee41d78ad8b98259fc90ea37bb75190a16300f128d6219635c4de200705da7c635529afb93abfb1ade8e0be006fc02d76edf96abc484856449c1cf88f09c5e2e73cbd165a34355dceddcdd06b6a200db18f8fbb7ed1429290b42591be6adf4210523188e9c7c07a0f29b0f6ba6d94a7f18031a6bd998eac2678685de9d5f4bbaf7b23d42e8cf0ea5fe20fb277b8d57f1cf58544ce19631fb13f18c65e0a2952cecd248c7c72dae38881cd46a202811140d0ed256f31c25f4401a69bc5699680ef65c42b56336d572ef68e806ba51b2068854621a6070d8eb431d35bfad20b5f92434462acd428925ec25b1932032104e200e09ff472d1917f6ee20a41d8ce0d0f208fb458871a142897168d16be046b4744770813054373cd45c00b1541c93c6d,
    0x30d4405e7980662e6f952a21753ff046df8ce3123584f2233c7f7f7a3db06526cf421d079be783c215b9d95ce95152d8ad0f640a55e002ea2fa9acf893fbf247011c60dc330f6e66328efe8c783981fc8429790e9aa96c12c14d702a2cc3939e20eaf7ada0c730aaae755fe1e6eb34a4476652d9e3d41c8c7fa10e212ce8a837a4d5e1e6bf776af9a3e8cddc3a712815f5472fc28f7fed3ecf2f1eb7b49a4f23f51c91cfaafaea88e9deb533e2c06d4daebfd58841871c263bc4199712ba768bbf1102ba2596ee2c45db1fa08a24ff63081d6b16788a73e423c867b646bd6386c2926b55b693781f7ca77d1f41ce3be4626a43b99557eec5fbb2a7bdb0a80138b7bf067935cfc438dfba015dda302ee905d127efcab6242a356928b505261a0c128fbf982897a300c06458922d6b60ef83e2e7b420ca9a85c67d43ffb7c31397d72841f45e1bc10ee8d36ff03c7ce682ffafb5471097c7f038750e6ad1a039a4bb7c61b6d4fcf,
    0x2de39994f49468fd388157971f99e7011d0e03dc6404f42c874c9e3a67d5131a06811762b8c4f09c4e1330501ac19b5fc0afb32ae90fa04559e8168188b2c4f1045cf1699c0d120907840fe0c8982ab5a2418fa79ef651fca6d2df935db5c279360fc7cad52030fe42f1b69c632af5331c0c4a530af8f5cca89cacb47a83c957b05f611416c216650826c386570be04a264c1e3d8b376bd9dd8c0c769d665e02a31576fc76f722deb25b6e1cefe377269e60b663e3cfb71470e5243e68b344ddef872c32e087af9e4920a0f9a000b4e53159ef43294a62b1aabd5e3c57fe23210f8f58caa4106cc819653ab8af2d681098058156c441885941412cd2e3ed63af27c05c758de7c9e584ad919522e69520af500fc931cb58f69d56da7e3122027b4b149940e3a6ad71e792d4232f332137f7df67dd74d7743b9cd52883d03ffa2b32c1944b2c7c32f211e28e19980563d74b26f1b15300ab97134fdab55fb5209603099a573d4a0,
    0x306acbcc46141ccdd80f646414738a69fd56eda3e1e454e363adc389219a2c120020ed37d375165c4776da927bbdd69ea8d81c80766a2671729817116d7a9b0a6a67cef0c261e0a5e2c9a175917feb0d5393c9a021308d369c845c8e2cc0b0ed8b845a2a7f3a9d18ab695443293583b8787a4cbc466908de6098eb1649c339e4ee85915457d671a849a08b4ec3fdf47ff696f575575a8c818eb1642a14f69ef9c1f0a64dfcf6e062c6876008187c79a3113b07ed9653a6a5cc2328bd35c61cfcb69306429700ca4036a5d78bc88709e57f79e3ee6311d69239eed0c7fac14c9f9c0a3e95fdb5508d563a3b1b1a384e3d383eba7df48d918a289548a64ae701b55beea1f0375fa27fa24a7da2ebbf75b0daeed784f6d2b8f74fc6e65851f2292252c0f9f8d01208e5424f7360e18b55faa44357ce04f1daaabb57cd534f8a5a0940499ee8a42758b9151be9339e72e87cca3585e890d29c97ce791d0874234657ae596388c7728,
    0x311be3ccfc951354e16c5bbfe8dfc647c149d9902c4b396c80b738d06d3ebcf8c499a6b1fbcd1edee36602d14f60788951b00ee80975f75b360f81be252dfdfeaec18064b5578f3c1353e93f2557fb0078bb4692e3a12f11ab72228281acf694d48977ee73f91611bdce27ded14e9c86883f8765e8c2dafc665d8b253bbed1371b8cc716b3604205fae06f159d6d8676114c1bcaa2ef3d2eb9b2f91648ead1f33aa90deb5f8851be50af9adf135944900fa959646670465a365ed3527e68e5df6761d6443f2fbf73ff8e8d456628e59acbf13584463765b10b6590a7e0eb31463fbf074c3dd9179da84643ba0101a4e55544251af8ca7702fadaaa0174ff9e75fb565ddb7f6549f8304d8cea7d99c336dc35e0a739133acecd7900a4a5d2aacf0ce2ed8e1c39726fce21287bf15df0fc3e8733005ac606db4ea37a89cd246d62e5e2c9b1dea5bc02023776ac122b5d42f158208f5bd663ee73499ffb273fcc23eca0990784090,
    0x2dd77d0465d258a398f652102335f04231c4b71b0b1afea236d118538c036d3202cefc1c13adeee414bb0ebe8802588c0ef87f4da7ea8e585d93a57b51074fc6b9eb2f462ce4bf5fe3c2d2f91eb9b3ef236809bdfa5b2c87692668dc01315cd48c3e26af6dd601ccf651b3fbaf299c76dab106a04cd34a9d31da83827e245e8cf652789c7e8272e43e51461d2b6e9c63f204d989261d892f65beca99ccda407ce7da858160fc80cb759c68782d5035db020b123f79213a89953d52bb7453ff6ac89829def17348df970c18c5f7abf2e84dffa32d9de4aa70ab48914e473a182f367b40cd98390db8532a5313234f951edb6bcbcd6a5ff52857c8ef30e2222dc1e2a012f6f2759cc574ba37abc565ca7f9109dce74d3910df82f08771b2ef51760e00a951042986931775859894a799ca4183a10ff651904790ce8831bb3dae0163b218d3d9fc3d7ddd43fa92860d323dcb8a73dae05759b4fb2b3a75f3c784b09d0ae500c2ac8,
    0x2de4ac90d9be759a7ba500dcc163b79ee800e0d0c01d27654666369de4e60d2c92a524ca74f735dcd4cd9a3093240b17dead8243c00e150ad127fbb017bff4bba74002a8484fa76f3d4f6d0d82498989a90f82eec43449c9bf4b3098a521a8ec1a5eda3ca72b023cedad795d462ee24b25a162e42943892586886241cc6a30f2ccb20464d9362b2b6ab4af558f67c07589dc81259b24710032ea74ca92f0334bbbf5367f0538f51cf4928801a9d3078231fa938011c3c4e07ffdd14a3e92119dcfc6228413c94c8dc9177a7a1fe70c00050223c472aa7dd66b3dca26e148ba0d6e98ddb265a31df212ba3c3fbb08f7a99e0efadc523bb78e7ad94e205c579912951803cb4c81d97c6bc4d8fa77b92211f7428031d6d0acc6d77f7f6c312f1fd3c9644cacc8ad94dc12bf6209c387fee90a0131499e9c5f30798a03509605f422034b042d034582bce5048fbf1e02ed1a0b6429f135331e8126b5ed8201fa87e9f51ef0dba36be,
    0x305ef5c173b8af20c62b55a824b3c5fb30a9727c5c2adbbb2791d9e8f1213fe03f420bfd315de48c165514a85de980753f8e8f5245fae056853a941d1e0db251d2bed2db82539eb9172fbe49c754af5525186b7c9bb7a97ec51601b7a69e6b2d6c879fb7de8227c0c56d5fc52383d73c791c4ab9fef94b509e671e563f2e3199ebf993bccb4be177c97c41b0fb23b8ca2de3b725c790d7c2c45e989daf2cb0d2dbf09f3ea9cfe2c5e5c9a8fb9c0e37b7865f6141ad0721912416e3e99ef112a668a9bf7754a97c6f308633958118d2529a2dae70b0750134cc49b1c3201743ca8af1ff05b19b387752aee0d4cfc9626d83042a55830e26b3e3803e42b64f9cd88c162edc40bae264fc567ed026636dfade204bd586be68a8b7d2c5bb3f60ff19896d062c86d2858f1b9e0f7c7d9b3aaf461309efff8f5ab761f44d65fda7e238dc5b6d6c89cc0c269cb7df4ce05da88b921c2a61486703113a81e6c23457f26cc6651d8e35ff5,
    0x2d57c13e6496e06b76c59a13bc527f4e6da363ba9d85b880569f14166e059ebd928ef9211c7dd1251b8e4dd481cbf9210e1bb5c87da41695e599060ad2a129705ce27a1af93b78a8cc7c8104f3eb77cd24db933e613f74e431b8d46fa50d8f0ca00ebbff6bd2f5dc6d40c79adb22c5e7be8f0adb894e11f8417a2bc2ed6423aed94530ffae8673732fcc167d247ea4802cc310815b9b3c8ac37fd0b2dfdb5912724272cdb474b9e2972e0f555312dda9467f3f5c72754e19b98fd03e8476305a221b69120e8e90d6057977e1a63d8e948020a779516bf93fe8f6568a69c62a985ae93b38a2c33fd3d637bc6049a960c2af02fd8c7d1aebe2622c510e5611fdf3bdc5f4d33896de345ace34274422fb9166fc6b8ec839b6a4282f26e2263b7df890f7c6bc664e8555f0cbbbbd1a0d22f09972bc3f7427c65accc59758127a6122982f9fecd0832e4d7ffcddbe508376a0c56caaa70201441c1baf97914ae095e0b41266d427823,
    0x2f7d9816c03c4fbd870cebebcbb94fe0d493ed61bf815570d3c52b1f958ad98d3b92965319639e1c480058cc98080af1066e4b2b5d183553c1743c32c0134aac7a42f29c46cba52cac41805802039865b73e4695fbe83756e8b11a9ad17171bbb171b11abf9556be1431cf499c0e805ca689be13d8e0ab640eb7fc0179f93801cd53f2e8207f0864d837036e77b46536850db6a08075a66cf736b9837aca1ad0373ee0dd5d08cebc20451e01677805a007a4d575935a8fcc2cc402501f33bb640c9161687c9a55c398809076ca345e46acd770ff9fdae92f757f33a9ff8a3d8718047b6aa5a3b0f3d19381e80cd725833f9efbe812edb83e752eca3602bad1579b548570a0e515f29823f6873eeb9b541f7e5bec3eb4ecdcb73d5ceab825bace5641337067b1c1ba0efbe610db04f6e2d2b23c529b22cd12bd533aebfcfd108973ac4e38ef631e8bbfb0ee5d6f1050845905005f2bc56ae8a74d74ee47e796c64c2e0c2ffd458,
    0x321d493d9492d220d2c966499595e40fc1b73ccbb742cb049948f527291cbd6a463a88324f0c75a93b9928ec2af2ff736891de768e39cbeb3844216ca8a383dda997f1f82243f685214468c9e2c0cf898ff06318829bc7ddc09b61ae92a68d4121a775be46bb94efa0947e3129ee968640a1d7fbab80cdf12b593b6bde9c0a37da29d6e29b22a5fc597eee8c351a0c8b76662ed1ba734c1d774874988c5b4380ac465171cf6a6abdd73d64d97ce1454d959a640197dad95a6e9d4cda5f51d72de5ef81a0f7ce4ed9b942022188ca26d698b551da238b27b2d4ed08fb6248c6be2301989a85bab4bb06db1774740a9d33e17ef05e741d1e3b5a71a276188ae0f8e386d092b85e2ee9b5a941f1f9cd8ac47c970303ede77bd13d929cc57a3fefdce989d7c7928c9c09fbe58d640deafc575617333d5139486b197b6f65ef036c431ddaf67294e7ad06a85f9349fac816c4a5c52a26bfc5bcc347854d678c30eac153ad06b2d5efe,
    0x2e7f641193030a5bad99bab203f8b5b9caa251a7d69672f92b466ab55df933095ab3e2c0e40a90575779edaf8231437bc76acc03e0c0485fd6251818bbd21a17aa18d08ffcf2457b68a130ab56ac59e4a3d8e962ebccaff2af849e2b362b781db28eac4a61917a817dc2de4d3c17ba738f7db7832c28e39bfca45718934b1a587209e40c70902a3cbb486c15124a274789d68e4a9532a74a5654325f2253ed60f1c85d2ad27e15bb47962d3e76c62929d0726a041572ec53ded3a50cc494b696ec5e1399ff7319301c6dbd3e9d7ac40f77e7bc55c9b9e5b050d780205c5d8d4ccb71e6fd0e0e429498ef88335ff2f48c98eb73c4a29a786d5a836066280d65b83679da00f97b1a450a1b49f4ae75b3244f3f3fff8ecc856287734a68a06c8f766ff69a24f854eb16d91747ba7955dc7283d802d78e3999c945c9e8e8bf8ff213e479406564ad5e7fdcc2e36380efc013ed3428e248661f610185c5f2ca0daf78afe0511666558,
    0x2e3d25072b4eb3245041e96b2b761420275e918a2ee067346f07c1f69ac13eb3e4f42830c4c0f89924ca06d06a0442ad5d80f0e1e4b3cb2840321ed21415c201266625cbb2d5aa83a235a52d38b3095c4871b7f91ae6cdb312bf1c947c23077d41e7f483c633c59e92d8f8aab9dad6193b7e67bd92cfdab806565285f00b381f9009c022f962337b2d33cae6fb097e608934f63c4590ff7067171f3f4306dc6c9f88e452b46aaaffff9450a697b58619a383c27dd74bd8b6587900c70072d1f3fd1032f21be160df52143fdf20c7657d37dc7a9b300ebc3221c0bf9e3f568f6d2a25911966d52a18abeebe83b6dc7e0b90d4fe24f01a9a05b8156e73ee0e29c2b4b3c2fd02d1c27dbc2d47ffa57ff670e044279a4912b1883ff965b3d7cf82821ce64d9be1eeb5b7c89baf506de0a886996749b949c113fe652cc6cfc14eff03cd6f57f7965d453a6d8d8b6e1ba67792c0839eefc0ef6a917627621a10bb65960bdf0a2e17e88,
    0x2fbd40e4a198caf8cad76168c860b7d577df1a92f1ed5bf433e64b9d1e7b471546b8bee8ece1ff59eb272c89034e436ae4f9cb1efb0f5c79f5fde932d08faf644e65762d5f1e9b0ee5c4f71aab1eff7cfb7924c8c73976cfef438a23e706c4b27584c1ddf2e27d8b4c220ec7b0aa6b740d249290bea9e06551521d18ce4760d5090a12f8d748acdb718747297a966f4d63ab194ff8ec727ca36f54b2a0ea8ca081b7948ec8c11bfe1292bc65553dd3a091eec9cb169da842e1984a0c66363c785df84200c03fb108e539998cb3b246402992b55f67ab4e26dc3a260aab8c7eacad851cd5bde6178d902dc35325a7909761de03debfc5f41c9370cd9e660fe301e004a13bfa6a812c2946ceafd644887383cc7837f781d8ad47d240e7490b9f9a0c8f68a0d59de37365707192e059aed3c14ebc86a46289b68a620e57f5d424e69e6aca77c03cfcd8ce6a4490172eef9924ca674c5d693a490f7a8d022063e1851abaac059c261,
    0x306da6c69c13f8f74c044767041900641177fba71b640fef2d0439c74cb7e34d5c018e86fb2e24d5a64ef8b28561f964550ab01b9403087bc33ee89caa68816b9cd1647c67d05031ab4dd34fc5be566c9dc93536359ca5599af8be5c1ab348ac87077715f44d552852d34e640ed43336b70dc5518ab65555223e6f5d340f06f87e11fddec797a3a69f69972b866120576d9ff4f3a8cec604dd574e5f5fbaf31acd2bdac11e321b5f1d03d5cf15f3fb5407e80e78a6d1d1e25152cfc2a263be32c18f3dbb59e8e9c30bf0fa16c6316d94337a4f6baa0b55cf91404f3a70e3b2afd4668e60f855a891a24d075490b9512b88942ef8c6b31be18e61122c3a854ba11e5e6688f54eccffbe82cda7d6e21eeb23bc1f7d8ee1523a7a245ec5ed799c4ba5065b485bbf2c057741d4c44e99d01c522789952b3c21aaaebb95648eeb19cdcb69ba25e7ffb07dfb919a6c88e744a5d489913d2ee7e741241733120e2889e3a64dd57e2779c,
    0x32a39ab094186a3114d87c1410394b2a993d88c8136a10d3aff02cf3c641241405c2e4e5a48706c9182a52d1dcc4e2648e830e349e1f8170a0e09ecb689caa6da6c44aec695beeea4be249abe9cfcf567ab300703d487fb84ed7293b1042f8d8d309c6d77faa96509a38b7fb91d2e8a31d9eafbe5edb8d166968354db4ba3a4cae13baf1043c59624eaba1326c80dd95a76a88837d4947967490a31c6dba711743eb9e2795e70fab9bfa9bd963a5ab3b3157f91272509b80f60c2f360fa1cccf73d699f9ac6b521ae5c8d0164ca6835f10a065ee12c6616c511f1e214bc318b8d5101c92d53678c51b24ed1cf4367cde83fcb0add020d1307de07b2d055210f45eb76dcbfd7c7a0f4f23b675537e975a02b9b7eac679ea1b7ab93f0519c030fce7819171fd7689c121f9a8a7757a9cd641964337c07121647a8b7e53d6622774ff5faa58844e965ddf5cf172ebd221677115a36f379fa8ed5d689f5c6f950f5540726509722c7,
    0x30daefc9f821292bd05906aa3a508dd3c4a5654fdbdc23f7219cdf38a0affd2c45b3888196df6ff64408a692448e0e263feaeb84676aa101c4642b476e5cade118a700208da4150dc5e7386bb6c5302cedb7d2d7ebf0f2047bdab3865f10b64e6ba8bb92bf67475343700481a0f5466a95de2e2feef1f392e15c118e327513a8c610ac29f06be8449c7e509ddac4451f7e487b08236f3825abd2e5a1f19f388f7319f773d395d3b6024e165f22d8ba7af84a860b73fa468f391c87270ea6fa3c10ef65b2738a425f11590f4ce859b436966a460d048a543faaa763bd05706b8b127ed2a3e9ccb57e64e505d74bf3c0b8af4d6b9b09a6147992da067942281c5af77acb1a6418e3562a4a5110e9301eccfc034df0fc2774f0ce9a229d7f1d68ba4167b82554ed7a66429c4145f53550c72c5fb3ead5889ee383b327b39ac1e9fea5d01248ed8c0027ed39558c58041671d89e1ffaa0bd3fc52c1a2d0b3c9c916dd84c4fcec1041,
    0x2d051941ab89ef8266a7d505a95b14c329ece28cda5394b8d1bd04396de47b13dcd88bd50b65fe61dc5a9e7d46a0d8354a9f18237d6318b40c4308bd49e2d144e5e9f1f1a6eb33f85cd56427ea822bb1b24554075c6de03919a462bcc59164e8b1ce16d5e8a0b8f94b0df19fed78d2684b76283f244a59b44fdfd36953195a571623b5dd68668da137934b191ed49b97dfd08c76aa5a92830ba5f02a993f6cc47066391440c873be77f3a2e4e645f74677593c21af7b3a9409c1e7b43ced634cbfd12fe3ffa29598dfffabc13b1128cc9202116f474ffee6fffe20a056735e53cebd76490d56eb9b6fee8888d0e495d37cc4ea3c7e71dd5145df73427b23d87d4c8ad5fb82fc0cfd8b30703b9d4dd2d3de20f80c8b5ecb2e0ec779e8429f2d5c7c371d0c381b5c71384d83a7d98f0afac5a64ff32822d6456099e3417df4fe89dc115916edc9ce0ecb4b8cd69770cbe8d69982b25373c7ce685b94d605b6b3e9ae87501d554be,
    0x31cb247863069317b081f4c09b9e2cccce500f2d6b6a0ba0826a6a08a41e6873b8e1d7c6e344f5963765ef097f39fd98091ec476ff5993432fde1d3723d9998350db2d06fadc124e4fca00275c717c153ccc50e201aeb6100c2a3c22d0a4ef636c337a1c2c6fb692425e2dded460e180d7063842cce963f3c20e195fb4033047a78ed4375133cf5f429c5163b4881a6e8d34d8b5d92caad31c88bdfc50bb2e6464c951a535635726f786d99215384f49dd4f9a649567837154ae0abca4b1a1ad727bdc3d60133216bc2efd64e84abd050a4fad3fedd0d10969d0541e39851f4682f823689fe008832e2cd5520ff9b8013449f21686145af2a4d308347f8cdcb464fc77c628533d3d798c30a9b84011d0b00bd49b68aa0507a6c6fa8fa0ad486dbd3c6191f6ee0f88af7a542712e7ac8b6d4711b9c165706fc26b80a3251ca1031b2ccfa657f0cf744fe0ce63cb4b3d2eaee3aed3edc494678c8a3587891f44cf25f0c3ddfd635,
    0x2dbe5601d1b0ac402cb2ff3ad4b4d26e8434e4e9a78a6e5aaee8ff1d691aae7585616b6f6845fcbac7177f13c0475c82dd39597b9f5aa7253b5f85fb594d61b729dca2fb9fea995126ad3c2ddfab4e3e365546c5007b5eac1128f6860fc6e96ef0f47bfe40eeb6531e7dac02d839b099051c5cf871a0dc40fbfdf5de1f6eb5a59507829a0391a226fcbce61ed7be3cba6fd19b91317e5fb0cf4e5e9daab99157b775127770d7372ab2f9ce50c14ceffa8adf65c209df2f83aa52642b4e91985d8161a9eea3e83d5652d8451f020aef43068a25546a1dbd5507ac8cfb5609be0d424a880cbed13f87f2bcf8f9acd882078a11353cb91e740791e6945bf923562c1577d103c964e5dc2979814e5f4a10a459a877ed3fbc0b9b1444ce872cdd4df42238cf21e3a490ad000c7b8f90998c82e7e0719b0e68244336d6397b502535eca4c77c6e9f94e067150be0403d9db681a7d0f34a8a2e028ec5c11acd83e7c06439d20e3415ad5,
    0x2bdaf9e5614381b527609c44a4c12bf0296a51117c4eff2b5e80717be7c14d6739e5bd8b00ba925f766ac14a2627dd6759a97b9a687f78c5d6c7c54b9b5b40b14bce978af884dc18a284216152511ec0583169b4beabb8367ed2a11fc6236853f8b6cb5d74fe19e58444407deffa44854b1557a97cff90a11466eab3e574ac504dc4ad4081eb6861daefdbba1bc14d84c05185eece7652610e94e0c50c3ad9570167838bee268c4cc8e25f29123cad00d61fe376633ea2c010da19a9d51abfe1dfb4cd1c27f0d044771d7051122aecd6bc15fde6f15aa49d84057386d98329af219a26ca4ccb21a7c0224786c03f3534d1cb85acc5966fb74a72a64ad004d89bf6545874f6679c423499269fbe8c7de14385b2ca4a58b4d4cb265c0d7bcb733005280a4ef736f41c4f6bbc3554cd6b7ed2025b83d13d78dd19ae88f43a7d5dc6a97236860fb215e8add60d349a718375d03f55765dffc74d8ec87e36cb74d162620024f29dfec,
    0x2f2ac1cba5ed701373dbd374b3620804fd0ead1eeca7a03f55ecf5a01f448987bbfa554b2547a289b57f19d59de321ad95edb5d0a30b1ea3c8dd2842921d68a0bfc5eb63c4a207546fa91c011cf4a1c475459fac76eab8e611b4c716910c4de7bddf3e7f0070d16906c9f5e77fce80f95b1836782fbaf4acca64447d5ea28db1f2b6c58c915384d24ae4e83d6bed7c793436df4aa8165e87d5369a554c2a4aa70da561350885e05e067766cb84691bbaee9f8d62b0786ccfc3cda83d03719e69cebb21d4076724f979f80095a5f83bd4e8b0031ad190aabe89976cbb415d0aa4800485d87d1bbe4b77e1fdae7220be1f802b832daa116ce2bcb812b96706a5f58411ae8d3ce9e3301e41de824eac4e078acb0d0606d395d7f0832903c4c939b2c02ec6f2827252f57cc24fb595ee70e2f1cbe1db71d0b8fb08bbe4a18933473add2e2ff70e735f79364283d7f7cac30841ca3b73dedc2c11bf86b80f2fff1a83903e3aecec431,
    0x2eef946ce4cb2352b71aa0796d9bb0475619afc7c76f9942e3abd8292757d3e7d99dafab961e2f006eb578f25a749c5437cc1d0805f83e66b2958fd99fc0373a7e86441c298a299f9568e59975ce61e2aa22a9ee5de91fbabe465099bd4f3e35ca3731121bcde8bd388bc45d02e5d9f30de2eee15adf42313311584caf161b9dba9f1cea35b4d753c4c9cb9a7a885a5c62f878f8485b4204063eb9cbe508cdb81780486c072e1773860ccf7a708a7b61446068821fecfe114dd23d757c4f44618e5c7184ef133078b6cbf805e6c21e8c6ab02d1ec16e41fee3cd5d1a0d025ccb9cd1016a97535d1ffb3e4ca38f4cac4b2121a51b102b7bba2541535aa2a91b8d93dc79033486f4d17e7eaa32c665b3d38458af9c7aead4b98f860fdf3372b786425ff310ecf335db35b9e087ec9795c01ca661a7d7b72383adf249287cd9fb0bc744d2572e15431cf140839225c50130be2c77d785bfd07cc4cf03672f07ad292f07759604d40,
    0x334764c97af4a1d6337b31ac761ed6d3aa772a17072f4f43160096e402e87b9cf17012a77004c7d9a3abfe9c43267bd086e16e2719c1734a13747cf2a435a2e3b6af92ccee2d8dd40c317bd3822594bd57259e49294c8a8a7c392cd3d08d6a55c0787b094151a83ba877aa225a650252126707568b5f4436b5db1aa7f140d2d01c4a239edfa92c828c4c115f964b8514fd1f2f270c8495ed3e7ed507aea5f1b4906c345a0b96d82030efdfc7d402783e42c010f0d19602361b71e743d6a951621b6d2a75aa87b80bc30b321c998d74038a7a53283b0bf3f2e2d2e6876f535e4a5c636e560ca9075bf91be0f0d8f66a3e4016fc1404875772012fe8ba5f8ee37b031b06ebcf5a9c355fa8569a4c17ff4a93156586629b2c04eb9ab4b3b4aa1bae1fe2216087cd0a9a64251090499ae6eeeab0891c457ead5ea3cc5dd1f3afebd3a98b805e2bebec4f7ee95a5e09fbb4f716f3b2294aea4a431ce70adbec354237c1ef2cb1873de,
    0x30a1909d881d76cef41bc8c2dec6c289421ae74e9193ab2f839b07b777ca8986150777a285da9191c9dac3000e549f83e0c93296e56152252b4a87e3bb6abfe63c6c5a3731921c73155354370fdf57bd03f6e8869e3745916a1e80561cb21b255992d5823b7cdf832738e6d131e565b64124250bb27f02c38ae684683aa05deb7b4b0ba73e4b5776f84c597e8a8b156cb48cfc387d7b47e44710de3360c3f79cd4328e5114a3dfd39cc0223a36cd55a3c43401d94f119cb96f8d7a31ea5d11446c66b148d85997c8f93393f72e48b7cd5d08e6ae21a894ba034f13af71a591b6d2a87d77a81c5c38aa2c8872d0b3e431ea8aef4f6c2935dcf489d6deb23bc20967356e656c65b051e5ceb5081365b16b26a6f9292051acd8981fe5927433abccb8d4d5ce97f5183329a99226ee49a5fdc83db740521e450c9cfb8dc783781ea4c920ee4461ea2fa9496043dd453562b98276c8d323de23bc3350aad9d848ddbbf2ced334a4302,
    0x2f9f8290f98ea05a6ddac6a2ee1f61de90c6872dc1cdc6dfe65f44353aae76be86809446ec7b3756575f87e7e1503ce8430a77a8f3413cb60fcd396f02690fb85602c6161042df2950c132d914a918b3d0454026929da69329c1d56825fe3a6c0c503492b56219baf26f8a452591571175486eb4cf71eb4232324c901f364dcdd94e0fc4c863284aca0fcb1bb60ac948d65bed2018613b04f5bd30fd0149389ccb6a79e15b7a3599d7aec00399bc2004b9f5fa704e120652e1b3b53759ff241f71e6b00e7a850f1d68f564db7ba54a4b2f90f88103e3f678140e9bc47ddb892ef025f3fb41f1e314081386267f98fb9df5619615441222c87291a9f3745b14e859bca032aec5b6b2b4fcfbcfbcd92ca29abc47c3f3f9af4af3cbe939616256a2e6366b6f272431bd07a1e400e66869a9d02d3aad88db8b9e996192dbd7deb0c44cc1aa9d7fe9ff4bf5482c50f21c5f8bafc77e5f45a7853310de43f673ff6a5350229a40715fb,
    0x2effc887a92148a33ad9ac785399a5e647b254ef49d5ac31c09a9bafd2f88bb559e4ed081269bdf7a4c8e17bf75147069875f89c372c67d2b4c1b66131649900ba0fdce8df70f3b4c27914ceb8f01962befde1828569a7219e42570238f292761246242ef2dfdf6433b4f0fcb0ba2849b4122472b46f08407b7dfe83eea282ae31d709dd3a110bad465129ae4ffdb784fe818e9c7f20ea0ea5d8348af5c74790926ad5b7c1c388f37003ae6ae19da176aa4c1c8ef45f0093d10f5a7a8a29a4301a1ad5bb65e14f8bdc9687e7881bbe127d049db13ae52a0ef286d98b7529e85d05192f12461b2c61be99e053f56a61e5976d6a4d80dcc99bff2a0510ba30eb649deb9231ace6270d55bdec057b9580761ef88977c84389cede091818ed28d3aec62d10d36c1211201337bad34cbc31f8e1f04aa8dfbf41086d5fec20bc88f385e0cd441f0d20e3b62aa7a6b1ae74c09cdeed6752ed3886e44542a7daae666d1b09a1cb4e8373b,
    0x2f633089361450cb72c08222d8ae9486462c765e8d80e97becda95786ac63b1203f617dbedc1ecd7d0cc849c123fbc04ff5bfd1841438691834e96f4e5b53c616f84b3ec2f44275a5ec2909338d4fd04627c593da2c6871a48d3327bbc24dd183e86cb7bb23f9b175b61e33cc2c889e3085794c1a21bc450dfdcd720438bcde33def39be191878989534e15b2fad3e5e1faf4c49532881681a3e6e9f8b9cbf0a0bcd177543a7f69bf73d76f2e1cc0416c2c9f2ea9997ace58b55a046a80ddc88f67252f41c842a184d7d514c0c11cef0b51ceb731c09d34dd3b47364afa6db1951ccf1e3b1dc46c37ffb3221948e848951ac3b883dfc6f4649fd6a6c6eab3cc622e4b4411e64affbe1d4a4930b2e442de106080620ddbc404ea7962c81975e21b13aa8862fbf3b8eaf06859826ad8e19aa0c2377682371b6eca846f17e053d8fdd4b7bdc5ec7b6af249754e84fc8b5933f80dfc60e10b317b0f82cc51929afa085dd76cdac1bb,
    0x348172da9b6d6a0076a38f126ddd4eb46d67b2a1e9981d57983086b8f798e75f152f2df57d9d12990c7401e90c0d08214df2fa6b01b0e8e98da976f9789acc52f380cf4549322cb504236faba2e4101d307340e9ee27c7ddec4e9db01fc116f438f9c330417abfafe1a432103fe1412b0d048f6c5b6f6b54bff0ba542c36931bb71c3d038c2a5119e5849c95924954999e8c101c142959f9912a0fe6b6b52c33953cee21c2a8a6a473b5aee7e26abb82dad84a0a1935d63be8d85c641478b0fc191b33b67187fe6a37e28760441ade951b897a9c615452928a3de312c33dae2a73c1cffa645a0627c87a084bd8afc3d1fd43ab3ead815142c3f6f94550c0ca974f5b05c61a8941c2383eeccac6ddff96173b5cfbb9b1c0ef22ced5bd95d1c8090268027c13e24a6ce0f31e2e840e3ca245927057980c7cb7de7d056b67bfeae599a1cdf1f8230a178c3c19fee9e1c83550a6385df72396e2dcb7208bd9a8510592c4a32713407,
    0x306ec0fa50ce3decffd3f853e24f7b867dd092ed57cadf11994e50d5c45656bc5a08fe351d013013314ae96d8c9aecc47578122893af2dd318f91a9bb15a6b6eebe3d56706b1374a6ea66080aaa7bd6a42ca285cb43a5dfa2d38e1c7004e3c7a845343f4eef7876d86de26725f75500a94dd2857146fab7d80d27877340cef3f6d45168dd457affa8731fb70a702575e370b3e0f18c9c947c80518b5a91f1cdc5340d75a73f0070a8345df93404d5a3382d1a45ee6e672353655c1c3759ad52cdac63d335cc3f5521a8e32b1925d4e13a0b8d0c78bd380fce813a4e8bf817465cb1ebb6ed8dfdfb4185743aea38ad09d9bd7fdc89155130b101239821d70fcceb62e094c9731526ad6c06fd24af8190ae99355f33c07acd1ed1c76f8632f501d7f8cd29573a6f36091a71efa8bb6fd910af0492d2f35724d82ea081b040d76fec8ebdfb6d95227a7df1e70f9bb9b7a411f571b7ad1db9138d0c89073da4b3d13553c472a7b52d,
    0x2e9ad2c61c0bfce9fabd47ec5482c56861d04d00d9cde0eb5fb00c22a90d76de43dbbeafa0203bc41e96147d2c319adef0d033142e25910f0b907f9936c8051e9cea26a7115f48312f60b00bbe9aa580b6efb24138b93ee92c6912bcd4207b7c8b1f9c8bbd49513844d294e0672062de008c0cb4528c2a09499a3ab585b52c078652349bcba0675dfbcf29709ed9269c0f669bb16d460b63097dc63c868ea4ad7e4bf1a63b1bc5950b2235bd13b089ee912ad5b51949fb10b7feb0aaff1bddcef5c12a72564c1ddbfc73705c9c99de49aee1a12b4f1abd18b422c6f0bfde920dc3c335d529534c642c3ef459bfc4d0bc506638f6c95311368d77a53a23745fd6b18b83ce6cd03adbfd7acd0366892a4eb2d238bce0138e67f47ce4c24b4e1879f4ad3e87d53a636c35fe363b97a7806bdffd2c875c1d8eec74ab53638294fe2f205e67a20121851c49fc9a6bc5cb3d353c919e0e845bf1c4786743a2e9f1dbc1c205b5f8d23cb,
    0x2ad8ed02699022fbfecb40f5fb265813b5a289afde60625dd974f34ae8f87f39fbe44b78a90f4b6b5e2201ecc27b39cf75f1e0fb8e24e669dc5a22b957f270bf628d9c1cc8edbb72f46aa9cfe83f7b53ebf6977bba9aee12b0e86f1fa229fa7073a6611c5f33006f0b906ff336c21c2ba83867963a2d0f1eef0279ed418e93605ff8cef32a0828a8f7990247cdba1b4237c471cd8cd1293d056a1efbec3ada14d955bb63f9fcc19ea26614dd365d57fdfed1f9296a4b472f8f7b6984c9dd7ce7166b995acdfa5f5c3c2764a2fcfe9d34a8f9105fa69c13be702d35af36cb958865139dacd3a9364a6013eef14946310a5e784af6b3ec30f22e2b550c14bc3d6f0910f5ea81041a6ea8441d6945d5ca5cfeaa6281736c59458ab44990928189f79e3f3d7c65afb8e0e6d54aa72e03815ab1aa585db22f83a8d817409c34fe9fd92e5d6797ef45615d5c6ada38bb379acbd406ecc5cb82e84b1b45d5640cf8d0b2a7c156c496141,
    0x2ed2458ad9ec269a1f3fd6ab163f3a4e9f4e07618d0478e17359ae437f940b6b16e3e04fb1ab7811d36a7542d5c2082f0e5c571b4d944280976175e99d57ba55f420a2ac0d0c31385aadc6bcbad6bb18e7bab2a7310b00c19c979344e818aaa2d09ac8382b497c2d17b0269e821545f76c9b785186af671ce6945ead7207ec06a9ad0c77b6e700e124d130a4d9e5de9b914e3696338f975dc3d03d37c8d3785ff5290ca69911832b3431c7a78af5011df4e4f50a11d84667b4c448ee9d4ad1d16cbd19f6bd1424c51bf0475f1a3ad900e0bb3794dc2e56a77f09f87c6bcaf0d47f49ccc3236bac704d783507db288ad72aeda8cc30ef81fef181e2b7e0998cd6a7602979290a62b31c689884c7330848e704c9e13de8211e0cc670f3396fea0b53af8959e711e858e27dfb68af7c61f35deac8d581a6efda5035d5976b16a87258b2ce9ef7366742b3e2e1a298b9441def6063cd49b2bb8b4b4365ed7807690a37fea446a9628,
    0x32285d4392690f69d6df6d030a089eb8759ed81282b98ed1b07447d22ffeb00c211ffa42ffa7ba78780dc30627956d53b3f0afea6cf81aa3373f2d03f874ef25d744c00a208ca27cb9543d585e0a9c42b28596d291c2cd11244b5be73bf18880f09fc93528c97ef9bf38a674087e58474d56b0cfab911ce180416834162cf70fe13ea685559ff49a9cfd8587d31e38b6633e953791e8a8078df2408479c8bcb3ac714a768fb3bb7c38140ac5b8ded3904896114a03c830b678f70963b6986ba55143cf82fa5e3f2f05220195353f06d36a49f3e0d48b1bd1584e23db7bfe3a78f55b6ebb827a90dc00ee8dac82f5485eae093f7f74b0a41d032e5e41d67d51923e9f9cd16e2a57ee26d5de700bf88484562ceb45880a0707e25b080ab782cc8923d0eb7c43281a92b135558769cbd875b611d2114621beb51f20c94d1220037a46a11f50bdf72a525187042bf8bbd3867e5adf1b6b57de7700245e8bd445a338c6ab1661a0f78,
    0x30a4b1650453d85e96f7ec5a7895279aa10098fde61e38557712394502bd888699398574f0ba65671ea00179531a093891572e49176637bec05b536b646a214f644a2de37cb73218350becb58b716b94fd855e90013645a49f843b7fed8b0c8f7048b2ea2a6e01cd5d7cec6facd594f6705aabff14416245d9a982e1753470577c1c81e507da47468d1522a8b43e62353ad68fc2a330ab19ef76dc9cd804e4c6587eb78b604dc8b6ef7d0735d4ed372eabdf3b421607094d69842bd4f724d345af7a01e0ce7614a097b9d805e11cc30dac5ca181a056d9902aeb7cedd7cc19fa84966ed018468ab0815ded7f0cf0ca78c15dd79ad9aac7adcede5c717bd43faca8c9c3a74f4a35da26b31dd1d11f60451a024c5f431c31dc19f07ef2ccba065eae054433c976e54bbd1214f361ae1c87522bebef7a0360f2d5df8a807abbc15fe3b439c97b0aeb4faa5ced96e00dd0a962ebe84ee06297f158090b1c10f7ad67a78a77da2dcf8,
    0x2e191a9142a06dcd851f5666eea40ac3fe1ecf545b67329256093b6148506638cd8a9cc6fffffeeaf4dba3511b04ef29f1e661686e48d517f770ee6e59c146c7f6bb2f3a004d1cfbddb00ace5992f6d99c0deb987f82d9482fea28d1b1257b173e64ef2671070901c244a4ae7e19dea3b84da086a669ef0861658680f2a465dc9da8f78295cfe16c48f4b5ba749921e65b09e0bb0d594248da3a6cde6ac15e6c39080da140a32e53ce4d320464ca7a9dc5cede971da8fd4633ba7c93387d8d9f38467a431d9f75d9f0572283b1a9b581c6aac4c2f9bc312f0e6ba569de59ffee6c65d3ace47020d175fe2362cd71fccc140691b8af9c0c0e45d9c31e11a04ee60236a0d5d681e7bba7adfe0fe4726020af7d2a2249c10a99e872d9f483939ef8fa6f3bb8563d5036e24b29d157088ade42c6e5ea008c0331d0f4bca84b8d675551ce01d1679cb80548beb0d19e59cb81353c71df996cbe438bc6bd6ddbfb880d747fa3c9cbaf9,
    0x310a41864c8ca812f7fa653af8bbf0f2aff9c7b0ab3a94c0ce0598b58bb3116c177a0a9ad9cd11319a07e280c9f4cfd9e704447512a12f64f85eb22c096dede2ac7f5c38ba6d61ba8eee9cf698f30c136e81fb211e97c29149b8056f67a1ac2f79f7e58c5963b0fb4913ba2616c8a4e9acc4e222b71341e3eaba99697c0db98a6761fe53db0e7e17a315006584992a3922d2e9af4931e050ef7d3463595999bb6642da084fd374e19232d2b3767a6c849afbc3abd382689229e82ed664b85aadefa835427d650179f236ec2f7b348aeae72384ed06018bbe1007d5a04a410477656fe4439c08506973ea2246d63624603efca9cd333d72c0124705a96ce558e76024516333f574f3aeccd4850578fddda4b40ea2ab1856ece57af804bab07a92824102be4a40baa3c26341d4df202c01f9045147c358677587e5aa9ce0ca9fd582f983ecb81659a6c7100df96680f610e5b44e8cd2378f015a571ab9d6076f468ac304465a0c3,
    0x30ac6bd035aa375cc4e5195724de38f36a48a544d89c3451d2b3abd3638b749c47871cdedabc3378b61b751c762f4f10a7b610da9121ef91b5a968a0e2095e522ec7fecd545dde6bae3f22e2d7bc785fef4f6a5c735d5ab3c41f9f8377c2ea4e76ff8a69b0d9a9a88819e68566abd975f7967a7a9ba415e7f3c501ac608c96e37fe97c8cc4cee07e9477d0e01ee8002e72725d4dd902a7165ff5eb3db5a61cc83ae6cba99c776027862a224cc480178b45e1020397ad758166478291d3420c116d466c821fc5559522c9f9026bdc8f050575df15160bdaa799e43246bf9b80611d7cc056dbd4ef9131bad7d5ec0b8a511bf5512db2b1cc5232a4de5c7647c1d759488bffea25b481a0e0e057bcdc415699f4305baccf672fd31b75d3c7d2359574cd77ac8b9a337cfe7b13ea8d15b441ea2a012ffe7304d035280d23b9fce440029ebcbd1f02dd1b8fbc97c887fb9099c66ef5938a7cadd8f4d52d9ce530c62616155e4be2561,
    0x2fbbdd4bb825d2755f24b414a4659ead30e1c78b10a22f97cde4a194b3479abbd5b8a235d0ebcec778a503b2dd03c77b36b3f4a604bc42213a09aaa4c98146bc72f719efcce839b41837f29320a1d88dee1543bb74523bebed95ec2f48a93fe662878feed908c52dda6e7cdec965880a5b998aeb862b16207a656eea575ca43d1bde25b6937b04099e3e18e97e6a9121d6351cd52116534ef04261b499c2a52f80f3d5e6e0a567c172e9f0f42d8cdf5574ea6b0267b8eebe8c560a334f73c121580fbe0514706b51240ea0fcc941a9289445de701b387e1082088d569ad224d5f10a05642de426511fc10d8e24567527342b697f6bb8a6826e9922cc2c369ffad77a3511629a5cbc7f46a620501885f62aeb6e491639f1fa70ad646f98ea88a2c4c928932f1dc6bcb41fae41193a5d3f7b963a36c0bf9ebccf3458489712e598156c680a87280dc1a8943a7ccb09f415c931b165e10026a7f3a7c940b204043bc59daa4d1222a] : List ℕ).getD i 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem ok46 : tested cfg 47 offset 46 values r46 := by
  unfold tested
  constructor <;> decide +kernel


open Sun303516.RowTest Sun303516.Dyadic

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem listed : Listed primeAt 47 226 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem volume : Nat.factorial 47 * (2^2352 * offset^(47-1)) < 2^134400 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem separation (t : ℕ) (ht : 135641 ≤ t) (h : ∀ i : ℕ, i < 47 →
    ∃ a : ℕ → ℕ, CertRow 47 offset t 134400 i primeAt a) :
    Separated 226 134400 2352 := by
  exact enforce (t:=t) (K:=offset) (b:=134400) (E:=2352) listed
    (Nat.dvd_mul_right 3 _) (by omega) volume (fun i => h i i.isLt)

end Sun303516.HighCert

open Sun303516 Sun303516.Analytic Sun303516.StepAudit

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem OMA.solution : OMA.R_mo_303516_R3_H3_R1.H1 := by
  intro rows
  -- Keep t symbolic while identifying the logarithms. Only the verified
  -- recurrence is used when passing to a higher precision.
  have sep (t : ℕ) (ht : 135641 ≤ t) : Separated 226 134400 2352 := by
    apply HighCert.separation t ht
    intro i hi
    by_cases hl : i < 42
    · have hrows := rows t ht i (Nat.zero_le _) hl
      dsimp only [Dyadic.CertRow,HighCert.offset,HighCert.primeAt,HighCert.ps,Dyadic.exactLog]
      dsimp only at hrows
      exact hrows
    · interval_cases i
      · exact ⟨HighCert.r42, (HighCert.certify HighCert.ok42).lift (by decide) ht HighCert.odds⟩
      · exact ⟨HighCert.r43, (HighCert.certify HighCert.ok43).lift (by decide) ht HighCert.odds⟩
      · exact ⟨HighCert.r44, (HighCert.certify HighCert.ok44).lift (by decide) ht HighCert.odds⟩
      · exact ⟨HighCert.r45, (HighCert.certify HighCert.ok45).lift (by decide) ht HighCert.odds⟩
      · exact ⟨HighCert.r46, (HighCert.certify HighCert.ok46).lift (by decide) ht HighCert.odds⟩
  have hsep := sep 135641 le_rfl
  intro x y hx hy hc _hyx hd hm hav hq hb
  have hs : CyclicSet x.primeFactors :=
    ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
      fun h => hx.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h), hav⟩
  have u : Frame x y := ⟨hx,hy,hs,hd,hm,
    fun {B} hB => ⟨hy,hx,hc,hd,hq B hB⟩,fun {B L} => hb B L⟩
  exact u.middle hsep LowCert.separation
