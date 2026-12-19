import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
/-!
A finite Euler product and a logarithmically weighted harmonic sum.
No asymptotic estimates and no infinite Euler products are needed.
-/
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
