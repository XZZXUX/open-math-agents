import SunProof.HeightFactors
import SunProof.HeightCap

/-! Height of a primitive difference, with the larger prime cutoff on
the difference itself and a smaller cutoff on the two input terms. -/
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
