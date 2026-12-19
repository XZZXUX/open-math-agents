import SunProof.GlobalSieve
import SunProof.LargeSieve

/-! Separation of the reduced fractions and the sifted-set bound. -/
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
