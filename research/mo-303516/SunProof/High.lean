import SunProof.Box
import SunProof.Wheel

/-! Match the analytic estimate to the height estimate, then descend
through two finite separation bounds. -/
noncomputable section
namespace Sun303516
open Finset Real Analytic Height

variable {m g x y : ℕ} {S : Finset ℕ}

theorem Setup.product_lt (h : Setup m g x y) (est : Estimate) :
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
  obtain ⟨C,hc,hx,he⟩ := h.height est hb hl hb' hp hn
  have hgd : Height.guard L ≤ 3*r^2/10-10 := by
    unfold Height.guard L
    nlinarith
  have hfar : exp (3*r^2/10-10) < (x.primeFactors.card:ℝ) := h.cyc.large_tail hu
  exact (not_le.mpr hfar) ((height_card hc h.xo.pos hx).trans (exp_le_exp.mpr (he.le.trans hgd)))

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

theorem Setup.wide (h : Setup m g x y) (est : Estimate) (hs : Separated 564 655360 5240) :
    x.primeFactors.card < 655360+4 := by
  have hr := h.product_lt est
  have hp : (Nat.primesLE 564).card ≤ 103 := by decide +kernel
  exact h.limit est (B:=282) (by decide) (L:=103) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=5240) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs

theorem Setup.middle (h : Setup m g x y) (est : Estimate) (hs : Separated 564 655360 5240)
    (hs' : Separated 96 36864 1365) : x.primeFactors.card < 36864+4 := by
  have hr := CyclicSmall h.cyc (h.wide est hs)
  have hp : (Nat.primesLE 96).card ≤ 28 := by decide +kernel
  exact h.limit est (B:=48) (by decide) (L:=28) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=1365) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs'

end Sun303516
#print axioms Sun303516.Setup.product_lt
#print axioms Sun303516.Setup.middle
