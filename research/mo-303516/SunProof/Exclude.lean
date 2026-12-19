import SunProof.High
import SunProof.BakerUse
import SunProof.MaskReady

/-! All non-lattice portions of the proof. -/
namespace Sun303516

theorem exclude (large : Separated 564 655360 5240) (medium : Separated 96 36864 1365)
    (m : ℕ) : ¬ Obstruction m := by
  intro h
  obtain ⟨g,x,y,hs⟩ := h.amplify
  have hk := hs.middle Height.certified large medium
  exact (not_lt.mpr hs.four_le) (Mask.finite_product hs.cyc hk)

theorem product_obstruction {m g x y : ℕ} (h : Setup m g x y) :
    4 ≤ Analytic.D x.primeFactors ∧ Analytic.D x.primeFactors < 140 :=
  ⟨h.four_le,h.product_lt Height.certified⟩

end Sun303516
#print axioms Sun303516.exclude
#print axioms Sun303516.product_obstruction
