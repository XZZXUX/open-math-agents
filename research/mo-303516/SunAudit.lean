import SunProof.Result
import SunProof.Boundary

/-!
This audit module states the requested proposition independently of any
external statement package. The original challenge type is repeated
literally. No theorem from OMAStatements is imported.
-/

theorem OMA.solution : ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n :=
  Sun303516.main

example : ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ n < m ^ 2 ∧
    (m+n) ∣ Nat.totient m * Nat.totient n := by
  simpa only [sq] using Sun303516.strong

#print OMA.solution
#print axioms AbcResearch.linear_padic_n_log_baker
#print axioms Sun303516.Height.certified
#print axioms Sun303516.Analytic.CyclicSet.product_le
#print axioms Sun303516.Mask.finite_product
#print axioms Sun303516.Checker.enforce
#print axioms Sun303516.Middle.separation
#print axioms Sun303516.Wide.separation
#print axioms Sun303516.no_obstruction
#print axioms Sun303516.strong
#print axioms Sun303516.main
#print axioms Sun303516.classification
#print axioms OMA.solution
