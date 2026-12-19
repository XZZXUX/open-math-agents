import SunProof.Exclude
import SunProof.Wide.Certificate
import SunProof.Middle.Certificate

/-!
# Sun's totient question (MathOverflow 303516)

Both lattice exclusions are kernel-checked theorems. Substituting them
into the obstruction argument also gives the strict quadratic bound.
-/
namespace Sun303516

theorem no_obstruction (m : ℕ) : ¬ Obstruction m :=
  exclude Wide.separation Middle.separation m

theorem strong : ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ n < m*m ∧
    (m+n) ∣ Nat.totient m * Nat.totient n :=
  reduction no_obstruction

theorem main : ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n := by
  intro m hm
  obtain ⟨n,hn,_,hd⟩ := strong m hm
  exact ⟨n,hn,hd⟩

end Sun303516

#print axioms Sun303516.strong
#print axioms Sun303516.main
