import OMAReductions.R_mo_303516_R3

/-!
MO 303516. Height of a primitive difference. Apache-2.0.

H1 and H2 are explicit bounds for a linear form at the exceptional
primes 2 and 3 and at odd primes at least 5, respectively. The first
uses a descent by an auxiliary prime and the second signed square
roots. H3 is the deduction of the height estimate by summation.
The explicit linear-forms estimate is from Miyamoto-Renya/ABC-RESEARCH,
https://github.com/Miyamoto-Renya/ABC-RESEARCH (Apache-2.0). We use
the port to Lean 4.33.1 and separate the two prime regimes. Source
notes and change record are in the full proof project at
https://github.com/XZZXUX/open-math-agents/tree/760de54ac53da71765d6819c3d6e90b3cf158e86/research/mo-303516/AbcResearch
-/
namespace OMA.R_mo_303516_R3_H2_R1

def H1 : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime → (p = 2 ∨ p = 3) →
    ∀ {q : Fin n → ℕ}, Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let Ω := ∏ i : Fin n, Real.log (q i : ℝ)
    let w := Real.log ((2 * B : ℝ) + 2) + Real.log (Ω + 2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i : ℤ)^u i) - ∏ i, (q i : ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54 + 24*n) * p * Ω * (w + n * Real.log (n*w+2))^(5+n)

def H2 : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime → 5 ≤ p →
    ∀ {q : Fin n → ℕ}, Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let Ω := ∏ i : Fin n, Real.log (q i : ℝ)
    let w := Real.log ((2 * B : ℝ) + 2) + Real.log (Ω + 2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i : ℤ)^u i) - ∏ i, (q i : ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54 + 24*n) * p * Ω * (w + n * Real.log (n*w+2))^(5+n)

def H3 : Prop :=
  (∀ {n : ℕ}, 2 ≤ n → ∀ {p : ℕ}, p.Prime →
    ∀ {q : Fin n → ℕ}, Function.Injective q → (∀ i, (q i).Prime) → (∀ i, ¬ p ∣ q i) →
    ∀ {u v : Fin n → ℕ} {B : ℕ}, 2 ≤ B → (∀ i, u i ≤ B) → (∀ i, v i ≤ B) →
    (∏ i, q i ^ u i) ≠ (∏ i, q i ^ v i) →
    let Ω := ∏ i : Fin n, Real.log (q i : ℝ)
    let w := Real.log ((2 * B : ℝ) + 2) + Real.log (Ω + 2) +
      Real.log ((p:ℝ)+2) + Real.log ((n:ℝ)+2) + 4
    (padicValInt p ((∏ i, (q i : ℤ)^u i) - ∏ i, (q i : ℤ)^v i) : ℝ) ≤
      (2:ℝ)^(54 + 24*n) * p * Ω * (w + n * Real.log (n*w+2))^(5+n)) →
  ∀ (L : ℝ) (N a b C : ℕ), 28 ≤ L → 5 ≤ N →
    ((Nat.primesLE N).card:ℝ) ≤ L → (N:ℝ) ≤ 12*L →
    0 < a → 0 < b → 0 < C → a-b = C → a.Coprime b → a ≤ 12*C → b ≤ 12*C →
    a.primeFactors ⊆ Nat.primesLE N → b.primeFactors ⊆ Nat.primesLE N →
    (∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) →
    Real.log (2*Real.log (12*(C:ℝ))) < 33*L + L^2/50

theorem main : H1 → H2 → H3 → OMA.R_mo_303516_R3.H2 := by
  intro small large height
  apply height
  intro n hn p hp q hi hq hd u v B hb hu hv he
  by_cases h : 5 ≤ p
  · exact @large n hn p hp h q hi hq hd u v B hb hu hv he
  · have hm := hp.two_le
    have h4 : p ≠ 4 := fun e => by subst p; exact absurd hp (by decide)
    exact @small n hn p hp (by omega) q hi hq hd u v B hb hu hv he

end OMA.R_mo_303516_R3_H2_R1
