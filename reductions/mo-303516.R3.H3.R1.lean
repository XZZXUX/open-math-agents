import OMAReductions.R_mo_303516_R3

/-!
MO 303516. The cyclic sieve and separation step. Apache-2.0.

The first implication uses a sieve, a determinant estimate and two
finite separations of smooth numbers. It certifies five rows, and the three remaining
steps certify fourteen rows each. Each row, after subtracting K, must
annihilate the vector of finite dyadic logarithms and reduce to the
corresponding row of the identity modulo three. The size bound makes
these simultaneous conditions substantive. No computed logarithm is
assumed. The entries z are exact integer quotients. The congruences
are stable at all sufficiently high levels of repeated squaring.
-/
namespace OMA.R_mo_303516_R3_H3_R1
open Finset Real

def H1 : Prop :=
  (∀ t : ℕ, 135641 ≤ t → ∀ i : ℕ, 0 ≤ i → i < 42 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^2864
    (∀ j : Fin 47, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 47, a j * z j) ≡ K * (∑ j : Fin 47, z j) [MOD 2^134400]) →
  ∀ x y : ℕ, Odd x → 0 < y → x.Coprime y → y ≤ x → 2^12 ∣ y →
    2^x.primeFactors.card ∣ 2*y →
    (∀ p ∈ x.primeFactors, ∀ q ∈ x.primeFactors, ¬ p ∣ q-1) →
    (∀ B : ℕ, 2*(∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ))+2 ≤ B →
      ∀ i ≤ 2, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i) →
    (∀ (B : ℕ) (L : ℝ), 3 ≤ B → 28 ≤ L →
      2*(∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ))+2 ≤ B →
      ((Nat.primesLE (2*B)).card:ℝ) ≤ L → (4:ℝ)*B ≤ 12*L →
      ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧
        Real.log (2*Real.log (12*(C:ℝ))) < 33*L + L^2/50) →
    x.primeFactors.card < 36868

def H2 : Prop :=
  ∀ t : ℕ, 135641 ≤ t → ∀ i : ℕ, 0 ≤ i → i < 14 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^2864
    (∀ j : Fin 47, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 47, a j * z j) ≡ K * (∑ j : Fin 47, z j) [MOD 2^134400]

def H3 : Prop :=
  ∀ t : ℕ, 135641 ≤ t → ∀ i : ℕ, 14 ≤ i → i < 28 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^2864
    (∀ j : Fin 47, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 47, a j * z j) ≡ K * (∑ j : Fin 47, z j) [MOD 2^134400]

def H4 : Prop :=
  ∀ t : ℕ, 135641 ≤ t → ∀ i : ℕ, 28 ≤ i → i < 42 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^2864
    (∀ j : Fin 47, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 47, a j * z j) ≡ K * (∑ j : Fin 47, z j) [MOD 2^134400]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_303516_R3.H3 := by
  intro reduce a b c
  apply reduce
  intro t ht i hlo hhi
  by_cases h : i < 14
  · exact a t ht i hlo h
  by_cases h' : i < 28
  · exact b t ht i (by omega) h'
  exact c t ht i (by omega) hhi

end OMA.R_mo_303516_R3_H3_R1
