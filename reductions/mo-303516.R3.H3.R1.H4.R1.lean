import OMAReductions.R_mo_303516_R3_H3_R1

/-!
MO 303516. Finite dyadic logarithms, rows 45 through 66. Apache-2.0.
The four subintervals are disjoint. They split the simultaneous row
conditions into certificates small enough to verify independently.
-/
namespace OMA.R_mo_303516_R3_H3_R1_H4_R1
open Finset

def H1 : Prop :=
  ∀ t : ℕ, 280377 ≤ t → ∀ i : ℕ, 45 ≤ i → i < 51 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^4162
    (∀ j : Fin 67, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 67, a j * z j) ≡ K * (∑ j : Fin 67, z j) [MOD 2^278528]

def H2 : Prop :=
  ∀ t : ℕ, 280377 ≤ t → ∀ i : ℕ, 51 ≤ i → i < 57 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^4162
    (∀ j : Fin 67, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 67, a j * z j) ≡ K * (∑ j : Fin 67, z j) [MOD 2^278528]

def H3 : Prop :=
  ∀ t : ℕ, 280377 ≤ t → ∀ i : ℕ, 57 ≤ i → i < 62 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^4162
    (∀ j : Fin 67, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 67, a j * z j) ≡ K * (∑ j : Fin 67, z j) [MOD 2^278528]

def H4 : Prop :=
  ∀ t : ℕ, 280377 ≤ t → ∀ i : ℕ, 62 ≤ i → i < 67 → ∃ a : ℕ → ℕ,
    let ps : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337]
    let z := fun j : ℕ => ((ps.getD j 1)^(2^(t+1)) - 1) / 2^(t+3)
    let K : ℕ := 3 * 2^4162
    (∀ j : Fin 67, a j ≤ 2*K ∧ a j % 3 = if i = j.val then 1 else 0) ∧
      (∑ j : Fin 67, a j * z j) ≡ K * (∑ j : Fin 67, z j) [MOD 2^278528]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_303516_R3_H3_R1.H4 := by
  intro a b c d t ht i hlo hhi
  by_cases h : i < 51
  · exact a t ht i hlo h
  by_cases h' : i < 57
  · exact b t ht i (by omega) h'
  by_cases h'' : i < 62
  · exact c t ht i (by omega) h''
  exact d t ht i (by omega) hhi

end OMA.R_mo_303516_R3_H3_R1_H4_R1
