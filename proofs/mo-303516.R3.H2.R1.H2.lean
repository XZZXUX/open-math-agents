import OMAReductions.R_mo_303516_R3_H2_R1

/-!
MO 303516, explicit p-adic bound for 5 ≤ p. Apache-2.0.
The explicit linear-forms estimate is from Miyamoto-Renya/ABC-RESEARCH,
https://github.com/Miyamoto-Renya/ABC-RESEARCH (Apache-2.0). We use
the port to Lean 4.33.1 and separate the two prime regimes. Source
notes and change record are in the full proof project at
https://github.com/XZZXUX/open-math-agents/tree/760de54ac53da71765d6819c3d6e90b3cf158e86/research/mo-303516/AbcResearch
This file contains only the dependencies of this prime regime,
with supporting lemmas regrouped and the final dispatch specialized.
-/

-- AbcResearch.Core.BesicovitchAndHermite
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset

theorem siegel_lemma_int {E N : ℕ} (A : Fin E → Fin N → ℤ) {M : ℕ}
    (hE : 1 ≤ E) (hEN : 2 * E ≤ N) (hM : 1 ≤ M)
    (hA : ∀ i j, |A i j| ≤ (M : ℤ)) :
    ∃ p : Fin N → ℤ, (∃ j, p j ≠ 0) ∧ (∀ j, |p j| ≤ (2 * N * M : ℤ)) ∧
      (∀ i, ∑ j : Fin N, A i j * p j = 0) := by
  have hN_pos : 1 ≤ N := by omega
  set H : ℕ := 2 * N * M
  have hH_pos : 1 ≤ H := by
    have : 1 ≤ N * M := Nat.mul_pos hN_pos hM
    dsimp [H]; nlinarith
  set Bsum : ℕ := N * H * M

  have hsum_bound : ∀ (x : Fin N → Fin (H + 1)) (i : Fin E),
      |∑ j : Fin N, A i j * ((x j).val : ℤ)| ≤ (Bsum : ℤ) := by
    intro x i
    calc
      |∑ j : Fin N, A i j * ((x j).val : ℤ)|
          ≤ ∑ j : Fin N, |A i j * ((x j).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin N, ((M : ℤ) * (H : ℤ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (x j).val)]
          have hx_le : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
          exact mul_le_mul (hA i j) hx_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℤ) * ((M : ℤ) * (H : ℤ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (Bsum : ℤ) := by dsimp [Bsum]; push_cast; ring
  let Φ : (Fin N → Fin (H + 1)) → (Fin E → Fin (2 * Bsum + 1)) := fun x i =>
    ⟨((∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ)).toNat, by
      have hb := hsum_bound x i
      have hlo : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
        linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      have hhi : (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) ≤ (2 * Bsum : ℤ) := by
        linarith [le_abs_self (∑ j : Fin N, A i j * ((x j).val : ℤ))]
      omega⟩
  have hcard_lt : Fintype.card (Fin E → Fin (2 * Bsum + 1)) <
      Fintype.card (Fin N → Fin (H + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have hbase : 2 * Bsum + 1 < (H + 1) ^ 2 := by
      have heq : 2 * Bsum = H * H := by dsimp [Bsum, H]; ring
      nlinarith only [heq, hH_pos]
    calc
      (2 * Bsum + 1) ^ E < ((H + 1) ^ 2) ^ E := Nat.pow_lt_pow_left hbase (by omega)
      _ = (H + 1) ^ (2 * E) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ N := Nat.pow_le_pow_right (by omega) hEN
  rcases Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt with ⟨x, y, hxy_ne, hΦ_eq⟩
  refine ⟨fun j => ((x j).val : ℤ) - ((y j).val : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hxy_ne
    funext j
    have hj := hall j
    exact Fin.ext (by omega)
  · intro j
    have hx : ((x j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (x j).isLt
    have hy : ((y j).val : ℤ) ≤ (H : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (y j).isLt
    have hH_eq : (H : ℤ) = (2 * N * M : ℤ) := by dsimp [H]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (x j).val, Nat.cast_nonneg (α := ℤ) (y j).val]
  · intro i
    have hi : (Φ x i).val = (Φ y i).val := congrArg (fun f => (f i).val) hΦ_eq
    dsimp only [Φ] at hi
    have hbx := hsum_bound x i
    have hby := hsum_bound y i
    have hnnx : 0 ≤ (∑ j : Fin N, A i j * ((x j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((x j).val : ℤ))]
    have hnny : 0 ≤ (∑ j : Fin N, A i j * ((y j).val : ℤ)) + (Bsum : ℤ) := by
      linarith [neg_abs_le (∑ j : Fin N, A i j * ((y j).val : ℤ))]
    have hsum_eq : ∑ j : Fin N, A i j * ((x j).val : ℤ) =
        ∑ j : Fin N, A i j * ((y j).val : ℤ) := by omega
    calc
      ∑ j : Fin N, A i j * (((x j).val : ℤ) - ((y j).val : ℤ))
          = (∑ j : Fin N, A i j * ((x j).val : ℤ)) -
            (∑ j : Fin N, A i j * ((y j).val : ℤ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := sub_eq_zero.mpr hsum_eq

section Besicovitch

end Besicovitch

section Hermite

end Hermite

end AbcResearch
end

-- AbcResearch.Baker.PadicNLogBaker
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Polynomial Matrix

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa using map_sum (Polynomial.lcoeff ℚ n) f s

lemma sun_pow_padicValNat_dvd (p a : ℕ) [Fact p.Prime] :
    p ^ padicValNat p a ∣ a := (padicValNat_dvd_iff _ _).mpr (.inr le_rfl)

lemma sun_natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs :=
  map_prod (show ℤ →* ℕ from ⟨⟨Int.natAbs,rfl⟩,Int.natAbs_mul⟩) f s

private lemma mult_eq_zero_of_not_dvd {p a : ℕ} [Fact p.Prime] (h : ¬ p ∣ a) :
    padicValNat p a = 0 := by
  by_contra hne
  exact h (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hne))

def ValGe (p : ℕ) (k : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ k ≤ padicValRat p x

lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {x : ℚ} (h : k₁ ≤ k₂) (hx : ValGe p k₂ x) :
    ValGe p k₁ x := by
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr (le_trans h hx)

lemma valGe_neg {p : ℕ} {k : ℤ} {x : ℚ} (hx : ValGe p k x) : ValGe p k (-x) := by
  rcases hx with rfl | hx
  · exact Or.inl (by simp)
  · by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · right; rwa [padicValRat.neg]

lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x + y) := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  · rcases hx with rfl | hx
    · simpa using hy
    · rcases hy with rfl | hy
      · rw [add_zero]; exact Or.inr hx
      · right
        have hmin : min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
          padicValRat.min_le_padicValRat_add hxy
        exact le_trans (le_min hx hy) hmin

lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {x y : ℚ}
    (hx : ValGe p k x) (hy : ValGe p k y) : ValGe p k (x - y) := by
  rw [sub_eq_add_neg]; exact valGe_add hx (valGe_neg hy)

lemma valGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {k : ℤ}
    (hf : ∀ i ∈ s, ValGe p k (f i)) : ValGe p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact valGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {x y : ℚ}
    (hx : ValGe p k₁ x) (hy : ValGe p k₂ y) : ValGe p (k₁ + k₂) (x * y) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  by_cases h1 : y = 0
  · subst h1; simp [valGe_zero]
  rcases hx with rfl | hx
  · exact absurd rfl h0
  rcases hy with rfl | hy
  · exact absurd rfl h1
  right
  rw [padicValRat.mul h0 h1]
  omega

lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} (hx : ValGe p k x) :
    ∀ m : ℕ, ValGe p ((m : ℤ) * k) (x ^ m)
  | 0 => by
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    right; simp [padicValRat.one]
  | m + 1 => by
    rw [pow_succ, show ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k by push_cast; ring]
    exact valGe_mul (valGe_pow hx m) hx

lemma valGe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, ValGe p (g i) (f i)) :
    ValGe p (∑ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; right; simp [padicValRat.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact valGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma valGe_int_zero {p : ℕ} [Fact p.Prime] (a : ℤ) : ValGe p 0 (a : ℚ) := by
  by_cases h0 : a = 0
  · subst h0; simp [valGe_zero]
  · right
    rw [padicValRat.of_int]
    exact Nat.cast_nonneg _

lemma valGe_nat_zero {p : ℕ} [Fact p.Prime] (n : ℕ) : ValGe p 0 (n : ℚ) := by
  simpa using valGe_int_zero (p := p) (n : ℤ)

lemma valGe_int_of_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ} (h : (p : ℤ) ^ k ∣ a) :
    ValGe p (k : ℤ) (a : ℚ) := by
  rcases h with ⟨c, rfl⟩
  push_cast
  have hp : ValGe p 1 (p : ℚ) := by
    right; rw [padicValRat.self (Fact.out : p.Prime).one_lt]
  have hpk := valGe_pow hp k
  simp only [mul_one] at hpk
  have hc := valGe_int_zero (p := p) c
  simpa using valGe_mul hpk hc

lemma dvd_int_of_valGe {p : ℕ} [Fact p.Prime] {a : ℤ} {k : ℕ}
    (h : ValGe p (k : ℤ) (a : ℚ)) : (p : ℤ) ^ k ∣ a := by
  by_cases ha : a = 0
  · subst ha; exact dvd_zero _
  · rcases h with h0 | hle
    · exact absurd (Int.cast_eq_zero.mp h0) ha
    · rw [padicValRat.of_int] at hle
      have hnat : k ≤ padicValInt p a := by exact_mod_cast hle
      exact (padicValInt_dvd_iff k a).mpr (Or.inr hnat)

lemma valGe_div_nat {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℕ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (padicValNat p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_nat]
      omega

lemma valGe_div_int {p : ℕ} [Fact p.Prime] {x : ℚ} {k : ℤ} {m : ℤ}
    (hm : m ≠ 0) (hx : ValGe p k x) :
    ValGe p (k - (padicValInt p m : ℤ)) (x / (m : ℚ)) := by
  by_cases h0 : x = 0
  · subst h0; simp [valGe_zero]
  · rcases hx with rfl | hx
    · exact absurd rfl h0
    · right
      have hm_q : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
      rw [padicValRat.div h0 hm_q, padicValRat.of_int]
      omega

lemma valGe_inv_of_not_dvd_int {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) : ValGe p 0 ((m : ℚ)⁻¹) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hv0 : padicValInt p m = 0 := by
    rw [padicValInt]
    apply mult_eq_zero_of_not_dvd
    intro hd
    exact hm (Int.dvd_natAbs.mp (by exact_mod_cast hd))
  have h1 := valGe_div_int (p := p) hm0 (valGe_nat_zero (p := p) 1)
  simp only [hv0, Nat.cast_zero, sub_zero, Nat.cast_one, one_div] at h1
  exact h1

def truncExp (S : ℕ) (a : ℚ) : ℚ :=
  ∑ k ∈ Finset.range S, a ^ k / (k.factorial : ℚ)

def truncLog (S : ℕ) (γ : ℚ) : ℚ :=
  ∑ k ∈ Finset.Ico 1 S, ((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)

def PolyValGe (p : ℕ) (k : ℤ) (P : ℚ[X]) : Prop :=
  ∀ n : ℕ, ValGe p k (P.coeff n)

lemma polyValGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k P) (hQ : PolyValGe p k Q) : PolyValGe p k (P - Q) := fun n => by
  rw [coeff_sub]; exact valGe_sub (hP n) (hQ n)

lemma polyValGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {P Q : ℚ[X]}
    (hP : PolyValGe p k₁ P) (hQ : PolyValGe p k₂ Q) : PolyValGe p (k₁ + k₂) (P * Q) := fun n => by
  rw [coeff_mul]
  exact valGe_sum fun ab _ => valGe_mul (hP ab.1) (hQ ab.2)

lemma polyValGe_pow_zero {p : ℕ} [Fact p.Prime] {P : ℚ[X]} (hP : PolyValGe p 0 P) :
    ∀ m : ℕ, PolyValGe p 0 (P ^ m)
  | 0 => fun n => by
    rw [pow_zero, coeff_one]
    split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | m + 1 => by
    rw [pow_succ]
    simpa using polyValGe_mul (polyValGe_pow_zero hP m) hP

lemma polyValGe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]} {k : ℤ}
    (hf : ∀ i ∈ s, PolyValGe p k (f i)) : PolyValGe p k (∑ i ∈ s, f i) := fun n => by
  rw [finset_sum_coeff]; exact valGe_sum fun i hi => hf i hi n

lemma polyValGe_prod_zero {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι} {f : ι → ℚ[X]}
    (hf : ∀ i ∈ s, PolyValGe p 0 (f i)) : PolyValGe p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; intro n; rw [coeff_one]; split_ifs
    · exact valGe_nat_zero 1
    · exact valGe_zero _ _
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa using polyValGe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end AbcResearch
end

-- AbcResearch.Core.CoprimeRootBesicovitch
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset Matrix Polynomial

abbrev RadIdx (n ℓ : ℕ) := Fin n → Fin ℓ

def radSub {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) : RadIdx n ℓ :=
  fun i => ⟨if (γ i).val ≤ (δ i).val then (δ i).val - (γ i).val else (δ i).val + ℓ - (γ i).val, by
    split_ifs with h
    · have := (δ i).isLt; omega
    · have := (δ i).isLt; have := (γ i).isLt; omega⟩

def radAdd {n ℓ : ℕ} (hℓ : 0 < ℓ) (ε γ : RadIdx n ℓ) : RadIdx n ℓ :=
  fun i => ⟨((ε i).val + (γ i).val) % ℓ, Nat.mod_lt _ hℓ⟩

def radCarry {n ℓ : ℕ} (δ γ : RadIdx n ℓ) (i : Fin n) : ℕ :=
  if (δ i).val < (γ i).val then 1 else 0

lemma radSub_add_eq {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) (i : Fin n) :
    (radSub hℓ δ γ i).val + (γ i).val = (δ i).val + ℓ * radCarry δ γ i := by
  dsimp only [radSub, radCarry]
  split_ifs <;> omega

lemma radAdd_radSub {n ℓ : ℕ} (hℓ : 0 < ℓ) (δ γ : RadIdx n ℓ) :
    radAdd hℓ (radSub hℓ δ γ) γ = δ := by
  funext i; apply Fin.ext
  have h := radSub_add_eq hℓ δ γ i
  dsimp only [radAdd]; rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (δ i).isLt]

lemma radSub_radAdd {n ℓ : ℕ} (hℓ : 0 < ℓ) (ε γ : RadIdx n ℓ) :
    radSub hℓ (radAdd hℓ ε γ) γ = ε := by
  funext i; apply Fin.ext
  have hε := (ε i).isLt; have hγ := (γ i).isLt
  change (if (γ i).val ≤ ((ε i).val + (γ i).val) % ℓ
    then ((ε i).val + (γ i).val) % ℓ - (γ i).val
    else ((ε i).val + (γ i).val) % ℓ + ℓ - (γ i).val) = (ε i).val
  by_cases hlt : (ε i).val + (γ i).val < ℓ
  · have hmod : ((ε i).val + (γ i).val) % ℓ = (ε i).val + (γ i).val := Nat.mod_eq_of_lt hlt
    rw [hmod, if_pos (by omega)]; omega
  · have hmod : ((ε i).val + (γ i).val) % ℓ = (ε i).val + (γ i).val - ℓ := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, if_neg (by omega)]; omega

def radMat {n ℓ : ℕ} (hℓ : 0 < ℓ) (q : Fin n → ℕ) (c : RadIdx n ℓ → ℤ) :
    Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℤ :=
  fun δ γ => c (radSub hℓ δ γ) * ∏ i : Fin n, (q i : ℤ) ^ (radCarry δ γ i)

noncomputable def radZeta (ℓ : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (ℓ : ℂ))

noncomputable def radEigenval {n ℓ : ℕ} (q : Fin n → ℕ) (c : RadIdx n ℓ → ℤ)
    (a : RadIdx n ℓ) : ℂ :=
  ∑ ε : RadIdx n ℓ, (c ε : ℂ) *
    ∏ i : Fin n, (radZeta ℓ ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val

theorem radMat_det_eq_prod_complex {n ℓ : ℕ} (hℓ : 0 < ℓ)
    {q : Fin n → ℕ} (hq_pos : ∀ i, 0 < q i) (c : RadIdx n ℓ → ℤ) :
    ((radMat hℓ q c).det : ℂ) = ∏ a : RadIdx n ℓ, radEigenval q c a := by
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ (by omega)
  have hζ_pow : radZeta ℓ ^ ℓ = 1 := hζ.pow_eq_one
  have hζ_ne : radZeta ℓ ≠ 0 := hζ.ne_zero (by omega)
  let root_r : Fin n → ℝ := fun i => (q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))
  have hroot_pos : ∀ i, 0 < root_r i := fun i =>
    Real.rpow_pos_of_pos (by exact_mod_cast hq_pos i) _
  have hroot_pow : ∀ i, (root_r i : ℂ) ^ ℓ = (q i : ℂ) := fun i => by
    have hr : root_r i ^ ℓ = (q i : ℝ) := by
      dsimp only [root_r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hq_pos i).le)]
      have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hℓne, Real.rpow_one]
    exact_mod_cast hr

  let V : Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℂ :=
    fun a δ => ∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val
  let W : Matrix (RadIdx n ℓ) (RadIdx n ℓ) ℂ :=
    fun δ b => ((ℓ : ℂ) ^ n)⁻¹ *
      ∏ i : Fin n, ((radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val

  have hVW : V * W = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum_prod : ∑ δ : RadIdx n ℓ, V a δ * W δ b =
        ((ℓ : ℂ) ^ n)⁻¹ *
          ∏ i : Fin n, ∑ k : Fin ℓ, (radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹) ^ k.val := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => ?_
      dsimp only [V, W]
      have hrew : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
          (((ℓ : ℂ) ^ n)⁻¹ * ∏ i : Fin n, ((radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val) =
          ((ℓ : ℂ) ^ n)⁻¹ * ∏ i : Fin n,
            ((radZeta ℓ ^ (a i).val * (root_r i : ℂ)) * (radZeta ℓ ^ (b i).val * (root_r i : ℂ))⁻¹) ^ (δ i).val := by
        rw [← mul_assoc, mul_comm _ (((ℓ : ℂ) ^ n)⁻¹), mul_assoc, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => (mul_pow _ _ _).symm
      rw [hrew]; congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hri_ne : (root_r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hroot_pos i).ne'
      have hzb_ne : radZeta ℓ ^ (b i).val ≠ 0 := pow_ne_zero _ hζ_ne
      congr 1
      rw [mul_inv]; field_simp [hri_ne, hzb_ne]
    rw [hsum_prod]
    have h1d : ∀ i : Fin n,
        ∑ k : Fin ℓ, (radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹) ^ k.val =
        if a i = b i then (ℓ : ℂ) else 0 := fun i => by
      by_cases hab : a i = b i
      · rw [if_pos hab, hab, mul_inv_cancel₀ (pow_ne_zero _ hζ_ne)]
        simp
      · rw [if_neg hab]
        set z : ℂ := radZeta ℓ ^ (a i).val * (radZeta ℓ ^ (b i).val)⁻¹
        have hz_ne1 : z ≠ 1 := by
          intro h1
          have heq : radZeta ℓ ^ (a i).val = radZeta ℓ ^ (b i).val := by
            have := mul_inv_eq_one₀ (pow_ne_zero _ hζ_ne) |>.mp h1
            exact this
          exact hab (Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr (a i).isLt)
            (Finset.mem_range.mpr (b i).isLt) heq))
        have hz_pow : z ^ ℓ = 1 := by
          dsimp only [z]
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm _ ℓ, mul_comm _ ℓ, pow_mul, pow_mul, hζ_pow, one_pow, one_pow, inv_one, mul_one]
        have hgeom : (∑ k : Fin ℓ, z ^ k.val) * (z - 1) = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), geom_sum_mul, hz_pow, sub_self]
        exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)
    simp_rw [h1d]
    by_cases hab : a = b
    · rw [if_pos hab, hab]
      simp only [ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
    · rw [if_neg hab]
      have ⟨i₀, hi₀⟩ : ∃ i, a i ≠ b i := Function.ne_iff.mp hab
      have hprod0 : (∏ i : Fin n, if a i = b i then (ℓ : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
      rw [hprod0, mul_zero]
  have hdetV_ne : V.det ≠ 0 := by
    intro h0
    have h1 : (V * W).det = 1 := by rw [hVW, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1

  have hdiag : V * (radMat hℓ q c).map (Int.cast : ℤ → ℂ) =
      Matrix.diagonal (radEigenval q c) * V := by
    ext a γ
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    dsimp only [radEigenval]
    rw [Finset.sum_mul]
    refine Finset.sum_equiv
      { toFun := fun δ => radSub hℓ δ γ
        invFun := fun ε => radAdd hℓ ε γ
        left_inv := fun δ => radAdd_radSub hℓ δ γ
        right_inv := fun ε => radSub_radAdd hℓ ε γ }
      (fun _ => by simp) (fun δ _ => ?_)
    dsimp only [V, radMat, Matrix.map_apply]
    push_cast
    have hprod_eq : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
        (∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i) =
        (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (radSub hℓ δ γ i).val) *
        (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (γ i).val) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, radSub_add_eq hℓ δ γ i, pow_add, pow_mul]
      congr 1
      have hbase : (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ ℓ = (q i : ℂ) := by
        rw [mul_pow, ← pow_mul, mul_comm (a i).val ℓ, pow_mul, hζ_pow, one_pow, one_mul, hroot_pow i]
      rw [hbase]
    dsimp only [Equiv.coe_fn_mk]
    calc (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
            ((c (radSub hℓ δ γ) : ℂ) * ∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i)
        = (c (radSub hℓ δ γ) : ℂ) *
            ((∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (δ i).val) *
             (∏ i : Fin n, (q i : ℂ) ^ radCarry δ γ i)) := by ring
      _ = (c (radSub hℓ δ γ) : ℂ) *
            ((∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (radSub hℓ δ γ i).val) *
             (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (root_r i : ℂ)) ^ (γ i).val)) := by rw [hprod_eq]
      _ = _ := by ring

  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ a, radEigenval q c a)] at hdet_eq
  have hmap : ((radMat hℓ q c).map (Int.cast : ℤ → ℂ)).det = ((radMat hℓ q c).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) (radMat hℓ q c)).symm
  rw [hmap] at hdet_eq
  exact mul_left_cancel₀ hdetV_ne hdet_eq

private lemma finset_sum_coeff' {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private noncomputable def evalZeta (ℓ : ℕ) (P : Fin (ℓ - 1) → ℚ) : ℂ :=
  ∑ j : Fin (ℓ - 1), (P j : ℂ) * radZeta ℓ ^ j.val

private lemma evalZeta_eq_zero_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (P : Fin (ℓ - 1) → ℚ) :
    evalZeta ℓ P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    let f : ℚ[X] := ∑ j : Fin (ℓ - 1), Polynomial.C (P j) * Polynomial.X ^ j.val
    have hdeg_f : f.natDegree < ℓ - 1 ∨ f = 0 := by
      by_cases hf0 : f = 0
      · exact Or.inr hf0
      · left
        have hle : ∀ k ≥ ℓ - 1, f.coeff k = 0 := fun k hk => by
          dsimp only [f]
          rw [finset_sum_coeff']
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : k ≠ j.val := by have := j.isLt; omega
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
        by_contra hge
        have hlc := hle f.natDegree (by omega)
        exact hf0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
    have haeval_f : Polynomial.aeval (radZeta ℓ) f = 0 := by
      dsimp only [f]
      rw [map_sum]
      have heq : ∑ j : Fin (ℓ - 1), Polynomial.aeval (radZeta ℓ) (Polynomial.C (P j) * Polynomial.X ^ j.val) =
          evalZeta ℓ P := by
        dsimp only [evalZeta]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [heq]; exact h0
    have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
    have hΦ_irr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hℓ.pos
    have hΦ_deg : (Polynomial.cyclotomic ℓ ℚ).natDegree = ℓ - 1 := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
    have hΦ_eval : Polynomial.aeval (radZeta ℓ) (Polynomial.cyclotomic ℓ ℚ) = 0 := by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      rw [Polynomial.cyclotomic_prime ℚ ℓ, map_sum]
      have hgeom : (∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hne1 : radZeta ℓ ≠ 1 := hζ.ne_one hℓ.one_lt
      have hsum0 : ∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)
      simpa using hsum0

    have hf0 : f = 0 := by
      by_contra hne
      have hnotdvd : ¬ Polynomial.cyclotomic ℓ ℚ ∣ f := fun hdvd => by
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        rw [hΦ_deg] at hle
        rcases hdeg_f with hlt | h0'
        · omega
        · exact hne h0'
      have hcop : IsCoprime (Polynomial.cyclotomic ℓ ℚ) f :=
        (hΦ_irr.coprime_iff_not_dvd).mpr hnotdvd
      rcases hcop with ⟨u, v, huv⟩
      have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) huv
      rw [map_add, map_mul, map_mul, map_one, hΦ_eval, haeval_f, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    funext j
    have hc := congrArg (fun p : ℚ[X] => p.coeff j.val) hf0
    dsimp only [f] at hc
    rw [finset_sum_coeff', Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro h; rw [h]; dsimp only [evalZeta]; simp

private lemma rat_norm_zeta_pow_eq {ℓ : ℕ} (hℓ : ℓ.Prime)
    {P : Fin (ℓ - 1) → ℚ} {r : ℚ} (hr : (evalZeta ℓ P) ^ ℓ = (r : ℂ)) :
    ∃ u : ℚ, u ^ ℓ = r ^ (ℓ - 1) := by
  let f : ℚ[X] := ∑ j : Fin (ℓ - 1), Polynomial.C (P j) * Polynomial.X ^ j.val
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hΦ_dvd : Polynomial.cyclotomic ℓ ℚ ∣ (f ^ ℓ - Polynomial.C r) := by
    have hΦ_irr : Irreducible (Polynomial.cyclotomic ℓ ℚ) :=
      Polynomial.cyclotomic.irreducible_rat hℓ.pos
    by_contra hndvd
    rcases (hΦ_irr.coprime_iff_not_dvd).mpr hndvd with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.aeval (radZeta ℓ)) huv
    have hΦ_eval : Polynomial.aeval (radZeta ℓ) (Polynomial.cyclotomic ℓ ℚ) = 0 := by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      rw [Polynomial.cyclotomic_prime ℚ ℓ, map_sum]
      have hgeom : (∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hsum0 : ∑ i ∈ Finset.range ℓ, (radZeta ℓ) ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
      simpa using hsum0
    have hf_eval : Polynomial.aeval (radZeta ℓ) f = evalZeta ℓ P := by
      dsimp only [f, evalZeta]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [map_add, map_mul, map_mul, map_one, hΦ_eval, mul_zero, zero_add,
        map_sub, map_pow, hf_eval, Polynomial.aeval_C, hr] at h1
    simp only [eq_ratCast, sub_self, mul_zero] at h1
    exact zero_ne_one h1
  let Φ : ℚ[X] := Polynomial.cyclotomic ℓ ℚ
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic ℓ ℚ
  have hΦ_deg : Φ.natDegree = ℓ - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hℓ]
  let pb := AdjoinRoot.powerBasis' hΦ_monic
  let α : AdjoinRoot Φ := AdjoinRoot.mk Φ f
  have hα_pow : α ^ ℓ = algebraMap ℚ (AdjoinRoot Φ) r := by
    dsimp only [α]
    rw [← map_pow, ← sub_eq_zero]
    have : AdjoinRoot.mk Φ (f ^ ℓ) - algebraMap ℚ (AdjoinRoot Φ) r =
        AdjoinRoot.mk Φ (f ^ ℓ - Polynomial.C r) := by
      rw [map_sub]; rfl
    rw [this, AdjoinRoot.mk_eq_zero]
    exact hΦ_dvd
  let toMat := LinearMap.toMatrixAlgEquiv pb.basis
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℚ := toMat (Algebra.lmul ℚ (AdjoinRoot Φ) α)
  refine ⟨M.det, ?_⟩
  have hM_pow : M ^ ℓ = toMat (Algebra.lmul ℚ (AdjoinRoot Φ) (α ^ ℓ)) := by
    dsimp only [M]
    rw [← map_pow toMat (Algebra.lmul ℚ (AdjoinRoot Φ) α) ℓ]
    congr 1
    exact (map_pow (Algebra.lmul ℚ (AdjoinRoot Φ)) α ℓ).symm
  have hM_r : toMat (Algebra.lmul ℚ (AdjoinRoot Φ) (algebraMap ℚ (AdjoinRoot Φ) r)) =
      r • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) := by
    have hlmul_r : Algebra.lmul ℚ (AdjoinRoot Φ) (algebraMap ℚ (AdjoinRoot Φ) r) =
        r • (1 : Module.End ℚ (AdjoinRoot Φ)) := by
      ext x
      change algebraMap ℚ (AdjoinRoot Φ) r * x = r • x
      exact (Algebra.smul_def r x).symm
    rw [hlmul_r, map_smul, map_one]
  calc M.det ^ ℓ = (M ^ ℓ).det := (Matrix.det_pow M ℓ).symm
    _ = (r • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ)).det := by rw [hM_pow, hα_pow, hM_r]
    _ = r ^ pb.dim := by simp [Matrix.det_smul]
    _ = r ^ (ℓ - 1) := by
        have hdim : pb.dim = ℓ - 1 := by
          dsimp only [pb]; rw [AdjoinRoot.powerBasis'_dim, hΦ_deg]
        rw [hdim]

private lemma evalZeta_mul {ℓ : ℕ} (hℓ : ℓ.Prime) (P Q : Fin (ℓ - 1) → ℚ) :
    ∃ R : Fin (ℓ - 1) → ℚ, evalZeta ℓ P * evalZeta ℓ Q = evalZeta ℓ R := by
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R := fun k => by
    have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
      have hdiv := Nat.div_add_mod k ℓ
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hmod]
    by_cases hlt : k % ℓ < ℓ - 1
    · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_⟩
      dsimp only [evalZeta]
      rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
      · simp
      · intro j _ hne
        have : j.val ≠ k % ℓ := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have heq : k % ℓ = ℓ - 1 := by omega
      rw [heq]
      refine ⟨fun _ => -1, ?_⟩
      dsimp only [evalZeta]
      have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
        rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
      have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
      have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
          (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
        have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
        rwa [Nat.sub_add_cancel hℓ.pos] at h
      rw [hsplit] at hsum0
      have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
          -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
        rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hfin]
      exact eq_neg_of_add_eq_zero_right hsum0
  have hsum_rep : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ),
      (∀ i ∈ s, ∃ R : Fin (ℓ - 1) → ℚ, f i = evalZeta ℓ R) →
      ∃ R : Fin (ℓ - 1) → ℚ, ∑ i ∈ s, f i = evalZeta ℓ R := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty => intro _ _; exact ⟨0, by dsimp [evalZeta]; simp⟩
    | insert a s has ih =>
      intro f hf
      obtain ⟨Ra, hRa⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨Rs, hRs⟩ := ih f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨Ra + Rs, ?_⟩
      rw [Finset.sum_insert has, hRa, hRs]
      dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp [add_mul]
  have hmul_eq : evalZeta ℓ P * evalZeta ℓ Q =
      ∑ j : Fin (ℓ - 1), ∑ k : Fin (ℓ - 1),
        (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val) := by
    dsimp only [evalZeta]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [hmul_eq]
  refine hsum_rep (Finset.univ : Finset (Fin (ℓ - 1)))
    (fun j : Fin (ℓ - 1) => ∑ k : Fin (ℓ - 1), (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val)) ?_
  intro j _
  refine hsum_rep (Finset.univ : Finset (Fin (ℓ - 1)))
    (fun k : Fin (ℓ - 1) => (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val)) ?_
  intro k _
  obtain ⟨Rjk, hRjk⟩ := hpow_rep (j.val + k.val)
  refine ⟨fun t => P j * Q k * Rjk t, ?_⟩
  have hrew : (P j : ℂ) * radZeta ℓ ^ j.val * ((Q k : ℂ) * radZeta ℓ ^ k.val) =
      ((P j * Q k : ℚ) : ℂ) * radZeta ℓ ^ (j.val + k.val) := by
    rw [pow_add]; push_cast; ring
  rw [hrew, hRjk]; dsimp only [evalZeta]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by push_cast; ring

private lemma sum_radIdx_succ {n ℓ : ℕ} (f : RadIdx (n + 1) ℓ → ℂ) :
    ∑ ε : RadIdx (n + 1) ℓ, f ε =
      ∑ k : Fin ℓ, ∑ ε' : RadIdx n ℓ, f (Fin.snoc ε' k) := by
  let e : (RadIdx n ℓ × Fin ℓ) ≃ RadIdx (n + 1) ℓ :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun ε => (fun i => ε i.castSucc, ε (Fin.last n))
      left_inv := fun ⟨ε', k⟩ => Prod.ext (funext fun i => by simp) (by simp)
      right_inv := fun ε => by
        funext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Fin.snoc_last _ _
        · exact Fin.snoc_castSucc _ _ j }
  rw [← Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type_right _

set_option maxHeartbeats 1600000 in

theorem besicovitch_zeta_linear_indep {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ {n : ℕ} {q : Fin n → ℕ}, Function.Injective q → (∀ i, (q i).Prime) →
    ∀ (P : RadIdx n ℓ → Fin (ℓ - 1) → ℚ),
      (∑ ε : RadIdx n ℓ, evalZeta ℓ (P ε) *
        ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val) = 0 →
      ∀ ε, P ε = 0 := by
  intro n
  induction n with
  | zero =>
    intro q _ _ P hsum ε
    have hε0 : ε = Fin.elim0 := funext fun i => i.elim0
    have h0 : evalZeta ℓ (P ε) = 0 := by
      have : (Finset.univ : Finset (RadIdx 0 ℓ)) = {ε} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [this, Finset.sum_singleton] at hsum
      simpa using hsum
    exact (evalZeta_eq_zero_iff hℓ (P ε)).mp h0
  | succ n ih =>
    intro q hinj hprime P hsum
    let q' : Fin n → ℕ := fun i => q i.castSucc
    have hinj' : Function.Injective q' := fun i₁ i₂ h =>
      Fin.castSucc_injective n (hinj h)
    have hprime' : ∀ i : Fin n, (q' i).Prime := fun i => hprime i.castSucc
    have hqn_prime : (q (Fin.last n)).Prime := hprime (Fin.last n)
    have hqn_ne : ∀ i : Fin n, q' i ≠ q (Fin.last n) := fun i h =>
      (Fin.castSucc_lt_last i).ne (hinj h)
    let w_n : ℂ := (((q (Fin.last n) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)
    have hwn_pow : w_n ^ ℓ = (q (Fin.last n) : ℂ) := by
      have hr : ((q (Fin.last n) : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q (Fin.last n) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast hqn_prime.pos.le)]
        have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
        rw [one_div_mul_cancel hℓne, Real.rpow_one]
      dsimp only [w_n]; exact_mod_cast hr
    let W' : RadIdx n ℓ → ℂ := fun ε =>
      ∏ i : Fin n, (((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val

    let evalK : (RadIdx n ℓ → Fin (ℓ - 1) → ℚ) → ℂ := fun C =>
      ∑ ε : RadIdx n ℓ, evalZeta ℓ (C ε) * W' ε
    have hevalK_inj : ∀ C₁ C₂, evalK C₁ = evalK C₂ → C₁ = C₂ := fun C₁ C₂ h => by
      have h0 : evalK (fun ε j => C₁ ε j - C₂ ε j) = 0 := by
        dsimp only [evalK]
        have : ∑ ε : RadIdx n ℓ, evalZeta ℓ (fun j => C₁ ε j - C₂ ε j) * W' ε =
            evalK C₁ - evalK C₂ := by
          dsimp only [evalK]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [← sub_mul]; congr 1
          dsimp only [evalZeta]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [this, h, sub_self]
      have hzero := ih hinj' hprime' (fun ε j => C₁ ε j - C₂ ε j) h0
      funext ε j
      have := congrFun (hzero ε) j
      exact sub_eq_zero.mp this

    let Kset : Set ℂ := Set.range evalK
    have hK_zero : (0 : ℂ) ∈ Kset := ⟨0, by dsimp [evalK, evalZeta]; simp⟩
    have hK_one : (1 : ℂ) ∈ Kset := by
      let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
      have h1 : ∃ P1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ P1 = 1 := by
        refine ⟨fun j => if j.val = 0 then 1 else 0, ?_⟩
        dsimp only [evalZeta]
        rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
        · simp
        · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨P1, hP1⟩ := h1
      refine ⟨fun ε => if ε = e0 then P1 else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single e0]
      · rw [if_pos rfl, hP1, one_mul]; dsimp only [W', e0]; simp
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ e0) h
    have hK_add : ∀ x y, x ∈ Kset → y ∈ Kset → x + y ∈ Kset := by
      rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩
      refine ⟨fun ε j => C₁ ε j + C₂ ε j, ?_⟩
      dsimp only [evalK]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← add_mul]; congr 1
      dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hK_neg : ∀ x, x ∈ Kset → -x ∈ Kset := by
      rintro _ ⟨C, rfl⟩
      refine ⟨fun ε j => -C ε j, ?_⟩
      dsimp only [evalK]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [← neg_mul]; congr 1
      dsimp only [evalZeta]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hK_rat : ∀ r : ℚ, (r : ℂ) ∈ Kset := fun r => by
      obtain ⟨C1, hC1⟩ := hK_one
      refine ⟨fun ε j => r * C1 ε j, ?_⟩
      have : evalK (fun ε j => r * C1 ε j) = (r : ℂ) * evalK C1 := by
        dsimp only [evalK]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [← mul_assoc]; congr 1
        dsimp only [evalZeta]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [this, hC1, mul_one]
    have hK_zeta : radZeta ℓ ∈ Kset := by
      have hR1_ex : ∃ R1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ R1 = radZeta ℓ := by
        by_cases hℓ2 : ℓ = 2
        · subst hℓ2
          refine ⟨fun _ => -1, ?_⟩
          have hζ : IsPrimitiveRoot (radZeta 2) 2 := Complex.isPrimitiveRoot_exp 2 (by norm_num)
          have hsq : radZeta 2 ^ 2 = 1 := hζ.pow_eq_one
          have hne1 : radZeta 2 ≠ 1 := hζ.ne_one (by norm_num)
          have hneg : radZeta 2 = -1 := by
            have : (radZeta 2 - 1) * (radZeta 2 + 1) = 0 := by linear_combination hsq
            have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne1)
            linear_combination this
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [hneg]
          · intro j _ hne; exact absurd (Fin.ext (by have := j.isLt; omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hlt : 1 < ℓ - 1 := by have := hℓ.two_le; omega
          refine ⟨fun j => if j.val = 1 then 1 else 0, ?_⟩
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨1, hlt⟩]
          · simp
          · intro j _ hne; have : j.val ≠ 1 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      obtain ⟨R1, hR1⟩ := hR1_ex
      let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
      refine ⟨fun ε => if ε = e0 then R1 else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single e0]
      · rw [if_pos rfl, hR1]; dsimp only [W', e0]; simp
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ e0) h
    have hK_mul : ∀ x y, x ∈ Kset → y ∈ Kset → x * y ∈ Kset := by
      rintro _ _ ⟨C₁, rfl⟩ ⟨C₂, rfl⟩

      have hsum_K : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ),
          (∀ i ∈ s, f i ∈ Kset) → (∑ i ∈ s, f i) ∈ Kset := by
        intro ι _ s
        induction s using Finset.induction_on with
        | empty => intro _ _; exact hK_zero
        | insert a s has ihs =>
          intro f hf; rw [Finset.sum_insert has]
          exact hK_add _ _ (hf a (Finset.mem_insert_self a s))
            (ihs f fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hmul_K : evalK C₁ * evalK C₂ =
          ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
            (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂) := by
        dsimp only [evalK]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ε₁ _ => Finset.mul_sum _ _ _
      rw [hmul_K]
      refine hsum_K (Finset.univ : Finset (RadIdx n ℓ))
        (fun ε₁ : RadIdx n ℓ => ∑ ε₂ : RadIdx n ℓ, (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂)) ?_
      intro ε₁ _
      refine hsum_K (Finset.univ : Finset (RadIdx n ℓ))
        (fun ε₂ : RadIdx n ℓ => (evalZeta ℓ (C₁ ε₁) * W' ε₁) * (evalZeta ℓ (C₂ ε₂) * W' ε₂)) ?_
      intro ε₂ _
      obtain ⟨R12, hR12⟩ := evalZeta_mul hℓ (C₁ ε₁) (C₂ ε₂)
      let δ : RadIdx n ℓ := radAdd hℓ.pos ε₁ ε₂
      let qprod : ℕ := ∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ)
      have hW_mul : W' ε₁ * W' ε₂ = (qprod : ℂ) * W' δ := by
        dsimp only [W', qprod, δ, radAdd]
        rw [← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add]
        have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
        conv_lhs => rw [← hdiv, pow_add, pow_mul]
        have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
          have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
            have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
            rw [one_div_mul_cancel hℓne, Real.rpow_one]
          exact_mod_cast hr
        rw [hri_pow, Nat.cast_pow]
      refine ⟨fun ε => if ε = δ then (fun j => (qprod : ℚ) * R12 j) else 0, ?_⟩
      dsimp only [evalK]
      rw [Finset.sum_eq_single δ]
      · rw [if_pos rfl]
        have hez : evalZeta ℓ (fun j => (qprod : ℚ) * R12 j) = (qprod : ℂ) * evalZeta ℓ R12 := by
          dsimp only [evalZeta]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hez, ← hR12]
        calc (qprod : ℂ) * (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * W' δ
            = (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * ((qprod : ℂ) * W' δ) := by ring
          _ = (evalZeta ℓ (C₁ ε₁) * evalZeta ℓ (C₂ ε₂)) * (W' ε₁ * W' ε₂) := by rw [← hW_mul]
          _ = _ := by ring
      · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
      · intro h; exact absurd (Finset.mem_univ δ) h

    have hK_inv : ∀ x, x ∈ Kset → x ≠ 0 → x⁻¹ ∈ Kset := by
      intro x hx hx0

      let V_space := RadIdx n ℓ → Fin (ℓ - 1) → ℚ

      have hex_mul : ∀ C : V_space, ∃ C' : V_space, evalK C' = x * evalK C := fun C =>
        hK_mul x (evalK C) hx ⟨C, rfl⟩
      let Tfun : V_space → V_space := fun C => (hex_mul C).choose
      have hT_eval : ∀ C, evalK (Tfun C) = x * evalK C := fun C => (hex_mul C).choose_spec
      let T : V_space →ₗ[ℚ] V_space :=
        { toFun := Tfun
          map_add' := fun C₁ C₂ => by
            apply hevalK_inj
            rw [hT_eval]
            have hadd_eq : ∀ A B : V_space, evalK (A + B) = evalK A + evalK B := fun A B => by
              dsimp only [evalK]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ε _ => ?_
              rw [← add_mul]; congr 1; dsimp only [evalZeta]; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                change ((A ε j + B ε j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                  (A ε j : ℂ) * radZeta ℓ ^ j.val + (B ε j : ℂ) * radZeta ℓ ^ j.val
                push_cast; ring
            rw [hadd_eq, hadd_eq, hT_eval, hT_eval, mul_add]
          map_smul' := fun r C => by
            apply hevalK_inj
            rw [hT_eval]
            have hsmul_eq : ∀ (a : ℚ) (A : V_space), evalK (a • A) = (a : ℂ) * evalK A := fun a A => by
              dsimp only [evalK]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε _ => ?_
              rw [← mul_assoc]; congr 1; dsimp only [evalZeta]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by
                change ((a * A ε j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                  (a : ℂ) * ((A ε j : ℂ) * radZeta ℓ ^ j.val)
                push_cast; ring
            rw [RingHom.id_apply, hsmul_eq, hsmul_eq, hT_eval]; ring }
      have hT_inj : Function.Injective T := fun C₁ C₂ h => by
        apply hevalK_inj
        have h1 : evalK (Tfun C₁) = evalK (Tfun C₂) := congrArg evalK h
        rw [hT_eval, hT_eval] at h1
        exact mul_left_cancel₀ hx0 h1
      have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
      obtain ⟨C1, hC1⟩ := hK_one
      obtain ⟨Cy, hCy⟩ := hT_surj C1
      refine ⟨Cy, ?_⟩
      have hxy : x * evalK Cy = 1 := by
        rw [← hT_eval Cy, ← hC1]; exact congrArg evalK hCy
      exact mul_left_cancel₀ hx0 (by rw [hxy, mul_inv_cancel₀ hx0])

    let K : Subfield ℂ :=
      { carrier := Kset
        mul_mem' := fun hx hy => hK_mul _ _ hx hy
        one_mem' := hK_one
        add_mem' := fun hx hy => hK_add _ _ hx hy
        zero_mem' := hK_zero
        neg_mem' := fun hx => hK_neg _ hx
        inv_mem' := fun {x} hx => by
          by_cases hx0 : x = 0
          · rw [hx0, _root_.inv_zero]; exact hK_zero
          · exact hK_inv x hx hx0 }

    have hwn_not_K : w_n ∉ K := by
      intro hwn_mem
      obtain ⟨C, hC⟩ := hwn_mem

      let σ : RadIdx n ℓ → (RadIdx n ℓ → Fin (ℓ - 1) → ℚ) → ℂ := fun a A =>
        ∑ ε : RadIdx n ℓ, evalZeta ℓ (A ε) * (radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val)) * W' ε
      have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero

      have hσ_mul : ∀ (a : RadIdx n ℓ) (A₁ A₂ A₃ : RadIdx n ℓ → Fin (ℓ - 1) → ℚ),
          evalK A₁ * evalK A₂ = evalK A₃ → σ a A₁ * σ a A₂ = σ a A₃ := by
        intro a A₁ A₂ A₃ hmul_eq

        have hζ_add : ∀ ε₁ ε₂ : RadIdx n ℓ,
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε₁ i).val) *
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε₂ i).val) =
            radZeta ℓ ^ (∑ i : Fin n, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) := fun ε₁ ε₂ => by
          rw [← pow_add, ← Finset.sum_add_distrib]
          have hmod_eq : ∀ i : Fin n,
              radZeta ℓ ^ ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val) =
              radZeta ℓ ^ ((a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) := fun i => by
            dsimp only [radAdd]
            have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
            have hrew : (a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val =
                ℓ * ((a i).val * (((ε₁ i).val + (ε₂ i).val) / ℓ)) +
                (a i).val * (((ε₁ i).val + (ε₂ i).val) % ℓ) := by
              calc (a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val
                  = (a i).val * ((ε₁ i).val + (ε₂ i).val) := (mul_add _ _ _).symm
                _ = (a i).val * (ℓ * (((ε₁ i).val + (ε₂ i).val) / ℓ) + ((ε₁ i).val + (ε₂ i).val) % ℓ) := by rw [hdiv]
                _ = _ := by ring
            rw [hrew, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          calc radZeta ℓ ^ ∑ i : Fin n, ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val)
              = ∏ i : Fin n, radZeta ℓ ^ ((a i).val * (ε₁ i).val + (a i).val * (ε₂ i).val) :=
                (Finset.prod_pow_eq_pow_sum _ _ _).symm
            _ = ∏ i : Fin n, radZeta ℓ ^ ((a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) :=
                Finset.prod_congr rfl fun i _ => hmod_eq i
            _ = radZeta ℓ ^ ∑ i : Fin n, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val :=
                Finset.prod_pow_eq_pow_sum _ _ _

        have hW_prod : ∀ ε₁ ε₂ : RadIdx n ℓ,
            W' ε₁ * W' ε₂ = ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) *
              W' (radAdd hℓ.pos ε₁ ε₂) := fun ε₁ ε₂ => by
          dsimp only [W', radAdd]
          rw [← Finset.prod_mul_distrib, Nat.cast_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← pow_add]
          have hdiv := Nat.div_add_mod ((ε₁ i).val + (ε₂ i).val) ℓ
          conv_lhs => rw [← hdiv, pow_add, pow_mul]
          have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
            have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
              have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
              rw [one_div_mul_cancel hℓne, Real.rpow_one]
            exact_mod_cast hr
          rw [hri_pow, Nat.cast_pow]

        have hcoeff_eq : ∀ δ : RadIdx n ℓ,
            ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
              ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) =
            evalZeta ℓ (A₃ δ) := by

          have hrep : ∀ δ : RadIdx n ℓ, ∃ Bδ : Fin (ℓ - 1) → ℚ,
              evalZeta ℓ Bδ = ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) := fun δ => by
            have hsum_z : ∀ (s : Finset (RadIdx n ℓ)),
                ∃ B : Fin (ℓ - 1) → ℚ, evalZeta ℓ B =
                  ∑ ε₁ ∈ s, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨0, by dsimp [evalZeta]; simp⟩
              | insert x s hxs ihs =>
                obtain ⟨R12, hR12⟩ := evalZeta_mul hℓ (A₁ x) (A₂ (radSub hℓ.pos δ x))
                obtain ⟨Rs, hRs⟩ := ihs
                set qp : ℕ := ∏ i : Fin n, q' i ^ (((x i).val + (radSub hℓ.pos δ x i).val) / ℓ)
                refine ⟨fun j => (qp : ℚ) * R12 j + Rs j, ?_⟩
                rw [Finset.sum_insert hxs, ← hRs, hR12]
                dsimp only [evalZeta]
                have hleft : ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                    (∑ j : Fin (ℓ - 1), (R12 j : ℂ) * radZeta ℓ ^ j.val) * (qp : ℂ) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
                have hsplit : ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j + Rs j : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                    ∑ j : Fin (ℓ - 1), (((qp : ℚ) * R12 j : ℚ) : ℂ) * radZeta ℓ ^ j.val +
                    ∑ j : Fin (ℓ - 1), (Rs j : ℂ) * radZeta ℓ ^ j.val := by
                  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by push_cast; ring
                rw [hsplit, hleft]
            exact hsum_z Finset.univ
          let B : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun δ => (hrep δ).choose
          have hB_spec : ∀ δ, evalZeta ℓ (B δ) = _ := fun δ => (hrep δ).choose_spec
          have hB_eq_A3 : evalK B = evalK A₃ := by
            rw [← hmul_eq]
            dsimp only [evalK]
            simp_rw [hB_spec]
            rw [Finset.sum_mul]
            calc ∑ δ : RadIdx n ℓ, (∑ ε₁ : RadIdx n ℓ,
                    evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ)) * W' δ
                = ∑ ε₁ : RadIdx n ℓ, ∑ δ : RadIdx n ℓ,
                    evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                    (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) * W' δ) := by
                  simp_rw [Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
              _ = ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
                    (evalZeta ℓ (A₁ ε₁) * W' ε₁) * (evalZeta ℓ (A₂ ε₂) * W' ε₂) := by
                  refine Finset.sum_congr rfl fun ε₁ _ => ?_
                  refine Finset.sum_equiv
                    { toFun := fun δ => radSub hℓ.pos δ ε₁
                      invFun := fun ε₂ => radAdd hℓ.pos ε₂ ε₁
                      left_inv := fun δ => radAdd_radSub hℓ.pos δ ε₁
                      right_inv := fun ε₂ => radSub_radAdd hℓ.pos ε₂ ε₁ }
                    (fun _ => by simp) (fun δ _ => ?_)
                  dsimp only [Equiv.coe_fn_mk]
                  have hadd_comm : radAdd hℓ.pos ε₁ (radSub hℓ.pos δ ε₁) = δ := by
                    funext i; apply Fin.ext; dsimp only [radAdd]; rw [add_comm]
                    exact congrArg (fun f : RadIdx n ℓ => (f i).val) (radAdd_radSub hℓ.pos δ ε₁)
                  have hW := hW_prod ε₁ (radSub hℓ.pos δ ε₁)
                  rw [hadd_comm] at hW
                  calc evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                          (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) * W' δ)
                      = evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) * (W' ε₁ * W' (radSub hℓ.pos δ ε₁)) := by
                        rw [← hW]
                    _ = _ := by ring
              _ = ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * W' ε₁ * ∑ ε₂ : RadIdx n ℓ, evalZeta ℓ (A₂ ε₂) * W' ε₂ := by
                  refine Finset.sum_congr rfl fun ε₁ _ => (Finset.mul_sum _ _ _).symm
          have hBA : B = A₃ := hevalK_inj B A₃ hB_eq_A3
          intro δ; rw [← hB_spec δ, hBA]

        dsimp only [σ]
        rw [Finset.sum_mul]
        calc ∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * radZeta ℓ ^ (∑ i, (a i).val * (ε₁ i).val) * W' ε₁ *
                ∑ ε₂ : RadIdx n ℓ, evalZeta ℓ (A₂ ε₂) * radZeta ℓ ^ (∑ i, (a i).val * (ε₂ i).val) * W' ε₂
            = ∑ ε₁ : RadIdx n ℓ, ∑ ε₂ : RadIdx n ℓ,
                evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) *
                radZeta ℓ ^ (∑ i, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) *
                W' (radAdd hℓ.pos ε₁ ε₂) := by
              refine Finset.sum_congr rfl fun ε₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε₂ _ => ?_
              have h1 := hζ_add ε₁ ε₂
              have h2 := hW_prod ε₁ ε₂
              calc _ = (evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂)) *
                       (radZeta ℓ ^ (∑ i, (a i).val * (ε₁ i).val) * radZeta ℓ ^ (∑ i, (a i).val * (ε₂ i).val)) *
                       (W' ε₁ * W' ε₂) := by ring
                _ = (evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ ε₂)) *
                    radZeta ℓ ^ (∑ i, (a i).val * (radAdd hℓ.pos ε₁ ε₂ i).val) *
                    (((∏ i : Fin n, q' i ^ (((ε₁ i).val + (ε₂ i).val) / ℓ) : ℕ) : ℂ) * W' (radAdd hℓ.pos ε₁ ε₂)) := by
                      rw [h1, h2]
                _ = _ := by ring
          _ = ∑ ε₁ : RadIdx n ℓ, ∑ δ : RadIdx n ℓ,
                evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ) *
                radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              refine Finset.sum_congr rfl fun ε₁ _ => ?_
              refine (Finset.sum_equiv
                { toFun := fun δ => radSub hℓ.pos δ ε₁
                  invFun := fun ε₂ => radAdd hℓ.pos ε₂ ε₁
                  left_inv := fun δ => radAdd_radSub hℓ.pos δ ε₁
                  right_inv := fun ε₂ => radSub_radAdd hℓ.pos ε₂ ε₁ }
                (fun _ => by simp) (fun δ _ => ?_)).symm
              dsimp only [Equiv.coe_fn_mk]
              have hadd_comm : radAdd hℓ.pos ε₁ (radSub hℓ.pos δ ε₁) = δ := by
                funext i; apply Fin.ext; dsimp only [radAdd]; rw [add_comm]
                exact congrArg (fun f : RadIdx n ℓ => (f i).val) (radAdd_radSub hℓ.pos δ ε₁)
              rw [hadd_comm]
          _ = ∑ δ : RadIdx n ℓ,
                (∑ ε₁ : RadIdx n ℓ, evalZeta ℓ (A₁ ε₁) * evalZeta ℓ (A₂ (radSub hℓ.pos δ ε₁)) *
                  ((∏ i : Fin n, q' i ^ (((ε₁ i).val + (radSub hℓ.pos δ ε₁ i).val) / ℓ) : ℕ) : ℂ)) *
                radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
          _ = ∑ δ : RadIdx n ℓ, evalZeta ℓ (A₃ δ) * radZeta ℓ ^ (∑ i, (a i).val * (δ i).val) * W' δ := by
              refine Finset.sum_congr rfl fun δ _ => by rw [hcoeff_eq δ]

      have hσ_pow : ∀ (a : RadIdx n ℓ) (k : ℕ), ∃ A_k, evalK A_k = (evalK C) ^ k ∧ σ a A_k = (σ a C) ^ k := by
        intro a k
        induction k with
        | zero =>
          obtain ⟨C1, hC1⟩ := hK_one
          refine ⟨C1, by rw [pow_zero, hC1], ?_⟩

          have h1 : σ a C1 * σ a C1 = σ a C1 := hσ_mul a C1 C1 C1 (by rw [hC1, mul_one])
          have hC1_e0 : ∀ ε, ε ≠ (fun _ => ⟨0, hℓ.pos⟩) → C1 ε = 0 := by
            let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
            have h1' : ∃ P1 : Fin (ℓ - 1) → ℚ, evalZeta ℓ P1 = 1 := by
              refine ⟨fun j => if j.val = 0 then 1 else 0, ?_⟩
              dsimp only [evalZeta]
              rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
              · simp
              · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            obtain ⟨P1, hP1⟩ := h1'
            have heq : C1 = (fun ε => if ε = e0 then P1 else 0) := by
              apply hevalK_inj
              rw [hC1]; dsimp only [evalK]
              rw [Finset.sum_eq_single e0]
              · rw [if_pos rfl, hP1, one_mul]; dsimp only [W', e0]; simp
              · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
              · intro h; exact absurd (Finset.mem_univ e0) h
            intro ε hne; rw [heq]; dsimp only; rw [if_neg hne]
          dsimp only [σ]
          let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
          rw [Finset.sum_eq_single e0]
          · have hC1_eval : evalZeta ℓ (C1 e0) = 1 := by
              have h1' : evalK C1 = evalZeta ℓ (C1 e0) := by
                dsimp only [evalK]
                rw [Finset.sum_eq_single e0]
                · dsimp only [W', e0]; simp
                · intro ε _ hne; rw [hC1_e0 ε hne]; dsimp [evalZeta]; simp
                · intro h; exact absurd (Finset.mem_univ e0) h
              rw [← h1', hC1]
            rw [hC1_eval]; dsimp only [W', e0]; simp
          · intro ε _ hne; rw [hC1_e0 ε hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        | succ k ihk =>
          obtain ⟨Ak, hAk_eval, hAk_σ⟩ := ihk
          obtain ⟨Ak1, hAk1_eval⟩ := hK_mul (evalK Ak) (evalK C) ⟨Ak, rfl⟩ ⟨C, rfl⟩
          refine ⟨Ak1, by rw [hAk1_eval, hAk_eval, pow_succ], ?_⟩
          rw [pow_succ, ← hAk_σ]
          exact (hσ_mul a Ak C Ak1 hAk1_eval.symm).symm

      have hσ_root : ∀ a : RadIdx n ℓ, ∃ t : Fin ℓ, σ a C = radZeta ℓ ^ t.val * w_n := fun a => by
        obtain ⟨Aℓ, hAℓ_eval, hAℓ_σ⟩ := hσ_pow a ℓ
        rw [hC, hwn_pow] at hAℓ_eval

        let e0 : RadIdx n ℓ := fun _ => ⟨0, hℓ.pos⟩
        have hPqn : ∃ Pq : Fin (ℓ - 1) → ℚ, evalZeta ℓ Pq = (q (Fin.last n) : ℂ) := by
          refine ⟨fun j => if j.val = 0 then (q (Fin.last n) : ℚ) else 0, ?_⟩
          dsimp only [evalZeta]
          rw [Finset.sum_eq_single ⟨0, by have := hℓ.two_le; omega⟩]
          · simp
          · intro j _ hne; have : j.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        obtain ⟨Pq, hPq⟩ := hPqn
        have hAℓ_eq : Aℓ = fun ε => if ε = e0 then Pq else 0 := by
          apply hevalK_inj
          rw [hAℓ_eval]; dsimp only [evalK]
          rw [Finset.sum_eq_single e0]
          · rw [if_pos rfl, hPq]; dsimp only [W', e0]; simp
          · intro ε _ hne; rw [if_neg hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        have hσAℓ : σ a Aℓ = (q (Fin.last n) : ℂ) := by
          dsimp only [σ]; rw [hAℓ_eq, Finset.sum_eq_single e0]
          · dsimp only; rw [if_pos rfl, hPq]; dsimp only [W', e0]; simp
          · intro ε _ hne; dsimp only; rw [if_neg hne]; dsimp [evalZeta]; simp
          · intro h; exact absurd (Finset.mem_univ e0) h
        have hpow_eq : (σ a C / w_n) ^ ℓ = 1 := by
          rw [div_pow, ← hAℓ_σ, hσAℓ, hwn_pow]
          exact div_self (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)

        have hprod_roots : ∀ z : ℂ, z ^ ℓ = 1 → ∃ t : Fin ℓ, z = radZeta ℓ ^ t.val := fun z hz => by
          let fX : ℂ[X] := Polynomial.X ^ ℓ - 1
          have hroots : ∀ t : Fin ℓ, fX.IsRoot (radZeta ℓ ^ t.val) := fun t => by
            simp only [fX, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_one]
            rw [← pow_mul, mul_comm t.val ℓ, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
          have hcard : (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val)).card = ℓ := by
            rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
                  Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)),
                Finset.card_univ, Fintype.card_fin]
          have hmem : z ∈ Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val) := by
            by_contra hnot
            let S := insert z (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val))
            have hS_sub : S.val ⊆ fX.roots := by
              intro r hr
              have hfX_ne : fX ≠ 0 := by
                intro h0
                have := congrArg (fun p : ℂ[X] => p.coeff ℓ) h0
                simp only [fX, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
                  Polynomial.coeff_zero, ite_true, if_neg hℓ.ne_zero, sub_zero] at this
                exact one_ne_zero this
              rw [Polynomial.mem_roots hfX_ne]
              rcases Finset.mem_insert.mp (Finset.mem_def.mpr hr) with rfl | hmem'
              · simp [fX, hz]
              · rcases Finset.mem_image.mp hmem' with ⟨t, _, rfl⟩
                exact hroots t
            have hle_card : S.card ≤ fX.roots.card := Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hS_sub)
            have hroots_le : fX.roots.card ≤ fX.natDegree := Polynomial.card_roots' fX
            have hdeg_fX : fX.natDegree ≤ ℓ := by
              have h1 := Polynomial.natDegree_sub_le (Polynomial.X ^ ℓ : ℂ[X]) (1 : ℂ[X])
              simp at h1; exact h1
            have hS_card : S.card = ℓ + 1 := by rw [Finset.card_insert_of_notMem hnot, hcard]
            omega
          rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
          exact ⟨t, ht.symm⟩
        obtain ⟨t, ht⟩ := hprod_roots (σ a C / w_n) hpow_eq
        have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
        exact ⟨t, (div_eq_iff hwn_ne).mp ht⟩

      have huniq : ∀ ε₁ ε₂ : RadIdx n ℓ, C ε₁ ≠ 0 → C ε₂ ≠ 0 → ε₁ = ε₂ := by
        intro ε₁ ε₂ h1 h2
        by_contra hne
        obtain ⟨i₀, hi₀⟩ : ∃ i, ε₁ i ≠ ε₂ i := Function.ne_iff.mp hne
        let a : RadIdx n ℓ := fun i => if i = i₀ then ⟨1, hℓ.one_lt⟩ else ⟨0, hℓ.pos⟩
        obtain ⟨t, ht⟩ := hσ_root a
        rw [← hC] at ht
        have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R := fun k => by
          have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
          have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
            have hdiv := Nat.div_add_mod k ℓ
            conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
          rw [hmod]
          by_cases hlt : k % ℓ < ℓ - 1
          · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_⟩
            dsimp only [evalZeta]
            rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
            · simp
            · intro j _ hne'; have : j.val ≠ k % ℓ := fun h => hne' (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have heq : k % ℓ = ℓ - 1 := by omega
            rw [heq]; refine ⟨fun _ => -1, ?_⟩
            dsimp only [evalZeta]
            have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
              rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
            have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
              (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
            have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
                (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
              have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
              rwa [Nat.sub_add_cancel hℓ.pos] at h
            rw [hsplit] at hsum0
            have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
                -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
              rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => by push_cast; ring
            rw [hfin]; exact eq_neg_of_add_eq_zero_right hsum0
        have hterm_eq : ∀ ε : RadIdx n ℓ,
            evalZeta ℓ (C ε) * radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) =
            radZeta ℓ ^ t.val * evalZeta ℓ (C ε) := by
          have hL : ∀ ε, ∃ Lε, evalZeta ℓ Lε = evalZeta ℓ (C ε) * radZeta ℓ ^ (∑ i, (a i).val * (ε i).val) := fun ε => by
            obtain ⟨Ra, hRa⟩ := hpow_rep (∑ i, (a i).val * (ε i).val)
            obtain ⟨R, hR⟩ := evalZeta_mul hℓ (C ε) Ra
            exact ⟨R, by rw [hRa, hR]⟩
          have hR : ∀ ε, ∃ Rε, evalZeta ℓ Rε = radZeta ℓ ^ t.val * evalZeta ℓ (C ε) := fun ε => by
            obtain ⟨Rt, hRt⟩ := hpow_rep t.val
            obtain ⟨R, hR⟩ := evalZeta_mul hℓ Rt (C ε)
            exact ⟨R, by rw [hRt, hR]⟩
          let CL : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε => (hL ε).choose
          let CR : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε => (hR ε).choose
          have hCL_eq_CR : CL = CR := by
            apply hevalK_inj
            dsimp only [evalK]
            have h1' : ∑ ε : RadIdx n ℓ, evalZeta ℓ (CL ε) * W' ε = σ a C := by
              dsimp only [σ]; refine Finset.sum_congr rfl fun ε _ => by rw [(hL ε).choose_spec]
            have h2' : ∑ ε : RadIdx n ℓ, evalZeta ℓ (CR ε) * W' ε = radZeta ℓ ^ t.val * evalK C := by
              dsimp only [evalK]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ε _ => by rw [(hR ε).choose_spec, mul_assoc]
            rw [h1', h2', ht]
          intro ε
          have heq_ε : (hL ε).choose = (hR ε).choose := congrFun hCL_eq_CR ε
          rw [← (hL ε).choose_spec, ← (hR ε).choose_spec, heq_ε]
        have hdot : ∀ ε : RadIdx n ℓ, ∑ i : Fin n, (a i).val * (ε i).val = (ε i₀).val := fun ε => by
          rw [Finset.sum_eq_single i₀]
          · dsimp only [a]; simp
          · intro i _ hne'; dsimp only [a]; simp [hne']
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hz1 : radZeta ℓ ^ (ε₁ i₀).val = radZeta ℓ ^ t.val := by
          have hc1_ne : evalZeta ℓ (C ε₁) ≠ 0 := fun h => h1 ((evalZeta_eq_zero_iff hℓ _).mp h)
          have h := hterm_eq ε₁; rw [hdot ε₁, mul_comm (radZeta ℓ ^ t.val)] at h
          exact mul_left_cancel₀ hc1_ne h
        have hz2 : radZeta ℓ ^ (ε₂ i₀).val = radZeta ℓ ^ t.val := by
          have hc2_ne : evalZeta ℓ (C ε₂) ≠ 0 := fun h => h2 ((evalZeta_eq_zero_iff hℓ _).mp h)
          have h := hterm_eq ε₂; rw [hdot ε₂, mul_comm (radZeta ℓ ^ t.val)] at h
          exact mul_left_cancel₀ hc2_ne h
        exact hi₀ (Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr (ε₁ i₀).isLt)
          (Finset.mem_range.mpr (ε₂ i₀).isLt) (hz1.trans hz2.symm)))

      have hex_nz : ∃ ε0, C ε0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : evalK C = 0 := by
          dsimp only [evalK]; refine Finset.sum_eq_zero fun ε _ => by rw [hall ε]; dsimp [evalZeta]; simp
        rw [hC] at h0
        have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
        exact hwn_ne h0
      obtain ⟨ε0, hε0_ne⟩ := hex_nz
      have hw_single : w_n = evalZeta ℓ (C ε0) * W' ε0 := by
        rw [← hC]; dsimp only [evalK]
        rw [Finset.sum_eq_single ε0]
        · intro ε _ hne
          have h0 : C ε = 0 := by by_contra hc; exact hne (huniq ε ε0 hc hε0_ne)
          rw [h0]; dsimp [evalZeta]; simp
        · intro h; exact absurd (Finset.mem_univ ε0) h
      set Qprod : ℕ := ∏ i : Fin n, q' i ^ (ε0 i).val
      have hQprod_pos : 0 < Qprod := Finset.prod_pos fun i _ => pow_pos (hprime' i).pos _
      have hW_pow : (W' ε0) ^ ℓ = (Qprod : ℂ) := by
        dsimp only [W', Qprod]
        rw [← Finset.prod_pow, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, mul_comm _ ℓ, pow_mul]
        have hri_pow : ((((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ ℓ = (q' i : ℂ) := by
          have hr : ((q' i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ))) ^ ℓ = (q' i : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by exact_mod_cast (hprime' i).pos.le)]
            have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
            rw [one_div_mul_cancel hℓne, Real.rpow_one]
          exact_mod_cast hr
        rw [hri_pow, Nat.cast_pow]
      set r_rat : ℚ := (q (Fin.last n) : ℚ) / (Qprod : ℚ)
      have hzeta_pow_r : (evalZeta ℓ (C ε0)) ^ ℓ = (r_rat : ℂ) := by
        have h1 : (q (Fin.last n) : ℂ) = (evalZeta ℓ (C ε0)) ^ ℓ * (Qprod : ℂ) := by
          rw [← hwn_pow, hw_single, mul_pow, hW_pow]
        have hQne : (Qprod : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQprod_pos.ne'
        dsimp only [r_rat]; push_cast
        exact (eq_div_iff hQne).mpr h1.symm
      obtain ⟨u, hu⟩ := rat_norm_zeta_pow_eq hℓ hzeta_pow_r
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow hℓ.ne_zero] at hu
        have hr_ne : r_rat ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)
          (Nat.cast_ne_zero.mpr hQprod_pos.ne')
        exact pow_ne_zero _ hr_ne hu.symm
      haveI : Fact (q (Fin.last n)).Prime := ⟨hqn_prime⟩
      have hv_lhs : padicValRat (q (Fin.last n)) (u ^ ℓ) = (ℓ : ℤ) * padicValRat (q (Fin.last n)) u :=
        padicValRat.pow u
      have hqn_ndvd_Q : ¬ q (Fin.last n) ∣ Qprod := fun hdvd => by
        have hmem_dvd : ∀ (s : Finset (Fin n)), q (Fin.last n) ∣ (∏ i ∈ s, q' i ^ (ε0 i).val) →
            ∃ i ∈ s, q (Fin.last n) ∣ q' i ^ (ε0 i).val := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h1; exact absurd h1 hqn_prime.not_dvd_one
          | insert x s hxs ihs =>
            intro h1; rw [Finset.prod_insert hxs] at h1
            rcases hqn_prime.dvd_mul.mp h1 with hx | hs
            · exact ⟨x, Finset.mem_insert_self x s, hx⟩
            · obtain ⟨i, hi, hid⟩ := ihs hs
              exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩
        obtain ⟨i, _, hi⟩ := hmem_dvd Finset.univ hdvd
        have hdiv_qi : q (Fin.last n) ∣ q' i := hqn_prime.dvd_of_dvd_pow hi
        have heq := (Nat.prime_dvd_prime_iff_eq hqn_prime (hprime' i)).mp hdiv_qi
        exact hqn_ne i heq.symm
      have hv_r : padicValRat (q (Fin.last n)) r_rat = 1 := by
        dsimp only [r_rat]
        rw [padicValRat.div (Nat.cast_ne_zero.mpr hqn_prime.ne_zero) (Nat.cast_ne_zero.mpr hQprod_pos.ne'),
            padicValRat.of_nat, padicValRat.of_nat]
        have h1 : padicValNat (q (Fin.last n)) (q (Fin.last n)) = 1 := by
          rw [← Nat.factorization_def _ hqn_prime, Nat.Prime.factorization_self hqn_prime]
        have h2 : padicValNat (q (Fin.last n)) Qprod = 0 := padicValNat.eq_zero_of_not_dvd hqn_ndvd_Q
        rw [h1, h2]; norm_num
      have hv_rhs : padicValRat (q (Fin.last n)) (r_rat ^ (ℓ - 1)) = ((ℓ - 1 : ℕ) : ℤ) := by
        rw [padicValRat.pow r_rat, hv_r, mul_one]
      have hval_eq : (ℓ : ℤ) * padicValRat (q (Fin.last n)) u = ((ℓ - 1 : ℕ) : ℤ) := by
        rw [← hv_lhs, hu, hv_rhs]
      have hdvd_ℓ : (ℓ : ℤ) ∣ ((ℓ - 1 : ℕ) : ℤ) := ⟨padicValRat (q (Fin.last n)) u, hval_eq.symm⟩
      have hdvd_nat : ℓ ∣ (ℓ - 1) := by exact_mod_cast hdvd_ℓ
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) hdvd_nat
      have hℓ2 := hℓ.two_le; omega

    have hlin_indep_wn : ∀ (a : Fin ℓ → K), (∑ k : Fin ℓ, (a k : ℂ) * w_n ^ k.val) = 0 → ∀ k, a k = 0 := by
      intro a ha_sum
      let g : K[X] := ∑ k : Fin ℓ, Polynomial.C (a k) * Polynomial.X ^ k.val

      have hg0 : g = 0 := by
        by_contra hg_ne
        let qK : K := ⟨(q (Fin.last n) : ℂ), hK_rat (q (Fin.last n) : ℚ)⟩
        let f_pol : K[X] := Polynomial.X ^ ℓ - Polynomial.C qK
        let d_pol : K[X] := EuclideanDomain.gcd g f_pol
        have hd_monic_ne : d_pol ≠ 0 := by
          intro h0
          have := EuclideanDomain.gcd_eq_zero_iff.mp h0
          exact hg_ne this.1

        have hd_root : Polynomial.eval₂ K.subtype w_n d_pol = 0 := by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab g f_pol
          have he := congrArg (Polynomial.eval₂ K.subtype w_n) hbez
          have hg_ev : Polynomial.eval₂ K.subtype w_n g = 0 := by
            dsimp only [g]
            rw [show Polynomial.eval₂ K.subtype w_n (∑ k : Fin ℓ, Polynomial.C (a k) * Polynomial.X ^ k.val) =
                ∑ k : Fin ℓ, Polynomial.eval₂ K.subtype w_n (Polynomial.C (a k) * Polynomial.X ^ k.val) from
              map_sum (Polynomial.eval₂RingHom K.subtype w_n) _ _]
            have : ∑ k : Fin ℓ, Polynomial.eval₂ K.subtype w_n (Polynomial.C (a k) * Polynomial.X ^ k.val) =
                ∑ k : Fin ℓ, (a k : ℂ) * w_n ^ k.val :=
              Finset.sum_congr rfl fun k _ => by simp
            rw [this]; exact ha_sum
          have hf_ev : Polynomial.eval₂ K.subtype w_n f_pol = 0 := by
            simp [f_pol, qK, hwn_pow]
          rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hg_ev, hf_ev, zero_mul, zero_mul, add_zero] at he
          exact he

        have hd_deg_lt : d_pol.natDegree < ℓ := by
          have hg_deg : g.natDegree < ℓ := by
            have hle : ∀ k ≥ ℓ, g.coeff k = 0 := fun k hk => by
              dsimp only [g]; rw [finset_sum_coeff']
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : k ≠ j.val := by have := j.isLt; omega
              simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            by_contra hge
            exact hg_ne (Polynomial.leadingCoeff_eq_zero.mp (hle g.natDegree (by omega)))
          exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left g f_pol) hg_ne) hg_deg
        have hd_deg_pos : 1 ≤ d_pol.natDegree := by
          by_contra h0
          have hd0 : d_pol.natDegree = 0 := by omega
          have heq := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [heq, Polynomial.eval₂_C] at hd_root
          have hc0 : d_pol.coeff 0 = 0 := Subtype.ext hd_root
          rw [hc0, map_zero] at heq
          exact hd_monic_ne heq

        let dC : ℂ[X] := d_pol.map K.subtype
        have hdC_dvd : dC ∣ (Polynomial.X ^ ℓ - Polynomial.C (q (Fin.last n) : ℂ)) := by
          have hdvd := EuclideanDomain.gcd_dvd_right g f_pol
          have hmap := Polynomial.map_dvd K.subtype hdvd
          simpa [dC, f_pol, qK] using hmap
        have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero

        have hsplits : Polynomial.Splits dC := IsAlgClosed.splits dC
        have hdC_ne : dC ≠ 0 := by
          intro h0; exact hd_monic_ne (Polynomial.map_injective K.subtype Subtype.val_injective (by simp [dC, h0]))
        have hdC_deg : dC.natDegree = d_pol.natDegree := Polynomial.natDegree_map_eq_of_injective Subtype.val_injective d_pol
        have hroots_card : dC.roots.card = d_pol.natDegree := by
          rw [← hdC_deg]; exact hsplits.natDegree_eq_card_roots.symm
        have hfact : dC = Polynomial.C dC.leadingCoeff * (dC.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
          (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hroots_card, hdC_deg])).symm

        have hprod_roots : dC.coeff 0 = dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * dC.roots.prod := by
          have hev := congrArg (Polynomial.eval 0) hfact
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_multiset_prod] at hev
          have hneg : (dC.roots.map fun a => Polynomial.eval 0 (Polynomial.X - Polynomial.C a)).prod =
              (-1 : ℂ) ^ d_pol.natDegree * dC.roots.prod := by
            have h1 : (dC.roots.map fun a => Polynomial.eval 0 (Polynomial.X - Polynomial.C a)) =
                dC.roots.map fun a => (-1 : ℂ) * a := by
              congr 1; funext a; simp
            rw [h1, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hroots_card]
            simp
          rw [Multiset.map_map] at hev
          dsimp only [Function.comp_def] at hev
          rw [hneg] at hev; linear_combination hev

        have hroot_form : ∀ r ∈ dC.roots, ∃ t : ℕ, r = radZeta ℓ ^ t * w_n := fun r hr => by
          have hr_root : dC.IsRoot r := (Polynomial.mem_roots hdC_ne).mp hr
          rcases hdC_dvd with ⟨h, hh⟩
          have hf_r : r ^ ℓ = (q (Fin.last n) : ℂ) := by
            have := congrArg (Polynomial.eval r) hh
            simp [Polynomial.IsRoot.def.mp hr_root] at this
            exact sub_eq_zero.mp this
          have hdiv_pow : (r / w_n) ^ ℓ = 1 := by
            rw [div_pow, hf_r, hwn_pow]
            exact div_self (Nat.cast_ne_zero.mpr hqn_prime.ne_zero)

          have hmem : ∃ t : Fin ℓ, r / w_n = radZeta ℓ ^ t.val := by
            let fX : ℂ[X] := Polynomial.X ^ ℓ - 1
            have hcard_im : (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val)).card = ℓ := by
              rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
                    Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr t₁.isLt) (Finset.mem_range.mpr t₂.isLt) h)),
                  Finset.card_univ, Fintype.card_fin]
            by_contra hnot
            push Not at hnot
            have hnot_mem : r / w_n ∉ Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val) := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨t, _, ht⟩; exact hnot t ht.symm
            let S := insert (r / w_n) (Finset.univ.image (fun t : Fin ℓ => radZeta ℓ ^ t.val))
            have hS_sub : S.val ⊆ fX.roots := by
              intro z hz
              have hfX_ne : fX ≠ 0 := by
                intro h0
                have := congrArg (fun p : ℂ[X] => p.coeff ℓ) h0
                simp only [fX, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
                  Polynomial.coeff_zero, ite_true, if_neg hℓ.ne_zero, sub_zero] at this
                exact one_ne_zero this
              rw [Polynomial.mem_roots hfX_ne]
              rcases Finset.mem_insert.mp (Finset.mem_def.mpr hz) with rfl | hmem'
              · simp [fX, hdiv_pow]
              · rcases Finset.mem_image.mp hmem' with ⟨t, _, rfl⟩
                simp only [fX, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
                  Polynomial.eval_X, Polynomial.eval_one]
                rw [← pow_mul, mul_comm t.val ℓ, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
            have hle_c : S.card ≤ fX.roots.card :=
              Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
            have hroots_le := Polynomial.card_roots' fX
            have hdeg_fX : fX.natDegree ≤ ℓ := by
              have h1 := Polynomial.natDegree_sub_le (Polynomial.X ^ ℓ : ℂ[X]) (1 : ℂ[X])
              simp at h1; exact h1
            have hS_card : S.card = ℓ + 1 := by rw [Finset.card_insert_of_notMem hnot_mem, hcard_im]
            omega
          obtain ⟨t, ht⟩ := hmem
          have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
          exact ⟨t.val, (div_eq_iff hwn_ne).mp ht⟩
        have hmult_prod : ∀ (s : Multiset ℂ), (∀ r ∈ s, ∃ t : ℕ, r = radZeta ℓ ^ t * w_n) →
            ∃ S : ℕ, s.prod = radZeta ℓ ^ S * w_n ^ s.card := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; exact ⟨0, by simp⟩
          | cons r s ihs =>
            intro hr
            obtain ⟨t, ht⟩ := hr r (Multiset.mem_cons_self r s)
            obtain ⟨S, hS⟩ := ihs fun z hz => hr z (Multiset.mem_cons_of_mem hz)
            refine ⟨t + S, ?_⟩
            rw [Multiset.prod_cons, Multiset.card_cons, ht, hS, pow_add, pow_succ']; ring
        obtain ⟨S_exp, hS_prod⟩ := hmult_prod dC.roots hroot_form
        rw [hroots_card] at hS_prod

        have hwk_in_K : w_n ^ d_pol.natDegree ∈ K := by
          have hc0_K : dC.coeff 0 ∈ K := by
            dsimp only [dC]; rw [Polynomial.coeff_map]; exact (d_pol.coeff 0).property
          have hlc_K : dC.leadingCoeff ∈ K := by
            dsimp only [dC]; rw [Polynomial.leadingCoeff, hdC_deg, Polynomial.coeff_map]
            exact (d_pol.coeff d_pol.natDegree).property
          have hlc_ne : dC.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdC_ne
          have hζ_K : radZeta ℓ ^ S_exp ∈ K := K.pow_mem hK_zeta S_exp
          have hneg1_K : (-1 : ℂ) ^ d_pol.natDegree ∈ K := K.pow_mem (K.neg_mem K.one_mem) _
          have hden_K : dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp ∈ K :=
            K.mul_mem (K.mul_mem hlc_K hneg1_K) hζ_K
          have hden_ne : dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp ≠ 0 :=
            mul_ne_zero (mul_ne_zero hlc_ne (pow_ne_zero _ (by norm_num)))
              (pow_ne_zero _ (hζ.ne_zero hℓ.ne_zero))
          have hwk_eq : w_n ^ d_pol.natDegree =
              dC.coeff 0 / (dC.leadingCoeff * (-1 : ℂ) ^ d_pol.natDegree * radZeta ℓ ^ S_exp) :=
            (eq_div_iff hden_ne).mpr (by rw [hprod_roots, hS_prod]; ring)
          rw [hwk_eq]; exact K.div_mem hc0_K hden_K

        have hcop_k : Nat.Coprime d_pol.natDegree ℓ :=
          (hℓ.coprime_iff_not_dvd.mpr fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega).symm
        have hbez := Nat.gcd_eq_gcd_ab d_pol.natDegree ℓ
        rw [hcop_k.gcd_eq_one] at hbez
        set u_z : ℤ := d_pol.natDegree.gcdA ℓ
        set v_z : ℤ := d_pol.natDegree.gcdB ℓ
        have hwn_eq : w_n = (w_n ^ d_pol.natDegree) ^ u_z * (w_n ^ ℓ) ^ v_z := by
          have hwn_ne : w_n ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hqn_prime.pos) _).ne'
          rw [← zpow_natCast w_n d_pol.natDegree, ← zpow_natCast w_n ℓ, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ hwn_ne]
          have hexp : (d_pol.natDegree : ℤ) * u_z + (ℓ : ℤ) * v_z = 1 := hbez.symm
          rw [hexp, zpow_one]
        have hwn_in_K : w_n ∈ K := by
          rw [hwn_eq]
          refine K.mul_mem (K.zpow_mem hwk_in_K u_z) ?_
          rw [hwn_pow]
          exact K.zpow_mem (hK_rat (q (Fin.last n) : ℚ)) v_z
        exact hwn_not_K hwn_in_K
      intro k
      have hc := congrArg (fun p : K[X] => p.coeff k.val) hg0
      dsimp only [g] at hc
      rw [finset_sum_coeff', Polynomial.coeff_zero, Finset.sum_eq_single k] at hc
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
      · intro j _ hjk
        have hne' : k.val ≠ j.val := fun h => hjk (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne']
      · intro h; exact absurd (Finset.mem_univ k) h

    let coeffK : Fin ℓ → K := fun k =>
      ⟨evalK (fun ε' => P (Fin.snoc ε' k)), ⟨fun ε' => P (Fin.snoc ε' k), rfl⟩⟩
    have hsum_split : ∑ k : Fin ℓ, (coeffK k : ℂ) * w_n ^ k.val = 0 := by
      rw [← hsum]
      symm
      rw [sum_radIdx_succ (fun ε => evalZeta ℓ (P ε) *
        ∏ i : Fin (n + 1), (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [coeffK, evalK]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ε' _ => ?_
      rw [Fin.prod_univ_castSucc, Fin.snoc_last]
      have hprod' : ∏ x : Fin n, (((q x.castSucc : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^
          ((Fin.snoc (α := fun _ => Fin ℓ) ε' k x.castSucc).val) = W' ε' := by
        dsimp only [W', q']
        refine Finset.prod_congr rfl fun i _ => by rw [Fin.snoc_castSucc]
      rw [hprod']; dsimp only [w_n]; ring
    have hall_zero := hlin_indep_wn coeffK hsum_split
    intro ε
    have hε_eq : ε = Fin.snoc (fun i => ε i.castSucc) (ε (Fin.last n)) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    have hK0 : evalK (fun ε' => P (Fin.snoc ε' (ε (Fin.last n)))) = 0 :=
      congrArg Subtype.val (hall_zero (ε (Fin.last n)))
    have hP0 := ih hinj' hprime' (fun ε' => P (Fin.snoc ε' (ε (Fin.last n)))) hK0 (fun i => ε i.castSucc)
    rwa [← hε_eq] at hP0

theorem besicovitch_prime_root_det_ne_zero {n ℓ : ℕ} (hℓ : ℓ.Prime)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    {c : RadIdx n ℓ → ℤ} (hc : ∃ ε, c ε ≠ 0) :
    (radMat hℓ.pos q c).det ≠ 0 := by
  intro hdet0
  have hprod0 : (∏ a : RadIdx n ℓ, radEigenval q c a) = 0 := by
    rw [← radMat_det_eq_prod_complex hℓ.pos (fun i => (hprime i).pos) c, hdet0, Int.cast_zero]
  obtain ⟨a, _, ha0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hζ : IsPrimitiveRoot (radZeta ℓ) ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero

  have hpow_rep : ∀ k : ℕ, ∃ R : Fin (ℓ - 1) → ℚ, radZeta ℓ ^ k = evalZeta ℓ R ∧ R ≠ 0 := fun k => by
    have hk : k % ℓ < ℓ := Nat.mod_lt k hℓ.pos
    have hmod : radZeta ℓ ^ k = radZeta ℓ ^ (k % ℓ) := by
      have hdiv := Nat.div_add_mod k ℓ
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    rw [hmod]
    by_cases hlt : k % ℓ < ℓ - 1
    · refine ⟨fun j => if j.val = k % ℓ then 1 else 0, ?_, ?_⟩
      · dsimp only [evalZeta]
        rw [Finset.sum_eq_single ⟨k % ℓ, hlt⟩]
        · simp
        · intro j _ hne; have : j.val ≠ k % ℓ := fun h => hne (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro h0
        have := congrFun h0 ⟨k % ℓ, hlt⟩; simp at this
    · have heq : k % ℓ = ℓ - 1 := by omega
      rw [heq]; refine ⟨fun _ => -1, ?_, ?_⟩
      · dsimp only [evalZeta]
        have hgeom : (∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i) * (radZeta ℓ - 1) = 0 := by
          rw [geom_sum_mul, hζ.pow_eq_one, sub_self]
        have hsum0 : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i = 0 :=
          (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (hζ.ne_one hℓ.one_lt))
        have hsplit : ∑ i ∈ Finset.range ℓ, radZeta ℓ ^ i =
            (∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) + radZeta ℓ ^ (ℓ - 1) := by
          have h := Finset.sum_range_succ (fun i => radZeta ℓ ^ i) (ℓ - 1)
          rwa [Nat.sub_add_cancel hℓ.pos] at h
        rw [hsplit] at hsum0
        have hfin : ∑ j : Fin (ℓ - 1), ((-1 : ℚ) : ℂ) * radZeta ℓ ^ j.val =
            -(∑ i ∈ Finset.range (ℓ - 1), radZeta ℓ ^ i) := by
          rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        rw [hfin]; exact eq_neg_of_add_eq_zero_right hsum0
      · intro h0
        have := congrFun h0 ⟨0, by have := hℓ.two_le; omega⟩; norm_num at this
  let P : RadIdx n ℓ → Fin (ℓ - 1) → ℚ := fun ε j =>
    (c ε : ℚ) * (hpow_rep (∑ i : Fin n, (a i).val * (ε i).val)).choose j
  have hsum_P : (∑ ε : RadIdx n ℓ, evalZeta ℓ (P ε) *
      ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val) = 0 := by
    rw [← ha0]; dsimp only [radEigenval]
    refine Finset.sum_congr rfl fun ε _ => ?_
    have hez : evalZeta ℓ (P ε) = (c ε : ℂ) * radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) := by
      rw [(hpow_rep (∑ i : Fin n, (a i).val * (ε i).val)).choose_spec.1]
      dsimp only [evalZeta, P]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hez]
    have hprod_split : (∏ i : Fin n, (radZeta ℓ ^ (a i).val * (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ)) ^ (ε i).val) =
        radZeta ℓ ^ (∑ i : Fin n, (a i).val * (ε i).val) *
        ∏ i : Fin n, (((q i : ℝ) ^ ((1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ) ^ (ε i).val := by
      simp_rw [mul_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod_split]; ring
  have hP0 := besicovitch_zeta_linear_indep hℓ hinj hprime P hsum_P
  obtain ⟨ε₀, hε₀⟩ := hc
  have hR_ne := (hpow_rep (∑ i : Fin n, (a i).val * (ε₀ i).val)).choose_spec.2
  have h0 := hP0 ε₀
  apply hR_ne; funext j
  have hj := congrFun h0 j
  dsimp only [P] at hj
  exact (mul_eq_zero.mp hj).resolve_left (Int.cast_ne_zero.mpr hε₀)

end AbcResearch
end

-- AbcResearch.Baker.SingleExpPadicBaker
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset Polynomial

lemma padicValRat_one_add_of_valGe_one {p : ℕ} [Fact p.Prime] {e : ℚ}
    (he : ValGe p 1 e) : (1 : ℚ) + e ≠ 0 ∧ padicValRat p ((1 : ℚ) + e) = 0 := by
  by_cases he0 : e = 0
  · subst he0; simp [padicValRat.one]
  · rcases he with rfl | hev
    · exact absurd rfl he0
    · have h1_ne : (1 : ℚ) ≠ 0 := one_ne_zero
      have hlt : padicValRat p (1 : ℚ) < padicValRat p e := by
        rw [padicValRat.one]; omega
      have hne : (1 : ℚ) + e ≠ 0 := by
        intro h0
        have heq : e = -1 := by linarith
        rw [heq, padicValRat.neg, padicValRat.one] at hev
        omega
      refine ⟨hne, ?_⟩
      rw [padicValRat.add_eq_min hne h1_ne he0 hlt.ne]
      rw [min_eq_left hlt.le, padicValRat.one]

lemma valGe_div_nat_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ} {x : ℚ} {m : ℕ}
    (hx : ValGe p k x) (hm : ¬ p ∣ m) : ValGe p k (x / (m : ℚ)) := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have h := valGe_div_nat (p := p) hm0 hx
  have hmult0 : padicValNat p m = 0 := padicValNat.eq_zero_of_not_dvd hm
  rw [hmult0] at h
  simpa using h

private lemma finset_sum_coeff_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.coeff_add, ih]

private lemma eval_finset_sum_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.eval_add, ih]

noncomputable def truncExpPoly (S : ℕ) (u v : ℚ) : ℚ[X] :=
  ∑ k ∈ Finset.range S,
    Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k

lemma truncExpPoly_coeff_eq_zero (S : ℕ) (u v : ℚ) {k : ℕ} (hk : S ≤ k) :
    (truncExpPoly S u v).coeff k = 0 := by
  dsimp only [truncExpPoly]
  rw [finset_sum_coeff_rat]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj_lt : j < S := Finset.mem_range.mp hj
  rw [Polynomial.coeff_C_mul]
  have hdeg : ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree < k := by
    have h1 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree
        ≤ j * (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree :=
          Polynomial.natDegree_pow_le
      _ ≤ j * 1 := Nat.mul_le_mul_left j h1
      _ = j := mul_one j
      _ < k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

lemma truncExpPoly_eval (S : ℕ) (u v x : ℚ) :
    (truncExpPoly S u v).eval x = truncExp S (u * x + v) := by
  dsimp only [truncExpPoly, truncExp]
  rw [eval_finset_sum_rat]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]
  ring

lemma truncExpPoly_comp_shift_coeff (S : ℕ) (u v m : ℚ) {t : ℕ} (ht : t ≤ S) :
    ((truncExpPoly S u v).comp (Polynomial.X + Polynomial.C m)).coeff t =
      truncExp (S - t) (u * m + v) * (u ^ t / (t.factorial : ℚ)) := by
  dsimp only [truncExpPoly]
  rw [Polynomial.sum_comp, finset_sum_coeff_rat]
  have hterm : ∀ k : ℕ,
      ((Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
        (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
          (Polynomial.X + Polynomial.C m)).coeff t =
      if t ≤ k then
        ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ))
      else 0 := fun k => by
    have hcomp :
        (Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
            (Polynomial.X + Polynomial.C m) =
        Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
          (Polynomial.C u * Polynomial.X + Polynomial.C (u * m + v)) ^ k := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.X_comp]
      congr 2
      rw [mul_add, ← Polynomial.C_mul, add_assoc, ← Polynomial.C_add]
    rw [hcomp, Polynomial.coeff_C_mul, add_pow, finset_sum_coeff_rat]
    have hsum_eq :
        ∑ r ∈ Finset.range (k + 1),
          ((Polynomial.C u * Polynomial.X) ^ r *
            Polynomial.C (u * m + v) ^ (k - r) * ((k.choose r : ℕ) : ℚ[X])).coeff t =
        if t ≤ k then
          u ^ t * (u * m + v) ^ (k - t) * (k.choose t : ℚ)
        else 0 := by
      split_ifs with htk
      · rw [Finset.sum_eq_single t]
        · rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          have hrew : Polynomial.C (u ^ t) * Polynomial.X ^ t *
              Polynomial.C ((u * m + v) ^ (k - t)) * Polynomial.C (k.choose t : ℚ) =
              Polynomial.C (u ^ t * (u * m + v) ^ (k - t) * (k.choose t : ℚ)) *
                Polynomial.X ^ t := by
            simp only [map_mul]; ring
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro r _ hrt
          rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
          have hrew : Polynomial.C (u ^ r) * Polynomial.X ^ r *
              Polynomial.C ((u * m + v) ^ (k - r)) * Polynomial.C (k.choose r : ℚ) =
              Polynomial.C (u ^ r * (u * m + v) ^ (k - r) * (k.choose r : ℚ)) *
                Polynomial.X ^ r := by
            simp only [map_mul]; ring
          rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrt.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · refine Finset.sum_eq_zero fun r hr => ?_
        have hrt : t ≠ r := by have := Finset.mem_range.mp hr; omega
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
        have hrew : Polynomial.C (u ^ r) * Polynomial.X ^ r *
            Polynomial.C ((u * m + v) ^ (k - r)) * Polynomial.C (k.choose r : ℚ) =
            Polynomial.C (u ^ r * (u * m + v) ^ (k - r) * (k.choose r : ℚ)) *
              Polynomial.X ^ r := by
          simp only [map_mul]; ring
        rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hrt, mul_zero]
    rw [hsum_eq]
    split_ifs with htk
    · have hch : (k.choose t : ℚ) * (t.factorial : ℚ) * ((k - t).factorial : ℚ) =
          (k.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk
      have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have ht_ne : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hkt_ne : ((k - t).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - t))
      field_simp [hk_ne, ht_ne, hkt_ne]
      linear_combination u ^ t * (u * m + v) ^ (k - t) * hch
    · rw [mul_zero]
  have h1 : ∑ k ∈ Finset.range S,
      ((Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) *
        (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k).comp
          (Polynomial.X + Polynomial.C m)).coeff t =
      ∑ k ∈ Finset.Ico t S,
        ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
    calc ∑ k ∈ Finset.range S, _
        = ∑ k ∈ Finset.range S, if t ≤ k then
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ))
          else 0 := Finset.sum_congr rfl fun k _ => hterm k
      _ = ∑ k ∈ (Finset.range S).filter (fun k => t ≤ k),
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
          rw [Finset.sum_filter]
      _ = ∑ k ∈ Finset.Ico t S,
            ((u * m + v) ^ (k - t) / ((k - t).factorial : ℚ)) * (u ^ t / (t.factorial : ℚ)) := by
          congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1]
  dsimp only [truncExp]
  rw [Finset.sum_mul]
  refine Finset.sum_nbij (fun k => k - t) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at heq; omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨j + t, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
  · intro k _; rfl

def monomProd {n : ℕ} (q : Fin n → ℕ) (lam : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, q i ^ (lam i)

def etaCoord {d : ℕ} (b : Fin (d + 1) → ℤ) (lam : Fin (d + 1) → ℕ) (j : Fin d) : ℤ :=
  b (Fin.last d) * (lam j.castSucc : ℤ) - b j.castSucc * (lam (Fin.last d) : ℤ)

end AbcResearch
end

-- AbcResearch.Core.SignedQuadraticBesicovitch
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset Matrix Polynomial

private lemma sqb_finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa using map_sum (Polynomial.lcoeff ℚ n) f s

private lemma sqb_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma sqb_eval_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (x : ℚ) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x :=
  map_prod (Polynomial.evalRingHom x) f s

private lemma sqb_mult_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (hab : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (dvd_trans (sun_pow_padicValNat_dvd p a) hab)

lemma zsqrtd_int_dvd_iff {g m : ℤ} {z : Zsqrtd g} :
    ((m : Zsqrtd g) ∣ z) ↔ (m ∣ z.re ∧ m ∣ z.im) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨⟨w.re, ?_⟩, ⟨w.im, ?_⟩⟩
    · have := congrArg Zsqrtd.re hw; simpa [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using this
    · have := congrArg Zsqrtd.im hw; simpa [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using this
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, ha, hb]

theorem exists_quad_nonresidue_nat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : ℕ, ¬ p ∣ g ∧ ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; exact hp2
  obtain ⟨a, ha_nsq⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨a.val, ?_, ?_⟩
  · intro hd
    have ha0 : a = 0 := by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val p).mpr hd
    exact ha_nsq (ha0 ▸ ⟨0, by ring⟩)
  · intro x hx
    rw [ZMod.natCast_zmod_val] at hx
    exact ha_nsq ⟨x, by rw [← hx, sq]⟩

lemma dvd_re_im_of_dvd_norm_zsqrtd {p g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p)) {u : Zsqrtd (g : ℤ)}
    (hd : (p : ℤ) ∣ (u.re ^ 2 - (g : ℤ) * u.im ^ 2)) :
    (p : ℤ) ∣ u.re ∧ (p : ℤ) ∣ u.im := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hmod : ((u.re : ZMod p) ^ 2 - (g : ZMod p) * (u.im : ZMod p) ^ 2) = 0 := by
    have h0 : ((u.re ^ 2 - (g : ℤ) * u.im ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0; exact h0
  have him0 : (u.im : ZMod p) = 0 := by
    by_contra hne
    have hsq : ((u.re : ZMod p) * (u.im : ZMod p)⁻¹) ^ 2 = (g : ZMod p) := by
      have h1 : (u.re : ZMod p) ^ 2 = (g : ZMod p) * (u.im : ZMod p) ^ 2 := sub_eq_zero.mp hmod
      rw [mul_pow, h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
    exact hg_nsq _ hsq
  have hre0 : (u.re : ZMod p) = 0 := by
    rw [him0] at hmod
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero] at hmod
    exact eq_zero_of_pow_eq_zero hmod
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hre0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp him0⟩

theorem zsqrtd_sq_sub_dvd_pow {p M g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {u v : Zsqrtd (g : ℤ)}
    (hsq : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2))
    (hnot : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v)) :
    (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (u - v) := by
  set w : Zsqrtd (g : ℤ) := u + v
  set N : ℤ := w.re ^ 2 - (g : ℤ) * w.im ^ 2
  have hN_ndvd : ¬ (p : ℤ) ∣ N := fun hNd => by
    have ⟨h1, h2⟩ := dvd_re_im_of_dvd_norm_zsqrtd hp hg_nsq hNd
    exact hnot (zsqrtd_int_dvd_iff.mpr ⟨h1, h2⟩)
  have hmul_star : w * star w = (N : Zsqrtd (g : ℤ)) := by
    have hw_eq : w = ⟨w.re, w.im⟩ := rfl
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_intCast, hw_eq, Zsqrtd.star_mk]
      dsimp only [N]; ring
    · rw [Zsqrtd.im_mul, Zsqrtd.im_intCast, hw_eq, Zsqrtd.star_mk]
      dsimp only; ring
  have hN_dvd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ ((N : Zsqrtd (g : ℤ)) * (u - v)) := by
    have heq : (N : Zsqrtd (g : ℤ)) * (u - v) = star w * (u ^ 2 - v ^ 2) := by
      rw [← hmul_star]; dsimp only [w]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hsq _
  rw [zsqrtd_int_dvd_iff] at hN_dvd ⊢
  have hcop : IsCoprime ((p : ℤ) ^ M) N := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop1 : IsCoprime (p : ℤ) N := hp_int.coprime_iff_not_dvd.mpr hN_ndvd
    exact hcop1.pow_left
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
    zero_mul, add_zero, mul_zero] at hN_dvd
  exact ⟨hcop.dvd_of_dvd_mul_left hN_dvd.1, hcop.dvd_of_dvd_mul_left hN_dvd.2⟩

theorem zsqrtd_sq_eq_mod_prime_cases {p g : ℕ} (hp : p.Prime)
    (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {u v : Zsqrtd (g : ℤ)}
    (h : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2)) :
    ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u - v) ∨ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v) := by
  by_cases hplus : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (u + v)
  · exact Or.inr hplus
  · left
    have h1 : (((p : ℤ) ^ (1 : ℕ) : ℤ) : Zsqrtd (g : ℤ)) ∣ (u ^ 2 - v ^ 2) := by
      simpa only [pow_one] using h
    simpa only [pow_one] using zsqrtd_sq_sub_dvd_pow hp hg_nsq h1 hplus

lemma exists_int_sq_root_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) (hsq : IsSquare (a : ZMod p)) :
    ∀ M : ℕ, 1 ≤ M → ∃ r : ℤ, ¬ (p : ℤ) ∣ r ∧ ((p : ℤ) ^ M) ∣ (r ^ 2 - a) := by
  have : Fact p.Prime := ⟨hp⟩
  intro M hM
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      obtain ⟨y, hy⟩ := hsq
      refine ⟨(y.val : ℤ), ?_, ?_⟩
      · intro hr
        have hy0 : y = 0 := by
          rw [← ZMod.natCast_zmod_val y]
          have h1 : ((y.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr
          simpa using h1
        rw [hy0, mul_zero] at hy
        exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hy)
      · rw [pow_one]
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast; rw [ZMod.natCast_zmod_val, sq, ← hy, sub_self]
    · obtain ⟨r, hr_ndvd, hr_dvd⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := hr_dvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h2 =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2))
      have h2r_ndvd : ¬ (p : ℤ) ∣ (2 * r) := fun h =>
        (hp_int.dvd_or_dvd h).elim h2_ndvd hr_ndvd
      have hcop : IsCoprime (2 * r) (p : ℤ) := (hp_int.coprime_iff_not_dvd.mpr h2r_ndvd).symm
      obtain ⟨u, v, huv⟩ := hcop
      set t : ℤ := -q * u
      refine ⟨r + t * (p : ℤ) ^ k, ?_, ?_⟩
      · intro hdiv
        have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
        have : (p : ℤ) ∣ r := by
          have heq : r = (r + t * (p : ℤ) ^ k) - t * (p : ℤ) ^ k := by ring
          rw [heq]; exact dvd_sub hdiv (dvd_mul_of_dvd_right hpk t)
        exact hr_ndvd this
      · have hcalc : (r + t * (p : ℤ) ^ k) ^ 2 - a =
            (p : ℤ) ^ (k + 1) * (q * v + t ^ 2 * (p : ℤ) ^ (k - 1)) := by
          have hpk1 : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ _ k
          have hpk2 : (p : ℤ) ^ (2 * k) = (p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1) := by
            rw [← pow_add]; congr 1; omega
          have h2k : ((p : ℤ) ^ k) ^ 2 = (p : ℤ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
          have hq2rt : q + 2 * r * t = q * (p : ℤ) * v := by
            dsimp only [t]
            have h1 : 1 - 2 * r * u = (p : ℤ) * v := by linarith only [huv]
            calc q + 2 * r * (-q * u) = q * (1 - 2 * r * u) := by ring
              _ = q * ((p : ℤ) * v) := by rw [h1]
              _ = q * (p : ℤ) * v := by ring
          calc (r + t * (p : ℤ) ^ k) ^ 2 - a
              = (r ^ 2 - a) + 2 * r * t * (p : ℤ) ^ k + t ^ 2 * ((p : ℤ) ^ k) ^ 2 := by ring
            _ = (p : ℤ) ^ k * (q + 2 * r * t) + t ^ 2 * (p : ℤ) ^ (2 * k) := by rw [hq, h2k]; ring
            _ = (p : ℤ) ^ k * (q * (p : ℤ) * v) + t ^ 2 * ((p : ℤ) ^ (k + 1) * (p : ℤ) ^ (k - 1)) := by
                rw [hq2rt, hpk2]
            _ = (p : ℤ) ^ (k + 1) * (q * v + t ^ 2 * (p : ℤ) ^ (k - 1)) := by rw [hpk1]; ring
        exact ⟨q * v + t ^ 2 * (p : ℤ) ^ (k - 1), hcalc⟩

theorem exists_zsqrtd_sq_root_mod {p M g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hM : 1 ≤ M)
    (hg_ndvd : ¬ p ∣ g) (hg_nsq : ∀ x : ZMod p, x ^ 2 ≠ (g : ZMod p))
    {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃ r : Zsqrtd (g : ℤ),
      ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r ∧
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r ^ 2 - (a : Zsqrtd (g : ℤ))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hsq : IsSquare (a : ZMod p)
  · obtain ⟨r, hr_ndvd, hr_dvd⟩ := exists_int_sq_root_mod hp hp2 ha hsq M hM
    refine ⟨(r : Zsqrtd (g : ℤ)), ?_, ?_⟩
    · intro hd; rw [zsqrtd_int_dvd_iff] at hd; exact hr_ndvd (by simpa [Zsqrtd.re_intCast] using hd.1)
    · rw [zsqrtd_int_dvd_iff]
      refine ⟨?_, by simp [sq, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]⟩
      simpa [sq, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using hr_dvd
  · have ha0 : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    have hg0 : ((g : ℤ) : ZMod p) ≠ 0 := fun h0 => by
      have : p ∣ g := Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (g : ℤ) p).mp h0)
      exact hg_ndvd this
    have hag0 : ((a * (g : ℤ) : ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero ha0 hg0
    have hleg_a : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
    have hg_nsq' : ¬ IsSquare (((g : ℤ) : ZMod p)) := by
      rintro ⟨x, hx⟩; exact hg_nsq x (by rw [sq, ← hx]; push_cast; rfl)
    have hleg_g : legendreSym p (g : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hg_nsq'
    have hag_sq : IsSquare ((a * (g : ℤ) : ℤ) : ZMod p) := by
      rw [← legendreSym.eq_one_iff p hag0, legendreSym.mul, hleg_a, hleg_g]; norm_num
    have hag_ndvd : ¬ (p : ℤ) ∣ (a * (g : ℤ)) := fun h =>
      hag0 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
    obtain ⟨r, hr_ndvd, hr_dvd⟩ := exists_int_sq_root_mod hp hp2 hag_ndvd hag_sq M hM
    have hcop_g : IsCoprime (g : ℤ) ((p : ℤ) ^ M) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hg_int : ¬ (p : ℤ) ∣ (g : ℤ) := fun h => hg_ndvd (Int.ofNat_dvd.mp h)
      exact (hp_int.coprime_iff_not_dvd.mpr hg_int).symm.pow_right
    obtain ⟨ginv, w, hgw⟩ := hcop_g
    have hginv_ndvd : ¬ (p : ℤ) ∣ ginv := fun hd => by
      have hpk : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self _ (by omega)
      have h1 : (p : ℤ) ∣ 1 := by
        rw [← hgw]; exact dvd_add (dvd_mul_of_dvd_left hd (g : ℤ)) (dvd_mul_of_dvd_right hpk w)
      exact (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one h1)
    refine ⟨⟨0, r * ginv⟩, ?_, ?_⟩
    · intro hd; rw [zsqrtd_int_dvd_iff] at hd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      exact (hp_int.dvd_or_dvd hd.2).elim hr_ndvd hginv_ndvd
    · rw [zsqrtd_int_dvd_iff]
      refine ⟨?_, by simp [sq, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]⟩
      simp only [sq, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_intCast, zero_mul, zero_add]
      have hgg : ((p : ℤ) ^ M) ∣ ((g : ℤ) * ginv - 1) := ⟨-w, by linarith only [hgw]⟩
      have hrew : (g : ℤ) * (r * ginv) * (r * ginv) - a =
          (r ^ 2 - a * (g : ℤ)) * ((g : ℤ) * ginv ^ 2) +
          a * ((g : ℤ) * ginv + 1) * ((g : ℤ) * ginv - 1) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left hr_dvd _) (dvd_mul_of_dvd_right hgg _)

abbrev SignedIdx (n : ℕ) := Fin 2 × (Fin n → Fin 2)

def signedXor {n : ℕ} (a b : SignedIdx n) : SignedIdx n :=
  (⟨(a.1.val + b.1.val) % 2, Nat.mod_lt _ (by norm_num)⟩,
   fun j => ⟨((a.2 j).val + (b.2 j).val) % 2, Nat.mod_lt _ (by norm_num)⟩)

lemma signedXor_self_right {n : ℕ} (a b : SignedIdx n) :
    signedXor (signedXor a b) b = a := by
  ext j
  · simp only [signedXor]; omega
  · simp only [signedXor]; omega

def signedXorEquiv {n : ℕ} (b : SignedIdx n) : SignedIdx n ≃ SignedIdx n where
  toFun a := signedXor a b
  invFun a := signedXor a b
  left_inv a := signedXor_self_right a b
  right_inv a := signedXor_self_right a b

def signedRadMat {n : ℕ} (q : Fin n → ℕ) (c : SignedIdx n → ℤ) :
    Matrix (SignedIdx n) (SignedIdx n) ℤ :=
  fun row col =>
    let α := signedXor row col
    let signCarry : ℤ := if α.1.val = 1 ∧ col.1.val = 1 then -1 else 1
    let radCarry : ℤ := ∏ j : Fin n, if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1
    c α * signCarry * radCarry

lemma signedRadMat_vecMul_ring {n : ℕ} {R : Type*} [CommRing R]
    (q : Fin n → ℕ) (c : SignedIdx n → ℤ)
    (r_neg : R) (r : Fin n → R)
    (hr_neg : r_neg ^ 2 = -1) (hr : ∀ j : Fin n, r j ^ 2 = (q j : R))
    (col : SignedIdx n) :
    let v : SignedIdx n → R := fun α => r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val
    ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : R) =
      (∑ α : SignedIdx n, (c α : R) * v α) * v col := by
  intro v
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (signedXorEquiv col) _ _ fun row => ?_
  dsimp only [signedXorEquiv, Equiv.coe_fn_mk, signedRadMat, v]
  set α := signedXor row col
  have hrow_eq : row = signedXor α col := (signedXor_self_right row col).symm
  have hsign : r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R) =
      r_neg ^ α.1.val * r_neg ^ col.1.val := by
    have h1 : row.1.val = (α.1.val + col.1.val) % 2 := by
      have := congrArg (fun x : SignedIdx n => x.1.val) hrow_eq; simpa [signedXor] using this
    have hα_cases : α.1.val = 0 ∨ α.1.val = 1 := by omega
    have hc_cases : col.1.val = 0 ∨ col.1.val = 1 := by omega
    rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc <;>
      simp [h1, hα, hc, hr_neg, ← sq]
  have hrad : (∏ j : Fin n, r j ^ (row.2 j).val) *
      (∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R)) =
      (∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : (row.2 j).val = ((α.2 j).val + (col.2 j).val) % 2 := by
      have := congrArg (fun x : SignedIdx n => (x.2 j).val) hrow_eq; simpa [signedXor] using this
    have hα_cases : (α.2 j).val = 0 ∨ (α.2 j).val = 1 := by omega
    have hc_cases : (col.2 j).val = 0 ∨ (col.2 j).val = 1 := by omega
    rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc <;>
      simp [hj, hα, hc, hr j, ← sq]
  simp only [Int.cast_mul, Int.cast_prod]
  calc r_neg ^ row.1.val * (∏ j : Fin n, r j ^ (row.2 j).val) *
        ((c α : R) * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R) *
          ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R))
      = (c α : R) *
        (r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : R)) *
        ((∏ j : Fin n, r j ^ (row.2 j).val) *
          ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : R)) := by ring
    _ = (c α : R) * (r_neg ^ α.1.val * r_neg ^ col.1.val) *
        ((∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val)) := by rw [hsign, hrad]
    _ = (c α : R) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val) *
        (r_neg ^ col.1.val * ∏ j : Fin n, r j ^ (col.2 j).val) := by ring

theorem signedRadMat_padic_dvd {n p M g : ℕ}
    {q : Fin n → ℕ} {c : SignedIdx n → ℤ}
    {r_neg : Zsqrtd (g : ℤ)} {r : Fin n → Zsqrtd (g : ℤ)}
    (hr_neg : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_neg ^ 2 - (-1 : Zsqrtd (g : ℤ))))
    (hr : ∀ j : Fin n, (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r j ^ 2 - (q j : Zsqrtd (g : ℤ))))
    (hsum : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
      ∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val)) :
    ((p : ℤ) ^ M) ∣ (signedRadMat q c).det := by
  set P : Zsqrtd (g : ℤ) := (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ))
  let v : SignedIdx n → Zsqrtd (g : ℤ) := fun α => r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val
  have hcol : ∀ col : SignedIdx n,
      P ∣ ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ)) := by
    intro col
    have hdiff : P ∣ ((∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ))) -
        (∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * v α) * v col) := by
      rw [Finset.sum_mul]
      have hreidx : ∑ row : SignedIdx n, v row * ((signedRadMat q c row col : ℤ) : Zsqrtd (g : ℤ)) =
          ∑ α : SignedIdx n, v (signedXor α col) * ((signedRadMat q c (signedXor α col) col : ℤ) : Zsqrtd (g : ℤ)) :=
        Fintype.sum_equiv (signedXorEquiv col) _ _ fun row => by
          dsimp only [signedXorEquiv, Equiv.coe_fn_mk]
          rw [signedXor_self_right]
      rw [hreidx, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun α _ => ?_
      set row := signedXor α col
      have hα_eq : signedXor row col = α := signedXor_self_right α col
      have hsign : P ∣ (r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) -
          r_neg ^ α.1.val * r_neg ^ col.1.val) := by
        have h1 : row.1.val = (α.1.val + col.1.val) % 2 := rfl
        have hα_cases : α.1.val = 0 ∨ α.1.val = 1 := by omega
        have hc_cases : col.1.val = 0 ∨ col.1.val = 1 := by omega
        rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc
        · simp [h1, hα, hc]
        · simp [h1, hα, hc]
        · simp [h1, hα, hc]
        · simp only [h1, hα, hc, and_self, ↓reduceIte, show (1 + 1) % 2 = 0 by norm_num, pow_zero,
            pow_one, one_mul, Int.cast_neg, Int.cast_one]
          have hrew : (-1 : Zsqrtd (g : ℤ)) - r_neg * r_neg = -(r_neg ^ 2 - (-1 : Zsqrtd (g : ℤ))) := by ring
          rw [hrew]; exact dvd_neg.mpr hr_neg
      have hrad : P ∣ ((∏ j : Fin n, r j ^ (row.2 j).val) *
          (∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) -
          (∏ j : Fin n, r j ^ (α.2 j).val) * (∏ j : Fin n, r j ^ (col.2 j).val)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hterm : ∀ j : Fin n,
            P ∣ (r j ^ (row.2 j).val *
              ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) -
              r j ^ (α.2 j).val * r j ^ (col.2 j).val) := fun j => by
          have hj : (row.2 j).val = ((α.2 j).val + (col.2 j).val) % 2 := rfl
          have hα_cases : (α.2 j).val = 0 ∨ (α.2 j).val = 1 := by omega
          have hc_cases : (col.2 j).val = 0 ∨ (col.2 j).val = 1 := by omega
          rcases hα_cases with hα | hα <;> rcases hc_cases with hc | hc
          · simp [hj, hα, hc]
          · simp [hj, hα, hc]
          · simp [hj, hα, hc]
          · simp only [hj, hα, hc, and_self, ↓reduceIte, show (1 + 1) % 2 = 0 by norm_num, pow_zero,
              pow_one, one_mul, Int.cast_natCast]
            have hrew : (q j : Zsqrtd (g : ℤ)) - r j * r j = -(r j ^ 2 - (q j : Zsqrtd (g : ℤ))) := by ring
            rw [hrew]; exact dvd_neg.mpr (hr j)
        have hprod_dvd : ∀ s : Finset (Fin n),
            ∀ (f₁ f₂ : Fin n → Zsqrtd (g : ℤ)), (∀ j ∈ s, P ∣ (f₁ j - f₂ j)) →
              P ∣ ((∏ j ∈ s, f₁ j) - (∏ j ∈ s, f₂ j)) := fun s f₁ f₂ hf => by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
            have hrew : f₁ x * ∏ j ∈ s, f₁ j - f₂ x * ∏ j ∈ s, f₂ j =
                (f₁ x - f₂ x) * ∏ j ∈ s, f₁ j + f₂ x * ((∏ j ∈ s, f₁ j) - ∏ j ∈ s, f₂ j) := by ring
            rw [hrew]
            exact dvd_add (dvd_mul_of_dvd_left (hf x (Finset.mem_insert_self x s)) _)
              (dvd_mul_of_dvd_right (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) _)
        exact hprod_dvd Finset.univ _ _ fun j _ => hterm j
      dsimp only [signedRadMat, v]
      rw [hα_eq]
      simp only [Int.cast_mul, Int.cast_prod]
      set S₁ := r_neg ^ row.1.val * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
      set S₂ := r_neg ^ α.1.val * r_neg ^ col.1.val
      set R₁ := (∏ j : Fin n, r j ^ (row.2 j).val) *
        ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
      set R₂ := (∏ j : Fin n, r j ^ (α.2 j).val) * ∏ j : Fin n, r j ^ (col.2 j).val
      have hrew : r_neg ^ row.1.val * (∏ j : Fin n, r j ^ (row.2 j).val) *
          ((c α : Zsqrtd (g : ℤ)) * ((if α.1.val = 1 ∧ col.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ)) *
            ∏ j : Fin n, ((if (α.2 j).val = 1 ∧ (col.2 j).val = 1 then (q j : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) -
          (c α : Zsqrtd (g : ℤ)) * (r_neg ^ α.1.val * ∏ j : Fin n, r j ^ (α.2 j).val) *
            (r_neg ^ col.1.val * ∏ j : Fin n, r j ^ (col.2 j).val) =
          (c α : Zsqrtd (g : ℤ)) * ((S₁ - S₂) * R₁ + S₂ * (R₁ - R₂)) := by
        dsimp only [S₁, S₂, R₁, R₂]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hsign R₁) (dvd_mul_of_dvd_right hrad S₂)) _
    have hprod_sum : P ∣ ((∑ α : SignedIdx n, (c α : Zsqrtd (g : ℤ)) * v α) * v col) :=
      dvd_mul_of_dvd_left hsum (v col)
    have hadd := dvd_add hdiff hprod_sum
    simpa only [sub_add_cancel] using hadd
  let M_mat : Matrix (SignedIdx n) (SignedIdx n) (Zsqrtd (g : ℤ)) :=
    (signedRadMat q c).map (Int.cast : ℤ → Zsqrtd (g : ℤ))
  let idx0 : SignedIdx n := (⟨0, by norm_num⟩, fun _ => ⟨0, by norm_num⟩)
  have hmul_adj : ∑ col : SignedIdx n,
      (∑ row : SignedIdx n, v row * M_mat row col) * M_mat.adjugate col idx0 =
      M_mat.det * v idx0 := by
    calc ∑ col : SignedIdx n, (∑ row : SignedIdx n, v row * M_mat row col) * M_mat.adjugate col idx0
        = ∑ row : SignedIdx n, v row * ∑ col : SignedIdx n, M_mat row col * M_mat.adjugate col idx0 := by
            simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ row : SignedIdx n, v row * (M_mat * M_mat.adjugate) row idx0 := rfl
      _ = ∑ row : SignedIdx n, v row * (M_mat.det • (1 : Matrix (SignedIdx n) (SignedIdx n) (Zsqrtd (g : ℤ)))) row idx0 := by
            rw [Matrix.mul_adjugate]
      _ = M_mat.det * v idx0 := by
            simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
  have hdet_dvd_zsqrtd : P ∣ M_mat.det := by
    have hv0 : v idx0 = 1 := by simp [v, idx0]
    have hdiv : P ∣ (M_mat.det * v idx0) := by
      rw [← hmul_adj]
      exact Finset.dvd_sum fun col _ => dvd_mul_of_dvd_left (hcol col) _
    rwa [hv0, mul_one] at hdiv
  have hdet_map : M_mat.det = ((signedRadMat q c).det : Zsqrtd (g : ℤ)) := by
    dsimp only [M_mat]
    exact ((Int.castRingHom (Zsqrtd (g : ℤ))).map_det (signedRadMat q c)).symm
  rw [hdet_map] at hdet_dvd_zsqrtd
  rw [zsqrtd_int_dvd_iff] at hdet_dvd_zsqrtd
  simpa [Zsqrtd.re_intCast] using hdet_dvd_zsqrtd.1

noncomputable def signedRadEigenval {n : ℕ} (q : Fin n → ℕ) (c : SignedIdx n → ℤ)
    (s : SignedIdx n) : ℂ :=
  ∑ α : SignedIdx n,
    (c α : ℂ) *
      ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
        ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val))

theorem signedRadMat_det_eq_prod_complex {n : ℕ} {q : Fin n → ℕ}
    (hq_pos : ∀ j : Fin n, 0 < q j) (c : SignedIdx n → ℤ) :
    ((signedRadMat q c).det : ℂ) = ∏ s : SignedIdx n, signedRadEigenval q c s := by
  let H : Matrix (SignedIdx n) (SignedIdx n) ℂ := fun s α =>
    (-1 : ℂ) ^ (s.1.val * α.1.val + ∑ j : Fin n, (s.2 j).val * (α.2 j).val)
  let D : SignedIdx n → ℂ := fun α =>
    Complex.I ^ α.1.val * ∏ j : Fin n, (Real.sqrt (q j : ℝ) : ℂ) ^ (α.2 j).val
  let Ψ : Matrix (SignedIdx n) (SignedIdx n) ℂ := H * Matrix.diagonal D
  have hΨ_entry : ∀ s α : SignedIdx n,
      Ψ s α = (((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
        ∏ j : Fin n, (((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ (α.2 j).val) := by
    intro s α
    dsimp only [Ψ]
    rw [Matrix.mul_diagonal]
    dsimp only [H, D]
    simp_rw [mul_pow]
    rw [← pow_mul, Finset.prod_mul_distrib]
    have hprod_neg : ∏ j : Fin n, ((-1 : ℂ) ^ (s.2 j).val) ^ (α.2 j).val =
        (-1 : ℂ) ^ (∑ j : Fin n, (s.2 j).val * (α.2 j).val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => (pow_mul (-1 : ℂ) _ _).symm
    rw [hprod_neg, pow_add]; ring
  let M_C : Matrix (SignedIdx n) (SignedIdx n) ℂ :=
    (signedRadMat q c).map (Int.cast : ℤ → ℂ)
  have hdiag : Ψ * M_C = Matrix.diagonal (signedRadEigenval q c) * Ψ := by
    ext s col
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [M_C, Matrix.map_apply]
    have hsq_neg : ((-1 : ℂ) ^ s.1.val * Complex.I) ^ 2 = -1 := by
      rw [mul_pow, ← pow_mul, mul_comm s.1.val 2, pow_mul]
      norm_num [Complex.I_sq]
    have hsq_q : ∀ j : Fin n, ((-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) ^ 2 = (q j : ℂ) := by
      intro j
      rw [mul_pow, ← pow_mul, mul_comm (s.2 j).val 2, pow_mul]
      have hsqrt : ((Real.sqrt (q j : ℝ) : ℂ)) ^ 2 = (q j : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      rw [hsqrt]; norm_num
    have heig := signedRadMat_vecMul_ring q c ((-1 : ℂ) ^ s.1.val * Complex.I)
      (fun j => (-1 : ℂ) ^ (s.2 j).val * (Real.sqrt (q j : ℝ) : ℂ)) hsq_neg hsq_q col
    simp_rw [hΨ_entry]
    simpa only [signedRadEigenval] using heig
  have hHH : H * Hᵀ = ((2 : ℂ) ^ (n + 1)) • (1 : Matrix (SignedIdx n) (SignedIdx n) ℂ) := by
    ext s t
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hentry : ∑ α : SignedIdx n, H s α * Hᵀ α t =
        (∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + t.1.val) * δ.val)) *
          ∏ j : Fin n, (∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j).val + (t.2 j).val) * e.val)) := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Matrix.transpose_apply]
      dsimp only [H]
      rw [← pow_add, Finset.prod_pow_eq_pow_sum, ← pow_add]
      congr 1
      have hsum_eq : ∑ j : Fin n, ((s.2 j).val + (t.2 j).val) * (ε j).val =
          (∑ j : Fin n, (s.2 j).val * (ε j).val) + ∑ j : Fin n, (t.2 j).val * (ε j).val := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => add_mul _ _ _
      rw [hsum_eq]; ring
    rw [hentry]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, mul_one]
      have h1 : ∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + s.1.val) * δ.val) = 2 := by
        rw [Fin.sum_univ_two]
        have hev : ((-1 : ℂ) ^ (s.1.val + s.1.val)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simp only [Fin.val_zero, mul_zero, pow_zero, Fin.val_one, mul_one, hev]
        norm_num
      have h2 : ∀ j : Fin n, ∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j).val + (s.2 j).val) * e.val) = 2 := by
        intro j; rw [Fin.sum_univ_two]
        have hev : ((-1 : ℂ) ^ ((s.2 j).val + (s.2 j).val)) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        simp only [Fin.val_zero, mul_zero, pow_zero, Fin.val_one, mul_one, hev]
        norm_num
      simp [h1, h2, pow_succ, mul_comm]
    · simp only [hst, ↓reduceIte, mul_zero]
      by_cases h1 : s.1 ≠ t.1
      · have hzero : ∑ δ : Fin 2, (-1 : ℂ) ^ ((s.1.val + t.1.val) * δ.val) = 0 := by
          rw [Fin.sum_univ_two]
          have hsum1 : s.1.val + t.1.val = 1 := by
            have := s.1.isLt; have := t.1.isLt
            have hne : s.1.val ≠ t.1.val := fun h => h1 (Fin.ext h)
            omega
          simp [hsum1]
        rw [hzero, zero_mul]
      · push Not at h1
        have h2 : ∃ j : Fin n, s.2 j ≠ t.2 j := by
          by_contra hall; push Not at hall
          exact hst (Prod.ext h1 (funext hall))
        obtain ⟨j₀, hj₀⟩ := h2
        have hzero : ∑ e : Fin 2, (-1 : ℂ) ^ (((s.2 j₀).val + (t.2 j₀).val) * e.val) = 0 := by
          rw [Fin.sum_univ_two]
          have hsum1 : (s.2 j₀).val + (t.2 j₀).val = 1 := by
            have := (s.2 j₀).isLt; have := (t.2 j₀).isLt
            have hne : (s.2 j₀).val ≠ (t.2 j₀).val := fun h => hj₀ (Fin.ext h)
            omega
          simp [hsum1]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]
  have hH_det_ne : H.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hHH
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
    have hne : ((2 : ℂ) ^ (n + 1)) ^ Fintype.card (SignedIdx n) ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (by norm_num))
    exact hne hdet.symm
  have hD_det_ne : (Matrix.diagonal D).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun α _ => ?_
    dsimp only [D]
    refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hq_pos j)).ne'
  have hΨ_det_ne : Ψ.det ≠ 0 := by
    dsimp only [Ψ]; rw [Matrix.det_mul]; exact mul_ne_zero hH_det_ne hD_det_ne
  have hdet_eq := congrArg Matrix.det hdiag
  rw [Matrix.det_mul Ψ M_C, Matrix.det_mul (Matrix.diagonal (signedRadEigenval q c)) Ψ,
      Matrix.det_diagonal] at hdet_eq
  have hMC_det : M_C.det = ∏ s : SignedIdx n, signedRadEigenval q c s :=
    mul_left_cancel₀ hΨ_det_ne (by rw [hdet_eq, mul_comm])
  have hmap_det : M_C.det = ((signedRadMat q c).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det (signedRadMat q c)).symm
  rw [← hmap_det, hMC_det]

theorem signedRadMat_det_ne_zero {n : ℕ} {q : Fin n → ℕ}
    (hq_inj : Function.Injective q) (hq_prime : ∀ j : Fin n, (q j).Prime)
    {c : SignedIdx n → ℤ} (hc : ∃ α : SignedIdx n, c α ≠ 0) :
    (signedRadMat q c).det ≠ 0 := by
  intro hdet0
  have hdetC : ((signedRadMat q c).det : ℂ) = 0 := by exact_mod_cast hdet0
  rw [signedRadMat_det_eq_prod_complex (fun j => (hq_prime j).pos) c] at hdetC
  obtain ⟨s, _, hs0⟩ := Finset.prod_eq_zero_iff.mp hdetC
  let c0 : RadIdx n 2 → ℤ := fun ε => c (⟨0, by norm_num⟩, ε)
  let c1 : RadIdx n 2 → ℤ := fun ε => c (⟨1, by norm_num⟩, ε)
  let realPart : (RadIdx n 2 → ℤ) → ℝ := fun f =>
    ∑ ε : Fin n → Fin 2, (f ε : ℝ) *
      ∏ j : Fin n, ((-1 : ℝ) ^ (s.2 j).val * Real.sqrt (q j : ℝ)) ^ (ε j).val
  have hsplit : signedRadEigenval q c s =
      (realPart c0 : ℂ) + (-1 : ℂ) ^ s.1.val * Complex.I * (realPart c1 : ℂ) := by
    dsimp only [signedRadEigenval, realPart, c0, c1]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ε _ => by
      change (c (⟨1, by norm_num⟩, ε) : ℂ) * _ = _
      ring
  rw [hsplit] at hs0
  have hs1_cases : s.1.val = 0 ∨ s.1.val = 1 := by omega
  have hre0 : realPart c0 = 0 := by
    have h := congrArg Complex.re hs0
    rcases hs1_cases with hs1 | hs1 <;> simp [hs1] at h <;> linarith
  have him0 : realPart c1 = 0 := by
    have h := congrArg Complex.im hs0
    rcases hs1_cases with hs1 | hs1 <;> simp [hs1] at h <;> linarith
  have hrad_eq : ∀ f : RadIdx n 2 → ℤ,
      radEigenval q f s.2 = (realPart f : ℂ) := by
    intro f
    dsimp only [radEigenval, realPart]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_prod,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hzeta : radZeta 2 = -1 := by
      dsimp only [radZeta]
      rw [show (2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_pi_mul_I
    have hrpow : (((q j : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = (Real.sqrt (q j : ℝ) : ℂ) := by
      congr 1; rw [Real.sqrt_eq_rpow]; norm_num
    rw [hzeta, hrpow]
  have hc0_zero : ∀ ε, c0 ε = 0 := by
    by_contra hne; push Not at hne
    have hdet_ne := besicovitch_prime_root_det_ne_zero Nat.prime_two hq_inj hq_prime hne
    have hdetC : ((radMat (by norm_num : 0 < 2) q c0).det : ℂ) = 0 := by
      rw [radMat_det_eq_prod_complex (by norm_num : 0 < 2) (fun j => (hq_prime j).pos) c0]
      exact Finset.prod_eq_zero (Finset.mem_univ s.2) (by rw [hrad_eq, hre0, Complex.ofReal_zero])
    exact hdet_ne (by exact_mod_cast hdetC)
  have hc1_zero : ∀ ε, c1 ε = 0 := by
    by_contra hne; push Not at hne
    have hdet_ne := besicovitch_prime_root_det_ne_zero Nat.prime_two hq_inj hq_prime hne
    have hdetC : ((radMat (by norm_num : 0 < 2) q c1).det : ℂ) = 0 := by
      rw [radMat_det_eq_prod_complex (by norm_num : 0 < 2) (fun j => (hq_prime j).pos) c1]
      exact Finset.prod_eq_zero (Finset.mem_univ s.2) (by rw [hrad_eq, him0, Complex.ofReal_zero])
    exact hdet_ne (by exact_mod_cast hdetC)
  obtain ⟨⟨δ, ε⟩, hne⟩ := hc
  have hδ_cases : δ.val = 0 ∨ δ.val = 1 := by omega
  rcases hδ_cases with hδ | hδ
  · have : δ = ⟨0, by norm_num⟩ := Fin.ext hδ
    subst this; exact hne (hc0_zero ε)
  · have : δ = ⟨1, by norm_num⟩ := Fin.ext hδ
    subst this; exact hne (hc1_zero ε)

lemma four_mul_add_one_le_five_pow (t : ℕ) : 4 * t + 1 ≤ 5 ^ t := by
  induction t with
  | zero => norm_num
  | succ m ih =>
    have : 5 ^ (m + 1) = 5 * 5 ^ m := by rw [pow_succ, mul_comm]
    omega

lemma four_mul_padicValNat_le {p k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    4 * padicValNat p k + 1 ≤ k := by
  have hdvd : p ^ padicValNat p k ∣ k := sun_pow_padicValNat_dvd p k
  have hle : p ^ padicValNat p k ≤ k := Nat.le_of_dvd (by omega) hdvd
  have h5 : 5 ^ padicValNat p k ≤ p ^ padicValNat p k := Nat.pow_le_pow_left hp5 _
  exact le_trans (four_mul_add_one_le_five_pow _) (le_trans h5 hle)

lemma four_mul_padicValNat_factorial_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    4 * padicValNat p n.factorial ≤ n := by
  have hp : p.Prime := Fact.out
  rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
  have hsum : ∀ m : ℕ, (p - 1) * (∑ i ∈ Finset.Ico 1 (m + 1), n / p ^ i) ≤ n := by
    intro m
    suffices hr : ((p - 1 : ℕ) : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ)) ≤ (n : ℝ) by
      exact_mod_cast hr
    have hterm : ∀ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ) ≤ (n : ℝ) * ((1 / (p : ℝ)) ^ i) := by
      intro i _
      have h1 : (n / p ^ i) * p ^ i ≤ n := Nat.div_mul_le_self n (p ^ i)
      have h1r : ((n / p ^ i : ℕ) : ℝ) * (p : ℝ) ^ i ≤ (n : ℝ) := by exact_mod_cast h1
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ i := by exact_mod_cast pow_pos hp.pos i
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp_pos]; exact h1r
    have hgeom : ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
      have hr_lt : (1 / (p : ℝ)) < 1 := by
        rw [div_lt_one (by exact_mod_cast hp.pos)]; exact_mod_cast hp.one_lt
      have h1sub : (1 : ℝ) - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
        have hp1 : 1 ≤ p := hp.one_lt.le
        have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp [hpne]
      have hsum_eq : ∀ k : ℕ, (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (k + 1), (1 / (p : ℝ)) ^ i =
          1 / (p : ℝ) - (1 / (p : ℝ)) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show Finset.Ico 1 (k + 1 + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
          rw [Finset.sum_insert (by simp), mul_add, ih, pow_succ]
          ring
      have hnn : (0 : ℝ) ≤ (1 / (p : ℝ)) ^ (m + 1) := by positivity
      have hle : (1 - 1 / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i ≤ 1 / (p : ℝ) := by
        linarith only [hsum_eq m, hnn]
      rw [h1sub] at hle
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      rw [le_div_iff₀ hpm1_pos]
      have hmul := mul_le_mul_of_nonneg_left hle hp_pos.le
      have hl : (p : ℝ) * ((((p - 1 : ℕ) : ℝ) / (p : ℝ)) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) =
          (∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) * ((p - 1 : ℕ) : ℝ) := by
        field_simp [hp_pos.ne']
      have hr' : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [hp_pos.ne']
      linarith only [hmul, hl, hr']
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
    calc ((p - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), ((n / p ^ i : ℕ) : ℝ)
        ≤ ((p - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), (n : ℝ) * (1 / (p : ℝ)) ^ i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hpm1_pos.le
      _ = ((p - 1 : ℕ) : ℝ) * ((n : ℝ) * ∑ i ∈ Finset.Ico 1 (m + 1), (1 / (p : ℝ)) ^ i) := by
          rw [← Finset.mul_sum]
      _ ≤ ((p - 1 : ℕ) : ℝ) * ((n : ℝ) * (1 / ((p - 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)) hpm1_pos.le
      _ = (n : ℝ) := by field_simp [hpm1_pos.ne']
  have h4le : 4 ≤ p - 1 := by omega
  exact le_trans (Nat.mul_le_mul_right _ h4le) (hsum (Nat.log p n))

lemma valGe1_pow_div_factorial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℚ} (ha : ValGe p 1 a) (k : ℕ) :
    ValGe p ((k - k / 4 : ℕ) : ℤ) (a ^ k / (k.factorial : ℚ)) := by
  have h1 := valGe_pow ha k
  have h2 := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) h1
  have hfac := four_mul_padicValNat_factorial_le (p := p) (n := k) hp5
  refine valGe_mono ?_ h2
  omega

lemma valGe1_log_term {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {γ : ℚ} (hγ : ValGe p 1 γ) {k : ℕ} (hk : 1 ≤ k) :
    ValGe p ((k - k / 4 : ℕ) : ℤ) (((-1 : ℚ) ^ (k - 1)) * γ ^ k / (k : ℚ)) := by
  have hpow := valGe_pow hγ k
  have hsign : ValGe p 0 ((-1 : ℚ) ^ (k - 1)) := by
    have : ((-1 : ℚ) ^ (k - 1)) = (((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) := by push_cast; rfl
    rw [this]; exact valGe_int_zero _
  have hmul := valGe_mul hsign hpow
  simp only [zero_add] at hmul
  have hdiv := valGe_div_nat (p := p) (by omega : k ≠ 0) hmul
  have hvk := four_mul_padicValNat_le (p := p) hp5 hk
  refine valGe_mono ?_ hdiv
  omega

lemma valGe1_truncLog {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {γ : ℚ} (hγ : ValGe p 1 γ) (S : ℕ) :
    ValGe p 1 (truncLog S γ) := by
  unfold truncLog
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  refine valGe_mono ?_ (valGe1_log_term hp5 hγ hk1)
  omega

lemma valGe1_truncExp {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℚ} (ha : ValGe p 1 a) (S : ℕ) :
    ValGe p 0 (truncExp S a) := by
  unfold truncExp
  refine valGe_sum fun k _ => valGe_mono (by omega) (valGe1_pow_div_factorial hp5 ha k)

lemma valGe1_truncExp_sub_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 1 ≤ S) {a : ℚ} (ha : ValGe p 1 a) :
    ValGe p 1 (truncExp S a - 1) := by
  unfold truncExp
  have hsplit : ∑ k ∈ Finset.range S, a ^ k / (k.factorial : ℚ) =
      1 + ∑ k ∈ Finset.Ico 1 S, a ^ k / (k.factorial : ℚ) := by
    rw [show Finset.range S = insert 0 (Finset.Ico 1 S) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
    rw [Finset.sum_insert (by simp)]
    simp
  rw [hsplit, add_sub_cancel_left]
  refine valGe_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  exact valGe_mono (by omega) (valGe1_pow_div_factorial hp5 ha k)

theorem valGe1_truncExp_add {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S a * truncExp S b - truncExp S (a + b)) := by
  unfold truncExp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hbinom : ∀ k : ℕ, (a + b) ^ k / (k.factorial : ℚ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) := by
    intro k
    rw [add_pow, Finset.sum_div]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (a ^ i / (i.factorial : ℚ)) * (b ^ j / (j.factorial : ℚ))) k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have hki_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hi_ne : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hsub_ne : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [hki_ne, hi_ne, hsub_ne]
    rw [← hch]; ring
  let low : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ij.1 + ij.2 < S)
  let high : Finset (ℕ × ℕ) := (Finset.range S ×ˢ Finset.range S).filter (fun ij => ¬ (ij.1 + ij.2 < S))
  have hsplit : ∑ ij ∈ Finset.range S ×ˢ Finset.range S,
      (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      (∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) +
      (∑ ij ∈ high, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hlow_eq : ∑ ij ∈ low, (a ^ ij.1 / (ij.1.factorial : ℚ)) * (b ^ ij.2 / (ij.2.factorial : ℚ)) =
      ∑ k ∈ Finset.range S, (a + b) ^ k / (k.factorial : ℚ) := by
    simp_rw [hbinom]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ⟨i, j⟩
      simp only [low, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨_, _⟩, hlt⟩; exact ⟨i + j, hlt, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨⟨by omega, by omega⟩, hk⟩
    · intro k₁ _ k₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro ij h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsplit, hlow_eq, add_sub_cancel_left]
  refine valGe_sum fun ij hij => ?_
  have hge : S ≤ ij.1 + ij.2 := by have := (Finset.mem_filter.mp hij).2; omega
  have h1 := valGe1_pow_div_factorial hp5 ha ij.1
  have h2 := valGe1_pow_div_factorial hp5 hb ij.2
  refine valGe_mono ?_ (valGe_mul h1 h2)
  omega

theorem valGe1_truncExp_pow {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {a : ℚ} (ha : ValGe p 1 a) : ∀ m : ℕ,
    ValGe p ((S - S / 4 : ℕ) : ℤ) ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a))
  | 0 => by
    by_cases hS : S = 0
    · subst hS
      simp only [Nat.zero_div, tsub_zero, Nat.cast_zero, pow_zero, truncExp, Finset.range_zero,
        Finset.sum_empty, sub_zero]
      exact valGe_nat_zero 1
    · have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hS)) h
      simp [h0, valGe_zero]
  | m + 1 => by
    have ih := valGe1_truncExp_pow hp5 S ha m
    have hma : ValGe p 1 ((m : ℚ) * a) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m) ha
    have hadd := valGe1_truncExp_add hp5 S hma ha
    have hrew : (truncExp S a) ^ (m + 1) - truncExp S (((m + 1 : ℕ) : ℚ) * a) =
        ((truncExp S a) ^ m - truncExp S ((m : ℚ) * a)) * truncExp S a +
        (truncExp S ((m : ℚ) * a) * truncExp S a - truncExp S ((m : ℚ) * a + a)) := by
      push_cast; rw [pow_succ]; ring
    rw [hrew]
    refine valGe_add ?_ hadd
    simpa using valGe_mul ih (valGe1_truncExp hp5 ha S)

theorem valGe1_truncExp_truncLog {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ)
    {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S (truncLog S γ) - (1 + γ)) := by
  by_cases hS0 : S = 0
  · subst hS0
    simp only [Nat.zero_div, tsub_zero, Nat.cast_zero, truncExp, Finset.range_zero, Finset.sum_empty,
      zero_sub]
    exact valGe_neg (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ))
  by_cases hS1 : S = 1
  · subst hS1
    simp only [truncExp, truncLog, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    have : (1 : ℚ) - (1 + γ) = -γ := by ring
    rw [this]; exact valGe_neg (valGe_mono (by omega) hγ)
  have hS2 : 2 ≤ S := by omega
  let E_poly : ℚ[X] := ∑ m ∈ Finset.range S, C ((m.factorial : ℚ)⁻¹) * X ^ m
  let L_poly : ℚ[X] := ∑ k ∈ Finset.Ico 1 S, C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k
  let P_poly : ℚ[X] := E_poly.comp L_poly
  have hL_coeff0 : L_poly.coeff 0 = 0 := by
    simp only [L_poly, sqb_finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    simp [show (0 : ℕ) ≠ k by omega]
  have hL_eval0 : L_poly.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hL_coeff0]
  have hE_deriv : Polynomial.derivative E_poly =
      ∑ m ∈ Finset.range (S - 1), C ((m.factorial : ℚ)⁻¹) * X ^ m := by
    dsimp only [E_poly]
    rw [map_sum]
    have hsplit : Finset.range S = insert 0 ((Finset.range (S - 1)).image (· + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hk; cases k with | zero => left; rfl | succ k => right; exact ⟨k, by omega, rfl⟩
      · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    simp only [pow_zero, mul_one, derivative_C, zero_add]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.factorial_succ]; push_cast
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmf]
  have hL_deriv : Polynomial.derivative L_poly =
      ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k := by
    dsimp only [L_poly]
    rw [map_sum]
    have himg : Finset.Ico 1 S = (Finset.range (S - 1)).image (· + 1) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [himg, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
    congr 2
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  have h1X_L' : (1 + X) * Polynomial.derivative L_poly = 1 - (-X) ^ (S - 1) := by
    rw [hL_deriv]
    have hrew : ∑ k ∈ Finset.range (S - 1), C ((-1 : ℚ) ^ k) * X ^ k =
        ∑ k ∈ Finset.range (S - 1), (-X) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (-X : ℚ[X]) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow (C : ℚ →+* ℚ[X]) (-1 : ℚ) k]
    rw [hrew]
    have hgeom := geom_sum_mul (-X : ℚ[X]) (S - 1)
    have hneg : (1 + X) * ∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k =
        -((∑ k ∈ Finset.range (S - 1), (-X : ℚ[X]) ^ k) * ((-X : ℚ[X]) - 1)) := by ring
    rw [hneg, hgeom]; ring
  have hL_pow_coeff : ∀ (m k : ℕ), k < m → (L_poly ^ m).coeff k = 0 := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hL_coeff0, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  have hode_coeff : ∀ k < S - 1, ((1 + X) * Polynomial.derivative P_poly - P_poly).coeff k = 0 := by
    intro k hk
    have hP_deriv : Polynomial.derivative P_poly =
        (Polynomial.derivative E_poly).comp L_poly * Polynomial.derivative L_poly := by
      rw [derivative_comp, mul_comm]
    have hE_split : E_poly = Polynomial.derivative E_poly +
        C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1) := by
      dsimp only [E_poly]; rw [hE_deriv]
      have hlast : Finset.range S = insert (S - 1) (Finset.range (S - 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hlast, Finset.sum_insert (by simp)]; ring
    have hP_sub : (Polynomial.derivative E_poly).comp L_poly =
        P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) := by
      have h1 : P_poly = (Polynomial.derivative E_poly).comp L_poly +
          (C (((S - 1).factorial : ℚ)⁻¹) * X ^ (S - 1)).comp L_poly := by
        dsimp only [P_poly]; nth_rw 1 [hE_split]; rw [add_comp]
      rw [mul_comp, C_comp, pow_comp, X_comp] at h1
      linear_combination -h1
    have hident : (1 + X) * Polynomial.derivative P_poly - P_poly =
        -(P_poly * (-X) ^ (S - 1)) -
        C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1)) := by
      rw [hP_deriv, hP_sub]
      calc (1 + X) * ((P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * Polynomial.derivative L_poly) - P_poly
          = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) *
              ((1 + X) * Polynomial.derivative L_poly) - P_poly := by ring
        _ = (P_poly - C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1)) * (1 - (-X) ^ (S - 1)) - P_poly := by
              rw [h1X_L']
        _ = _ := by ring
    rw [hident, coeff_sub, coeff_neg]
    have ht1 : (P_poly * (-X) ^ (S - 1)).coeff k = 0 := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow, ← mul_assoc, coeff_mul_X_pow']
      simp [show ¬ (S - 1 ≤ k) by omega]
    have ht2 : (C (((S - 1).factorial : ℚ)⁻¹) * L_poly ^ (S - 1) * (1 - (-X) ^ (S - 1))).coeff k = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ab hab => ?_)
      have hsum : ab.1 + ab.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hL_pow_coeff (S - 1) ab.1 (by omega), zero_mul]
    rw [ht1, ht2]; ring
  have hP0 : P_poly.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    dsimp only [P_poly, E_poly]
    rw [eval_comp, hL_eval0, sqb_eval_finset_sum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; simp [zero_pow hm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hrec : ∀ k, 1 ≤ k → k < S →
      (k : ℚ) * P_poly.coeff k = (2 - (k : ℚ)) * P_poly.coeff (k - 1) := by
    intro k hk1 hkS
    have h0 := hode_coeff (k - 1) (by omega)
    rw [coeff_sub, add_mul, one_mul, coeff_add] at h0
    have hdp1 : (Polynomial.derivative P_poly).coeff (k - 1) = (k : ℚ) * P_poly.coeff k := by
      rw [coeff_derivative, show k - 1 + 1 = k by omega]
      have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hcast]; ring
    have hdp2 : (X * Polynomial.derivative P_poly).coeff (k - 1) =
        ((k - 1 : ℕ) : ℚ) * P_poly.coeff (k - 1) := by
      by_cases h1 : k - 1 = 0
      · rw [h1, coeff_X_mul_zero]; simp
      · have hsucc : k - 1 = (k - 2) + 1 := by omega
        nth_rw 1 [hsucc]
        rw [coeff_X_mul, coeff_derivative, show k - 2 + 1 = k - 1 by omega]
        have hcast2 : ((k - 2 : ℕ) : ℚ) + 1 = ((k - 1 : ℕ) : ℚ) := by
          have : k - 2 + 1 = k - 1 := by omega
          exact_mod_cast this
        rw [hcast2]; ring
    rw [hdp1, hdp2] at h0
    have hcast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hcast] at h0
    linarith only [h0]
  have hP1 : P_poly.coeff 1 = 1 := by
    have h := hrec 1 (by omega) hS2
    simp only [Nat.cast_one, one_mul, Nat.sub_self, hP0] at h
    linarith only [h]
  have hP_zero : ∀ k, 2 ≤ k → k < S → P_poly.coeff k = 0 := by
    intro k hk2 hkS
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk1 : k = 1
      · subst hk1; have h := hrec 2 (by omega) hkS; norm_num at h; exact h
      · have h := hrec (k + 1) (by omega) hkS
        rw [Nat.add_sub_cancel, ih (by omega) (by omega), mul_zero] at h
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact (mul_eq_zero.mp h).resolve_left hne
  have hP_eval : P_poly.eval γ = truncExp S (truncLog S γ) := by
    dsimp only [P_poly, E_poly, L_poly, truncExp, truncLog]
    rw [eval_comp, sqb_eval_finset_sum, sqb_eval_finset_sum]
    have hL_ev : ∑ k ∈ Finset.Ico 1 S, (C (((-1 : ℚ) ^ (k - 1)) / (k : ℚ)) * X ^ k).eval γ =
        ∑ k ∈ Finset.Ico 1 S, (-1 : ℚ) ^ (k - 1) * γ ^ k / (k : ℚ) := by
      refine Finset.sum_congr rfl fun k _ => by simp [eval_mul, eval_C, eval_pow, eval_X]; ring
    rw [hL_ev]
    refine Finset.sum_congr rfl fun m _ => by simp [eval_mul, eval_C, eval_pow, eval_X, div_eq_inv_mul]
  rw [← hP_eval]
  have hsub_eval : P_poly.eval γ - (1 + γ) =
      ∑ n ∈ Finset.Ico S (P_poly.natDegree + 1), P_poly.coeff n * γ ^ n := by
    rw [Polynomial.eval_eq_sum_range]
    by_cases hdeg : P_poly.natDegree + 1 ≤ S
    · rw [Finset.Ico_eq_empty_of_le hdeg, Finset.sum_empty]
      have hpad : ∑ n ∈ Finset.range (P_poly.natDegree + 1), P_poly.coeff n * γ ^ n =
          ∑ n ∈ Finset.range S, P_poly.coeff n * γ ^ n :=
        Finset.sum_subset (Finset.range_mono hdeg) fun n _ hnot => by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [Finset.mem_range] at hnot; omega), zero_mul]
      rw [hpad]
      have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : ∑ n ∈ Finset.Ico 2 S, P_poly.coeff n * γ ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => by
          rw [hP_zero n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2, zero_mul]
      rw [h0, hP0, hP1]; ring
    · have hsplit : Finset.range (P_poly.natDegree + 1) =
          Finset.range S ∪ Finset.Ico S (P_poly.natDegree + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range S) (Finset.Ico S (P_poly.natDegree + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hlow : ∑ n ∈ Finset.range S, P_poly.coeff n * γ ^ n = 1 + γ := by
        have hs : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have h0 : ∑ n ∈ Finset.Ico 2 S, P_poly.coeff n * γ ^ n = 0 :=
          Finset.sum_eq_zero fun n hn => by
            rw [hP_zero n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2, zero_mul]
        rw [h0, hP0, hP1]; ring
      rw [hlow, add_sub_cancel_left]
  rw [hsub_eval]
  have hL_pow_val : ∀ (m n : ℕ),
      ValGe p (-(((n - m) / 4 : ℕ) : ℤ)) ((L_poly ^ m).coeff n) := by
    intro m
    induction m with
    | zero =>
      intro n; rw [pow_zero, coeff_one]
      split_ifs
      · exact valGe_mono (by omega) (valGe_nat_zero 1)
      · exact valGe_zero _ _
    | succ m ih =>
      intro n
      rw [pow_succ, coeff_mul]
      refine valGe_sum fun ij hij => ?_
      have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hlt : ij.1 < m
      · rw [hL_pow_coeff m ij.1 hlt, zero_mul]; exact valGe_zero _ _
      · by_cases hj0 : ij.2 = 0
        · rw [hj0, hL_coeff0, mul_zero]; exact valGe_zero _ _
        · have hL_ij2 : ValGe p (-(((ij.2 - 1) / 4 : ℕ) : ℤ)) (L_poly.coeff ij.2) := by
            dsimp only [L_poly]
            rw [sqb_finset_sum_coeff]
            refine valGe_sum fun k hk => ?_
            rw [coeff_C_mul, coeff_X_pow]
            split_ifs with heq
            · subst heq
              have hk1 : 1 ≤ ij.2 := by omega
              have hsign : ValGe p 0 ((-1 : ℚ) ^ (ij.2 - 1)) := by
                have : ((-1 : ℚ) ^ (ij.2 - 1)) = (((-1 : ℤ) ^ (ij.2 - 1) : ℤ) : ℚ) := by push_cast; rfl
                rw [this]; exact valGe_int_zero _
              have hdiv : ValGe p (0 - (padicValNat p ij.2 : ℤ)) (((-1 : ℚ) ^ (ij.2 - 1)) / (ij.2 : ℚ)) :=
                valGe_div_nat (p := p) (by omega : ij.2 ≠ 0) hsign
              have hvk := four_mul_padicValNat_le (p := p) hp5 hk1
              rw [mul_one]; exact valGe_mono (by omega) hdiv
            · rw [mul_zero]; exact valGe_zero _ _
          have hm1 := valGe_mul (ih ij.1) hL_ij2
          refine valGe_mono ?_ hm1
          omega
  refine valGe_sum fun n hn => ?_
  have hnS : S ≤ n := (Finset.mem_Ico.mp hn).1
  have hcoeff_n : P_poly.coeff n =
      ∑ m ∈ Finset.range S, (m.factorial : ℚ)⁻¹ * (L_poly ^ m).coeff n := by
    dsimp only [P_poly, E_poly]
    rw [Polynomial.sum_comp, sqb_finset_sum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
  rw [hcoeff_n, Finset.sum_mul]
  refine valGe_sum fun m _ => ?_
  by_cases hnm : n < m
  · rw [hL_pow_coeff m n hnm, mul_zero, zero_mul]; exact valGe_zero _ _
  · have h1 := hL_pow_val m n
    have hdiv : ValGe p (-(((n - m) / 4 : ℕ) : ℤ) - (padicValNat p m.factorial : ℤ))
        ((m.factorial : ℚ)⁻¹ * (L_poly ^ m).coeff n) := by
      rw [inv_mul_eq_div]
      exact valGe_div_nat (p := p) (Nat.factorial_ne_zero m) h1
    have hfac := four_mul_padicValNat_factorial_le (p := p) (n := m) hp5
    have hpow := valGe_pow hγ n
    refine valGe_mono ?_ (valGe_mul hdiv hpow)
    omega

theorem padic_hermite_poly_valGe_p5 {p h Δ : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 1 ≤ h) (hΔ : 1 ≤ Δ) {M : ℤ} {P : ℚ[X]}
    (hdeg : ∀ k ≥ h * Δ, P.coeff k = 0)
    (htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p M ((P.comp (X + C (i.val : ℚ))).coeff t)) :
    ∀ x : ℤ, ValGe p (M - (Δ : ℤ) * ((h / 4 : ℕ) : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ)) (P.eval (x : ℚ)) := by
  set e_h : ℕ := Nat.log p h
  let denomInt : Fin h → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, ((i.val : ℤ) - (j.val : ℤ))
  have hdenom_ne : ∀ i : Fin h, denomInt i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j hj => by
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      intro h0; exact hne (Fin.ext (by omega))
  have hdenom_val : ∀ i : Fin h, padicValInt p (denomInt i) ≤ h / 4 := by
    intro i
    have hnat_dvd : (denomInt i).natAbs ∣ h.factorial := by
      have h1 : (denomInt i).natAbs = i.val.factorial * (h - 1 - i.val).factorial := by
        dsimp only [denomInt]
        rw [sun_natAbs_prod]
        let lo : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => j.val < i.val)
        let hi : Finset (Fin h) := (Finset.univ.erase i).filter (fun j => ¬ j.val < i.val)
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun j => j.val < i.val)]
        congr 1
        · have hbij : ∏ j ∈ lo, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (i.val + 1), k := by
            refine Finset.prod_nbij (fun j => i.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              dsimp only at heq; exact Fin.ext (by omega)
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val - k, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [lo, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, ne_eq, Fin.ext_iff]; omega
            · intro j hj; have hlt := (Finset.mem_filter.mp hj).2
              have : ((i.val : ℤ) - (j.val : ℤ)) = ((i.val - j.val : ℕ) : ℤ) := by omega
              rw [this, Int.natAbs_natCast]
          rw [hbij]; clear hbij lo hi
          generalize i.val = m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
        · have hbij : ∏ j ∈ hi, ((i.val : ℤ) - (j.val : ℤ)).natAbs =
              ∏ k ∈ Finset.Ico 1 (h - 1 - i.val + 1), k := by
            refine Finset.prod_nbij (fun j => j.val - i.val) ?_ ?_ ?_ ?_
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
              have hjlt := j.isLt; simp only [Finset.mem_Ico]; omega
            · intro j₁ hj₁ j₂ hj₂ heq
              have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
              have hne1 : j₁ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₁).1
              have hne2 : j₂ ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj₂).1
              have hv1 : j₁.val ≠ i.val := fun h => hne1 (Fin.ext h)
              have hv2 : j₂.val ≠ i.val := fun h => hne2 (Fin.ext h)
              dsimp only at heq; exact Fin.ext (by omega)
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico] at hk
              have hi_lt := i.isLt
              refine ⟨⟨i.val + k, by omega⟩, ?_, by dsimp only; omega⟩
              simp only [hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
                and_true, ne_eq, Fin.ext_iff]; omega
            · intro j hj
              have hne : j ≠ i := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
              have hge : i.val < j.val := by
                have := (Finset.mem_filter.mp hj).2
                have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
              have : ((i.val : ℤ) - (j.val : ℤ)) = -(((j.val - i.val : ℕ) : ℤ)) := by omega
              rw [this, Int.natAbs_neg]; exact Int.natAbs_natCast _
          rw [hbij]; clear hbij lo hi
          generalize h - 1 - i.val = m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [show Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), ihm, Nat.factorial_succ]
      have h2 : i.val.factorial * (h - 1 - i.val).factorial ∣ (h - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show i.val ≤ h - 1 by have := i.isLt; omega)
        exact ⟨(h - 1).choose i.val, by linarith only [this]⟩
      have h3 : (h - 1).factorial ∣ h.factorial := Nat.factorial_dvd_factorial (Nat.sub_le h 1)
      rw [h1]; exact dvd_trans h2 h3
    rw [padicValInt]
    have hmle := sqb_mult_le_of_dvd (p := p) (Nat.factorial_ne_zero h) hnat_dvd
    have h4 := four_mul_padicValNat_factorial_le (p := p) (n := h) hp5
    omega
  let L_poly : Fin h → ℚ[X] := fun i =>
    ∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
  let A_scaled : Fin h → ℚ[X] := fun i =>
    (∏ j ∈ Finset.univ.erase i,
      (1 + C (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X)) ^ Δ
  have hA_val0 : ∀ i : Fin h, PolyValGe p 0 (A_scaled i) := by
    intro i
    refine polyValGe_pow_zero (polyValGe_prod_zero fun j hj => ?_) Δ
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hd_ne : ((i.val : ℤ) - (j.val : ℤ)) ≠ 0 := fun h0 => hne (Fin.ext (by omega))
    have hd_lt : ((i.val : ℤ) - (j.val : ℤ)).natAbs < h := by have := i.isLt; have := j.isLt; omega
    have hvd_le : padicValInt p ((i.val : ℤ) - (j.val : ℤ)) ≤ e_h := by
      rw [padicValInt]
      have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := Int.natAbs_pos.mpr hd_ne
      have hpow_le : p ^ padicValNat p ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ h :=
        le_trans (Nat.le_of_dvd hpos (sun_pow_padicValNat_dvd _ _)) hd_lt.le
      exact Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt hpow_le
    have hcoeff0 : ValGe p 0 (((p : ℚ) ^ e_h) / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) := by
      have hp_val : ValGe p (e_h : ℤ) ((p : ℚ) ^ e_h) := by
        have hp1 : ValGe p 1 (p : ℚ) := Or.inr (by rw [padicValRat.self (Fact.out : p.Prime).one_lt])
        simpa using valGe_pow hp1 e_h
      exact valGe_mono (by omega) (valGe_div_int (p := p) hd_ne hp_val)
    intro n; rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
    refine valGe_add ?_ ?_
    · split_ifs
      · exact valGe_nat_zero 1
      · exact valGe_zero _ _
    · split_ifs
      · simpa using hcoeff0
      · rw [mul_zero]; exact valGe_zero _ _
  have hA_coeff0 : ∀ i : Fin h, (A_scaled i).coeff 0 = 1 := by
    intro i; rw [coeff_zero_eq_eval_zero]; dsimp only [A_scaled]
    rw [eval_pow, sqb_eval_finset_prod]
    have : ∏ j ∈ Finset.univ.erase i,
        (1 + C ((p : ℚ) ^ e_h / (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)) * X).eval 0 = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    rw [this, one_pow]
  let R_scaled : Fin h → ℚ[X] := fun i => 1 - A_scaled i
  let B_scaled : Fin h → ℚ[X] := fun i => ∑ k ∈ Finset.range Δ, (R_scaled i) ^ k
  have hR_coeff0 : ∀ i : Fin h, (R_scaled i).coeff 0 = 0 := fun i => by
    dsimp only [R_scaled]; simp [coeff_sub, coeff_one, hA_coeff0 i]
  have hR_val0 : ∀ i : Fin h, PolyValGe p 0 (R_scaled i) := fun i =>
    polyValGe_sub (fun n => by rw [coeff_one]; split_ifs <;> [exact valGe_nat_zero 1; exact valGe_zero _ _])
      (hA_val0 i)
  have hB_val0 : ∀ i : Fin h, PolyValGe p 0 (B_scaled i) := fun i =>
    polyValGe_sum fun k _ => polyValGe_pow_zero (hR_val0 i) k
  have hAB_mod : ∀ (i : Fin h) (k : ℕ), k < Δ → (A_scaled i * B_scaled i - 1).coeff k = 0 := by
    intro i k hk
    have hgeom : A_scaled i * B_scaled i - 1 = -(R_scaled i) ^ Δ := by
      have h1 : A_scaled i = 1 - R_scaled i := by dsimp [R_scaled]; ring
      rw [h1]; dsimp only [B_scaled]
      have hg := geom_sum_mul (R_scaled i) Δ
      have h2 : (1 - R_scaled i) * ∑ j ∈ Finset.range Δ, (R_scaled i) ^ j =
          -((∑ j ∈ Finset.range Δ, (R_scaled i) ^ j) * (R_scaled i - 1)) := by ring
      rw [h2, hg]; ring
    rw [hgeom, coeff_neg]
    suffices hpow0 : ∀ (m r : ℕ), r < m → ((R_scaled i) ^ m).coeff r = 0 by
      rw [hpow0 Δ k hk, neg_zero]
    intro m
    induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [pow_succ, coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      by_cases hb0 : ab.2 = 0
      · rw [hb0, hR_coeff0 i, mul_zero]
      · rw [ih ab.1 (by omega), zero_mul]
  let sInv : ℚ := ((p : ℚ) ^ e_h)⁻¹
  have hsInv_ne : (p : ℚ) ^ e_h ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let B_poly : Fin h → ℚ[X] := fun i => (B_scaled i).comp (C sInv * X)
  let T_shift : Fin h → ℚ[X] := fun i =>
    ∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r
  let T_poly : Fin h → ℚ[X] := fun i => (T_shift i).comp (X - C (i.val : ℚ))
  let Q_poly : ℚ[X] := ∑ i : Fin h, (L_poly i) ^ Δ * T_poly i
  have hQ_eq_P : Q_poly = P := by
    have hdeg_Q : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
      intro k hk
      dsimp only [Q_poly]; rw [sqb_finset_sum_coeff]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg_L : (L_poly i).natDegree ≤ h - 1 := by
        dsimp only [L_poly]
        have hsum_le : ∑ j ∈ Finset.univ.erase i,
            ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree ≤
            ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j _ => by
          have h1 := natDegree_mul_le (p := X - C (j.val : ℚ))
            (q := C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹))
          rw [natDegree_C, add_zero] at h1; exact le_trans h1 (natDegree_X_sub_C_le _)
        calc (∏ j ∈ Finset.univ.erase i, (X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree
            ≤ ∑ j ∈ Finset.univ.erase i, ((X - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)).natDegree :=
              natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := hsum_le
          _ = h - 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one,
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hdeg_T : (T_poly i).natDegree ≤ Δ - 1 := by
        dsimp only [T_poly, T_shift]
        calc ((∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).comp
                (X - C (i.val : ℚ))).natDegree
            ≤ (∑ r ∈ Finset.range Δ, C (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) * X ^ r).natDegree *
              (X - C (i.val : ℚ)).natDegree := natDegree_comp_le
          _ ≤ (Δ - 1) * 1 := by
              apply Nat.mul_le_mul _ (natDegree_X_sub_C_le _)
              refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
              have hrΔ : r < Δ := Finset.mem_range.mp hr
              exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega)
          _ = Δ - 1 := mul_one _
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : ((L_poly i) ^ Δ * T_poly i).natDegree ≤ ((L_poly i) ^ Δ).natDegree + (T_poly i).natDegree :=
        natDegree_mul_le
      have h2 : ((L_poly i) ^ Δ).natDegree ≤ Δ * (L_poly i).natDegree := natDegree_pow_le
      have h3 : Δ * (L_poly i).natDegree ≤ Δ * (h - 1) := Nat.mul_le_mul_left Δ hdeg_L
      have h4 : Δ * (h - 1) + (Δ - 1) = h * Δ - 1 := by
        cases h with
        | zero => omega
        | succ h' =>
          cases Δ with
          | zero => omega
          | succ Δ' =>
            have hmul : (Δ' + 1) * h' + (Δ' + 1) = (h' + 1) * (Δ' + 1) := by ring
            simp only [Nat.add_sub_cancel]; omega
      have h1pos : 1 ≤ h * Δ := Nat.mul_pos hh hΔ
      omega
    have hdvd_i : ∀ i : Fin h, (X - C (i.val : ℚ)) ^ Δ ∣ (Q_poly - P) := by
      intro i
      suffices hshift : X ^ Δ ∣ (Q_poly - P).comp (X + C (i.val : ℚ)) by
        rcases hshift with ⟨R, hR⟩
        refine ⟨R.comp (X - C (i.val : ℚ)), ?_⟩
        have hcomp := congrArg (fun f => f.comp (X - C (i.val : ℚ))) hR
        simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp] at hcomp
        exact hcomp
      rw [X_pow_dvd_iff]
      intro r hr
      rw [sub_comp, coeff_sub]; dsimp only [Q_poly]; rw [Polynomial.sum_comp, sqb_finset_sum_coeff]
      have hother : ∀ j ∈ Finset.univ, j ≠ i →
          (((L_poly j) ^ Δ * T_poly j).comp (X + C (i.val : ℚ))).coeff r = 0 := by
        intro j _ hji
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
        have hL_dvd : (X - C (i.val : ℚ)) ∣ L_poly j := by
          dsimp only [L_poly]; rw [← Finset.mul_prod_erase _ _ hi_mem]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hpow_dvd : (X - C (i.val : ℚ)) ^ Δ ∣ (L_poly j) ^ Δ * T_poly j :=
          dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hL_dvd Δ) _
        rcases hpow_dvd with ⟨R, hR⟩
        rw [hR, mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
        exact (X_pow_dvd_iff.mp (dvd_mul_right (X ^ Δ) _)) r hr
      rw [Finset.sum_eq_single i hother (fun h => absurd (Finset.mem_univ i) h)]
      have hLA : ((L_poly i) ^ Δ).comp (X + C (i.val : ℚ)) = (A_scaled i).comp (C sInv * X) := by
        dsimp only [L_poly, A_scaled]
        rw [pow_comp, pow_comp, Polynomial.prod_comp, Polynomial.prod_comp]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hd_ne : (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ) ≠ 0 :=
          Int.cast_ne_zero.mpr fun h0 => hne (Fin.ext (by omega))
        simp only [mul_comp, sub_comp, add_comp, X_comp, C_comp, one_comp]
        have h1 : (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) =
            1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by
          have hc : (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
            rw [← map_sub, ← map_mul]
            have hinv : ((i.val : ℚ) - (j.val : ℚ)) * (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) = 1 := by
              push_cast; exact mul_inv_cancel₀ (by push_cast at hd_ne; exact hd_ne)
            rw [hinv, map_one]
          calc (X + C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹)
              = (C (i.val : ℚ) - C (j.val : ℚ)) * C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) +
                C (((i.val : ℤ) - (j.val : ℤ) : ℚ)⁻¹) * X := by ring
            _ = 1 + C ((((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℚ)⁻¹) * X := by rw [hc]; push_cast; rfl
        rw [h1]; congr 1; rw [← mul_assoc, ← map_mul]; congr 2
        dsimp only [sInv]; field_simp [hsInv_ne, hd_ne]
      have hT_comp : (T_poly i).comp (X + C (i.val : ℚ)) = T_shift i := by
        dsimp only [T_poly]; rw [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]
      rw [mul_comp, hLA, hT_comp]
      have hAB_y : ∀ k < Δ, (((A_scaled i).comp (C sInv * X)) * B_poly i - 1).coeff k = 0 := by
        intro k hk; dsimp only [B_poly]
        rw [← mul_comp, ← one_comp (p := C sInv * X), ← sub_comp]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale, hAB_mod i k hk, zero_mul]
      have hT_eq : ∀ k < Δ, (T_shift i).coeff k = ((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff k := by
        intro k hk; dsimp only [T_shift]; rw [sqb_finset_sum_coeff]
        rw [Finset.sum_eq_single k]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro j _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hk) h
      have hstep1 : (((A_scaled i).comp (C sInv * X)) * T_shift i).coeff r =
          (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i)).coeff r := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hT_eq ab.2 (by omega)]
      rw [hstep1]
      have hstep2 : (((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
          P.comp (X + C (i.val : ℚ))).coeff r = 0 := by
        have hrew : ((A_scaled i).comp (C sInv * X)) * ((P.comp (X + C (i.val : ℚ))) * B_poly i) -
            P.comp (X + C (i.val : ℚ)) =
            (P.comp (X + C (i.val : ℚ))) * (((A_scaled i).comp (C sInv * X)) * B_poly i - 1) := by ring
        rw [hrew, coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [hAB_y ab.2 (by omega), mul_zero]
      rw [coeff_sub] at hstep2; exact hstep2
    have hprod_dvd : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ) ∣ (Q_poly - P) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ => hdvd_i i
      intro i _ j _ hij
      have hcop1 : IsCoprime (X - C (i.val : ℚ)) (X - C (j.val : ℚ)) := by
        have hdiff : ((j.val : ℚ) - (i.val : ℚ)) ≠ 0 := fun h0 =>
          hij (Fin.ext (by exact_mod_cast (sub_eq_zero.mp h0).symm))
        refine ⟨C (((j.val : ℚ) - (i.val : ℚ))⁻¹), -C (((j.val : ℚ) - (i.val : ℚ))⁻¹), ?_⟩
        calc C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (i.val : ℚ)) +
              -C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * (X - C (j.val : ℚ))
            = C (((j.val : ℚ) - (i.val : ℚ))⁻¹) * C ((j.val : ℚ) - (i.val : ℚ)) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
      exact hcop1.pow_left.pow_right
    by_contra hne
    have hsub_ne : Q_poly - P ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_prod : (∏ i : Fin h, (X - C (i.val : ℚ)) ^ Δ).natDegree = h * Δ := by
      rw [natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow Δ]
      have : ∀ i : Fin h, ((X - C (i.val : ℚ)) ^ Δ).natDegree = Δ := fun i => by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hdeg_le : h * Δ ≤ (Q_poly - P).natDegree := by
      rw [← hdeg_prod]; exact natDegree_le_of_dvd hprod_dvd hsub_ne
    have hlead_zero : (Q_poly - P).coeff (Q_poly - P).natDegree = 0 := by
      rw [coeff_sub, hdeg_Q _ hdeg_le, hdeg _ hdeg_le, sub_self]
    exact leadingCoeff_ne_zero.mpr hsub_ne hlead_zero
  intro x
  rw [← hQ_eq_P]; dsimp only [Q_poly]; rw [sqb_eval_finset_sum]
  refine valGe_sum fun i _ => ?_
  rw [eval_mul, eval_pow]
  have hL_val : ValGe p (-((Δ : ℤ) * ((h / 4 : ℕ) : ℤ))) (((L_poly i).eval (x : ℚ)) ^ Δ) := by
    have hL_ev : (L_poly i).eval (x : ℚ) =
        ((∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ)) : ℤ) : ℚ) / ((denomInt i : ℤ) : ℚ) := by
      dsimp only [L_poly, denomInt]
      rw [sqb_eval_finset_prod, Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => by simp [eval_mul, eval_sub, eval_X, eval_C, div_eq_mul_inv]
    have h1 := valGe_div_int (p := p) (hdenom_ne i)
      (valGe_int_zero (p := p) (∏ j ∈ Finset.univ.erase i, (x - (j.val : ℤ))))
    have h2 : ValGe p (-((h / 4 : ℕ) : ℤ)) ((L_poly i).eval (x : ℚ)) := by
      rw [hL_ev]; have hv := hdenom_val i; exact valGe_mono (by omega) h1
    have h3 := valGe_pow h2 Δ
    exact valGe_mono (by rw [mul_neg]) h3
  have hT_val : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) ((T_poly i).eval (x : ℚ)) := by
    dsimp only [T_poly, T_shift]
    rw [eval_comp, sqb_eval_finset_sum]
    refine valGe_sum fun r hr => ?_
    have hrΔ : r < Δ := Finset.mem_range.mp hr
    rw [eval_mul, eval_C, eval_pow, eval_X]
    have hx_int : ValGe p 0 ((((x - (i.val : ℤ) : ℤ) : ℚ)) ^ r) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (x - (i.val : ℤ))) r
    have hev_x : (X - C (i.val : ℚ)).eval (x : ℚ) = ((x - (i.val : ℤ) : ℤ) : ℚ) := by
      simp [eval_sub, eval_X, eval_C]
    rw [hev_x]
    have hcoeff_r : ValGe p (M - (Δ : ℤ) * (e_h : ℤ)) (((P.comp (X + C (i.val : ℚ))) * B_poly i).coeff r) := by
      rw [coeff_mul]
      refine valGe_sum fun tu htu => ?_
      have hsum : tu.1 + tu.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp htu
      have ht_val := htaylor i tu.1 (by omega)
      have hB_tu : ValGe p (-((tu.2 : ℤ) * (e_h : ℤ))) ((B_poly i).coeff tu.2) := by
        dsimp only [B_poly]
        have hcomp_scale : ∀ (F : ℚ[X]) (k : ℕ), (F.comp (C sInv * X)).coeff k = F.coeff k * sInv ^ k := by
          intro F k
          induction F using Polynomial.induction_on' with
          | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
          | monomial m a =>
            rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
                ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow, coeff_C_mul, coeff_X_pow]
            split_ifs with hmk
            · subst hmk; ring
            · simp
        rw [hcomp_scale]
        have h1 : ValGe p 0 ((B_scaled i).coeff tu.2) := hB_val0 i tu.2
        have h2 : ValGe p (-((tu.2 : ℤ) * (e_h : ℤ))) (sInv ^ tu.2) := by
          dsimp only [sInv]
          rw [inv_pow, ← pow_mul, ← one_div]
          have hdiv := valGe_div_nat (p := p) (pow_ne_zero (e_h * tu.2) (Fact.out : p.Prime).ne_zero)
            (valGe_nat_zero (p := p) 1)
          have hmult : padicValNat p (p ^ (e_h * tu.2)) = e_h * tu.2 := by
            have hp : p.Prime := Fact.out
            rw [← Nat.factorization_def _ hp, hp.factorization_pow]; simp
          rw [hmult] at hdiv
          refine valGe_mono ?_ (by simpa only [Nat.cast_one, Nat.cast_pow] using hdiv)
          push_cast; linarith
        simpa using valGe_mul h1 h2
      have hmul := valGe_mul ht_val hB_tu
      refine valGe_mono ?_ hmul
      have hle : (tu.2 : ℤ) * (e_h : ℤ) ≤ (Δ : ℤ) * (e_h : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg _)
      linarith only [hle]
    simpa using valGe_mul hcoeff_r hx_int
  have hmul := valGe_mul hL_val hT_val
  exact valGe_mono (by linarith) hmul

lemma quarter_h_delta_le_p5 {p h Δ : ℕ} (hp5 : 5 ≤ p) (hh : 4 ≤ h) :
    ((h * Δ / 4 : ℕ) : ℤ) ≤
      ((h * Δ - (h * Δ) / 4 : ℕ) : ℤ) - (Δ : ℤ) * ((h / 4 : ℕ) : ℤ) - (Δ : ℤ) * (Nat.log p h : ℤ) := by
  have hlog_le : Nat.log p h ≤ h / 4 := by
    have hlt : h < p ^ (h / 4 + 1) := by
      have h5 : 4 * (h / 4 + 1) + 1 ≤ 5 ^ (h / 4 + 1) := four_mul_add_one_le_five_pow (h / 4 + 1)
      have hp_pow : 5 ^ (h / 4 + 1) ≤ p ^ (h / 4 + 1) := Nat.pow_le_pow_left hp5 _
      omega
    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hlt)
  have h1 : Δ * (h / 4) ≤ h * Δ / 4 := by
    have hmul : 4 * (Δ * (h / 4)) ≤ h * Δ := by
      have : 4 * (h / 4) ≤ h := Nat.mul_div_le h 4
      nlinarith only [this]
    omega
  have h2 : Δ * Nat.log p h ≤ h * Δ / 4 := le_trans (Nat.mul_le_mul_left Δ hlog_le) h1
  omega

end AbcResearch
end

-- AbcResearch.Core.SignedPadicPhases
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset Matrix Polynomial

private lemma sqp_int_le_abs_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  have hd_abs : a ∣ |b| := by
    rcases abs_cases b with ⟨h1, _⟩ | ⟨h1, _⟩
    · rwa [h1]
    · rw [h1]; exact dvd_neg.mpr hd
  exact Int.le_of_dvd (abs_pos.mpr hb) hd_abs

lemma exists_int_approx_of_valGe0 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : ValGe p 0 x) (M : ℕ) :
    ∃ e : ℤ, ValGe p (M : ℤ) (x - (e : ℚ)) := by
  have hp : p.Prime := Fact.out
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨0, by simp [valGe_zero]⟩
  · have hden_ndvd : ¬ p ∣ x.den := by
      intro hd
      have hge := hx.resolve_left hx0
      have hnum_ndvd : ¬ p ∣ x.num.natAbs := fun hnum =>
        hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hnum hd)
      have hnum_ne : (x.num : ℚ) ≠ 0 := by
        intro h0; exact hx0 (by rw [← Rat.num_div_den x, h0, zero_div])
      have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hvr : padicValRat p x = (padicValInt p x.num : ℤ) - (padicValNat p x.den : ℤ) := by
        conv_lhs => rw [← Rat.num_div_den x]
        rw [padicValRat.div hnum_ne hden_ne, padicValRat.of_int, padicValRat.of_nat]
      have hvnum : padicValInt p x.num = 0 := by
        rw [padicValInt]
        by_contra hne
        exact hnum_ndvd (dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero hne))
      have hvden : 1 ≤ padicValNat p x.den :=
        one_le_padicValNat_of_dvd x.den_nz hd
      omega
    have hcop : Nat.Coprime x.den (p ^ M) :=
      (hp.coprime_iff_not_dvd.mpr hden_ndvd).symm.pow_right M
    have hbez := Nat.gcd_eq_gcd_ab x.den (p ^ M)
    rw [hcop.gcd_eq_one] at hbez
    set inv : ℤ := Nat.gcdA x.den (p ^ M)
    have hinv : ((p : ℤ) ^ M) ∣ ((x.den : ℤ) * inv - 1) :=
      ⟨-Nat.gcdB x.den (p ^ M), by
        have h1 : (1 : ℤ) = (x.den : ℤ) * inv + (p : ℤ) ^ M * Nat.gcdB x.den (p ^ M) := by
          exact_mod_cast hbez
        linarith only [h1]⟩
    refine ⟨x.num * inv, ?_⟩
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hrew : x - ((x.num * inv : ℤ) : ℚ) =
        ((-(x.num * ((x.den : ℤ) * inv - 1)) : ℤ) : ℚ) / (x.den : ℚ) := by
      conv_lhs => arg 1; rw [hx_eq]
      rw [Int.cast_mul, Int.cast_neg, Int.cast_mul, Int.cast_sub, Int.cast_mul,
          Int.cast_natCast, Int.cast_one]
      field_simp [hden_ne]; ring
    rw [hrew]
    have hnum_val : ValGe p (M : ℤ) ((-(x.num * ((x.den : ℤ) * inv - 1)) : ℤ) : ℚ) :=
      valGe_int_of_dvd (dvd_neg.mpr (dvd_mul_of_dvd_right hinv _))
    exact valGe_div_nat_of_not_dvd hnum_val hden_ndvd

private lemma valGe1_geom_sum_div_factorial {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) {k : ℕ} (hk : 2 ≤ k) :
    ValGe p 1 ((∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ)) := by
  rw [Finset.sum_div]
  refine valGe_sum fun j hj => ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have h1 := valGe_pow ha j
  have h2 := valGe_pow hb (k - 1 - j)
  have hmul : ValGe p ((k - 1 : ℕ) : ℤ) (a ^ j * b ^ (k - 1 - j)) := by
    refine valGe_mono ?_ (valGe_mul h1 h2); omega
  have hdiv := valGe_div_nat (p := p) (Nat.factorial_ne_zero k) hmul
  have hfac := four_mul_padicValNat_factorial_le (p := p) (n := k) hp5
  refine valGe_mono ?_ hdiv; omega

lemma valGe1_truncExp_sub_eq_mul_unit {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 2 ≤ S) {a b : ℚ} (ha : ValGe p 1 a) (hb : ValGe p 1 b) :
    ∃ e : ℚ, ValGe p 1 e ∧ truncExp S a - truncExp S b = (a - b) * (1 + e) := by
  refine ⟨∑ k ∈ Finset.Ico 2 S,
      (∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j)) / (k.factorial : ℚ), ?_, ?_⟩
  · exact valGe_sum fun k hk => valGe1_geom_sum_div_factorial hp5 ha hb (Finset.mem_Ico.mp hk).1
  · unfold truncExp
    rw [← Finset.sum_sub_distrib]
    have hsplit : Finset.range S = insert 0 (insert 1 (Finset.Ico 2 S)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, zero_add,
      pow_one, Nat.factorial_one]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← sub_div, mul_div_assoc']
    congr 1
    have hgeom : (a - b) * ∑ j ∈ Finset.range k, a ^ j * b ^ (k - 1 - j) = a ^ k - b ^ k := by
      have := geom_sum₂_mul a b k
      rw [mul_comm] at this; exact this
    exact hgeom.symm

lemma valGe1_truncExp_inj {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 2 ≤ S) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 1 a) (hb : ValGe p 1 b)
    (hdiff : ValGe p K (truncExp S a - truncExp S b)) :
    ValGe p K (a - b) := by
  obtain ⟨e, he, heq⟩ := valGe1_truncExp_sub_eq_mul_unit hp5 hS ha hb
  rw [heq] at hdiff
  by_cases hab0 : a - b = 0
  · rw [hab0]; exact valGe_zero p K
  · have h1e_ne : 1 + e ≠ 0 := by
      intro h0
      have he_eq : e = -1 := by linarith
      rw [he_eq] at he
      rcases he with h | h
      · norm_num at h
      · rw [padicValRat.neg, padicValRat.one] at h; omega
    have hmul_ne : (a - b) * (1 + e) ≠ 0 := mul_ne_zero hab0 h1e_ne
    have hge := hdiff.resolve_left hmul_ne
    rw [padicValRat.mul hab0 h1e_ne, (padicValRat_one_add_of_valGe_one he).2, add_zero] at hge
    exact Or.inr hge

lemma valGe1_truncExp_sub {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : ℕ) {K : ℤ} {a b : ℚ}
    (ha : ValGe p 1 a) (hb : ValGe p 1 b) (hab : ValGe p K (a - b)) :
    ValGe p K (truncExp S a - truncExp S b) := by
  by_cases hS0 : S = 0
  · subst hS0; simp [truncExp, valGe_zero]
  by_cases hS1 : S = 1
  · subst hS1; simp [truncExp, valGe_zero]
  obtain ⟨e, he, heq⟩ := valGe1_truncExp_sub_eq_mul_unit hp5 (by omega : 2 ≤ S) ha hb
  rw [heq]
  have h1e : ValGe p 0 (1 + e) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) he)
  simpa using valGe_mul hab h1e

lemma valGe1_truncLog_sub_of_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S') {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncLog S' γ - truncLog S γ) := by
  unfold truncLog
  have hsplit : Finset.Ico 1 S' = Finset.Ico 1 S ∪ Finset.Ico S S' := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 S) (Finset.Ico S S') := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine valGe_sum fun k hk => ?_
  have hkS : S ≤ k := (Finset.mem_Ico.mp hk).1
  exact valGe_mono (by omega) (valGe1_log_term hp5 hγ (by omega))

lemma valGe1_truncExp_truncLog_le {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S S' : ℕ} (hS : 1 ≤ S) (hSS' : S ≤ S') {γ : ℚ} (hγ : ValGe p 1 γ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S (truncLog S' γ) - (1 + γ)) := by
  have h1 := valGe1_truncExp_sub hp5 S (valGe1_truncLog hp5 hγ S') (valGe1_truncLog hp5 hγ S)
    (valGe1_truncLog_sub_of_le hp5 hS hSS' hγ)
  have h2 := valGe1_truncExp_truncLog hp5 S hγ
  have hrew : truncExp S (truncLog S' γ) - (1 + γ) =
      (truncExp S (truncLog S' γ) - truncExp S (truncLog S γ)) +
      (truncExp S (truncLog S γ) - (1 + γ)) := by ring
  rw [hrew]; exact valGe_add h1 h2

lemma valGe1_truncExp_sum_truncLog_prod {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {S : ℕ} (hS : 1 ≤ S) {γ : Fin n → ℚ} (hγ : ∀ i, ValGe p 1 (γ i)) (c : Fin n → ℕ) :
    ValGe p ((S - S / 4 : ℕ) : ℤ)
      (truncExp S (∑ i : Fin n, (c i : ℚ) * truncLog S (γ i)) -
        ∏ i : Fin n, (1 + γ i) ^ c i) := by
  have hstep : ∀ s : Finset (Fin n),
      ValGe p ((S - S / 4 : ℕ) : ℤ)
        (truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
          ∏ i ∈ s, (1 + γ i) ^ c i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      have h0 : truncExp S 0 = 1 := by
        unfold truncExp
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [zero_pow hk]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h0, sub_self]; exact valGe_zero _ _
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hLa : ValGe p 1 (truncLog S (γ a)) := valGe1_truncLog hp5 (hγ a) S
      have hca : ValGe p 1 ((c a : ℚ) * truncLog S (γ a)) := by
        simpa using valGe_mul (valGe_nat_zero (p := p) (c a)) hLa
      have hsum_s : ValGe p 1 (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) :=
        valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (c i)) (valGe1_truncLog hp5 (hγ i) S)
      have hadd := valGe_neg (valGe1_truncExp_add hp5 S hca hsum_s)
      have hpow := valGe_neg (valGe1_truncExp_pow hp5 S hLa (c a))
      have hinv := valGe1_truncExp_truncLog hp5 S (hγ a)
      have hpow_diff : ValGe p ((S - S / 4 : ℕ) : ℤ)
          ((truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a) := by
        have h1 : ValGe p 0 (truncExp S (truncLog S (γ a))) := valGe1_truncExp hp5 hLa S
        have h2 : ValGe p 0 (1 + γ a) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) (hγ a))
        have hfact : (truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a =
            (truncExp S (truncLog S (γ a)) - (1 + γ a)) *
            ∑ j ∈ Finset.range (c a), (truncExp S (truncLog S (γ a))) ^ j * (1 + γ a) ^ (c a - 1 - j) := by
          cases hc : c a with
          | zero => simp
          | succ m =>
            have := geom_sum₂_mul (truncExp S (truncLog S (γ a))) (1 + γ a) (m + 1)
            rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hgeom0 : ValGe p 0 (∑ j ∈ Finset.range (c a),
            (truncExp S (truncLog S (γ a))) ^ j * (1 + γ a) ^ (c a - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow h1 j) (valGe_pow h2 _)
        simpa using valGe_mul hinv hgeom0
      have hca_eq : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a) := by
        have hrew : truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a =
            -((truncExp S (truncLog S (γ a))) ^ c a - truncExp S ((c a : ℚ) * truncLog S (γ a))) +
            ((truncExp S (truncLog S (γ a))) ^ c a - (1 + γ a) ^ c a) := by ring
        rw [hrew]; exact valGe_add hpow hpow_diff
      have hprod_val0 : ValGe p 0 (∏ i ∈ s, (1 + γ i) ^ c i) := by
        have := valGe_prod (p := p) (s := s) (f := fun i => (1 + γ i) ^ c i) (g := fun _ => 0)
          (fun i _ => by simpa using valGe_pow (valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) (hγ i))) (c i))
        simpa using this
      have hrew : truncExp S ((c a : ℚ) * truncLog S (γ a) + ∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
          (1 + γ a) ^ c a * ∏ i ∈ s, (1 + γ i) ^ c i =
          -(truncExp S ((c a : ℚ) * truncLog S (γ a)) * truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) -
            truncExp S ((c a : ℚ) * truncLog S (γ a) + ∑ i ∈ s, (c i : ℚ) * truncLog S (γ i))) +
          truncExp S ((c a : ℚ) * truncLog S (γ a)) *
            (truncExp S (∑ i ∈ s, (c i : ℚ) * truncLog S (γ i)) - ∏ i ∈ s, (1 + γ i) ^ c i) +
          (truncExp S ((c a : ℚ) * truncLog S (γ a)) - (1 + γ a) ^ c a) * ∏ i ∈ s, (1 + γ i) ^ c i := by
        ring
      rw [hrew]
      refine valGe_add (valGe_add hadd ?_) ?_
      · simpa using valGe_mul (valGe1_truncExp hp5 hca S) ih
      · simpa using valGe_mul hca_eq hprod_val0
  exact hstep Finset.univ

private lemma valGe1_int_ratio_sub_one {p : ℕ} [Fact p.Prime] {m m0 : ℤ}
    (hm0 : ¬ (p : ℤ) ∣ m0) (hcoset : (p : ℤ) ∣ (m - m0)) :
    ValGe p 1 ((m : ℚ) / (m0 : ℚ) - 1) := by
  have hm0_ne : (m0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hm0 (h0 ▸ dvd_zero _))
  have hrew : (m : ℚ) / (m0 : ℚ) - 1 = ((m - m0 : ℤ) : ℚ) * ((m0 : ℚ))⁻¹ := by
    rw [Int.cast_sub, sub_mul, mul_inv_cancel₀ hm0_ne, div_eq_mul_inv]
  rw [hrew]
  have hnum : ValGe p 1 ((m - m0 : ℤ) : ℚ) := by
    have := valGe_int_of_dvd (p := p) (k := 1) (by simpa only [pow_one] using hcoset)
    simpa only [Nat.cast_one] using this
  have hinv := valGe_inv_of_not_dvd_int (p := p) hm0
  simpa only [add_zero] using valGe_mul hnum hinv

def LtildeP5 (p S_log : ℕ) (q : Fin (d + 1) → ℕ) (i : Fin (d + 1)) : ℚ :=
  truncLog S_log (((q i ^ (p - 1) : ℕ) : ℚ) - 1) / ((p - 1 : ℕ) : ℚ)

def betaP5 (S_log : ℕ) (q : Fin (d + 1) → ℕ) (s s0 : ℤ) (lam lam0 : Fin (d + 1) → ℕ) : ℚ :=
  truncLog S_log (((s * (monomProd q lam : ℤ) : ℤ) : ℚ) /
    ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1)

def alphaP5 (p S_log : ℕ) (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    (lam lam0 : Fin (d + 1) → ℕ) : ℚ :=
  (1 / (b (Fin.last d) : ℚ)) *
    ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc

theorem coset_alpha_congr_p5 {p d S V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hS : 2 ≤ S)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : S + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {lam lam0 : Fin (d + 1) → ℕ} {s s0 : ℤ}
    (hs : s = 1 ∨ s = -1) (hs0 : s0 = 1 ∨ s0 = -1)
    (hcoset : (p : ℤ) ∣ (s * (monomProd q lam : ℤ) - s0 * (monomProd q lam0 : ℤ))) :
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
    ValGe p 1 (betaP5 S_log q s s0 lam lam0) ∧
    ValGe p 1 (alphaP5 p S_log q b lam lam0) ∧
    ValGe p ((S - S / 4 : ℕ) : ℤ) (betaP5 S_log q s s0 lam lam0 - alphaP5 p S_log q b lam lam0) := by
  have hp : p.Prime := Fact.out
  set e_p : ℕ := p - 1
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set Ltilde : Fin (d + 1) → ℚ := fun i => LtildeP5 p S_log q i
  set γ_lam : ℚ := ((s * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1
  set β : ℚ := betaP5 S_log q s s0 lam lam0
  set α : ℚ := alphaP5 p S_log q b lam lam0
  have hep_ndvd : ¬ p ∣ e_p := by
    intro hd
    have : p ∣ 1 := by
      have heq : 1 = p - e_p := by omega
      rw [heq]; exact Nat.dvd_sub (dvd_refl p) hd
    exact hp.not_dvd_one this
  have hep_even : Even e_p := by
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hspow : s ^ e_p = 1 ∧ s0 ^ e_p = 1 := by
    rcases hep_even with ⟨k, hk⟩
    have h1 : s ^ e_p = 1 := by
      rw [hk, ← two_mul, pow_mul]; rcases hs with rfl | rfl <;> norm_num
    have h2 : s0 ^ e_p = 1 := by
      rw [hk, ← two_mul, pow_mul]; rcases hs0 with rfl | rfl <;> norm_num
    exact ⟨h1, h2⟩
  have hγq : ∀ i : Fin (d + 1), ValGe p 1 (((q i ^ e_p : ℕ) : ℚ) - 1) := fun i => by
    haveI : Fact p.Prime := ⟨hp⟩
    have hq0 : (q i : ZMod p) ≠ 0 := fun h0 => hq i ((ZMod.natCast_eq_zero_iff (q i) p).mp h0)
    have hflt : (q i : ZMod p) ^ e_p = 1 := ZMod.pow_card_sub_one_eq_one hq0
    have hdvd_p : (p : ℤ) ∣ (((q i ^ e_p : ℕ) : ℤ) - 1) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast; rw [hflt, sub_self]
    have h1 := valGe_int_of_dvd (p := p) (k := 1) (by simpa using hdvd_p)
    simpa using h1
  have hLt_val : ∀ i : Fin (d + 1), ValGe p 1 (Ltilde i) := fun i =>
    valGe_div_nat_of_not_dvd (valGe1_truncLog hp5 (hγq i) S_log) hep_ndvd
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((s0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : s0 ≠ 0 := by rcases hs0 with rfl | rfl <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (s0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hs0 with rfl | rfl
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hγ_lam : ValGe p 1 γ_lam := valGe1_int_ratio_sub_one hs0_ndvd hcoset
  have hβ_val : ValGe p 1 β := valGe1_truncLog hp5 hγ_lam S_log
  have hlin : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) (∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) := by
    have hU := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq u
    have hV' := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq v
    have hsumU : ∑ i : Fin (d + 1), (u i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    have hsumV : ∑ i : Fin (d + 1), (v i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    rw [hsumU] at hU; rw [hsumV] at hV'
    have hprod_u : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ u i =
        ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p := by
      push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    have hprod_v : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ v i =
        ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p := by
      push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    rw [hprod_u] at hU; rw [hprod_v] at hV'
    have hUV_dvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i) ^ e_p -
        (∏ i : Fin (d + 1), (q i : ℤ) ^ v i) ^ e_p) :=
      dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ e_p)
    have hUV_val : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p -
          ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) := by
      have h1 := valGe_int_of_dvd (p := p) hUV_dvd
      rw [Int.cast_sub, Int.cast_pow, Int.cast_pow] at h1
      have hle : ((S_log - S_log / 4 : ℕ) : ℤ) ≤ (V : ℤ) := by
        have hSlog_le : S_log ≤ V := hV
        omega
      exact valGe_mono hle h1
    have hexp_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i)) := by
      have hrew : truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) =
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p) -
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) +
          (((∏ i : Fin (d + 1), (q i : ℤ) ^ u i : ℤ) : ℚ) ^ e_p -
            ((∏ i : Fin (d + 1), (q i : ℤ) ^ v i : ℤ) : ℚ) ^ e_p) := by ring
      rw [hrew]; exact valGe_add (valGe_sub hU hV') hUV_val
    have haU : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (u i)) (hLt_val i))
    have haV : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (v i)) (hLt_val i))
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S_log) haU haV hexp_diff
    have hfactor : (e_p : ℚ) * ∑ i : Fin (d + 1), (u i : ℚ) * Ltilde i -
        (e_p : ℚ) * ∑ i : Fin (d + 1), (v i : ℚ) * Ltilde i =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => by dsimp only [b]; push_cast; ring
    rw [hfactor] at hinj
    have hdiv := valGe_div_nat_of_not_dvd hinj hep_ndvd
    have hep_ne : (e_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [mul_div_cancel_left₀ _ hep_ne] using hdiv
  have hβ_lin : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
      (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) := by
    have hL1 := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq lam
    have hL0 := valGe1_truncExp_sum_truncLog_prod hp5 (by omega : 1 ≤ S_log) hγq lam0
    have hsum1 : ∑ i : Fin (d + 1), (lam i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    have hsum0 : ∑ i : Fin (d + 1), (lam0 i : ℚ) * truncLog S_log (((q i ^ e_p : ℕ) : ℚ) - 1) =
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [Ltilde, LtildeP5, e_p]; have hep_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hep_ne]
    rw [hsum1] at hL1; rw [hsum0] at hL0
    have hprod1 : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ lam i =
        ((monomProd q lam : ℚ)) ^ e_p := by
      dsimp only [monomProd]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    have hprod0 : ∏ i : Fin (d + 1), (1 + (((q i ^ e_p : ℕ) : ℚ) - 1)) ^ lam0 i =
        ((monomProd q lam0 : ℚ)) ^ e_p := by
      dsimp only [monomProd]; push_cast; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by rw [add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
    rw [hprod1] at hL1; rw [hprod0] at hL0
    have hβ_pow := valGe1_truncExp_pow hp5 S_log hβ_val e_p
    have hβ_inv := valGe1_truncExp_truncLog hp5 S_log hγ_lam
    have h1γ_eq : (1 + γ_lam) ^ e_p = ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p := by
      dsimp only [γ_lam]
      rw [add_sub_cancel, div_pow, Int.cast_mul, Int.cast_mul, mul_pow, mul_pow,
          ← Int.cast_pow s e_p, ← Int.cast_pow s0 e_p, hspow.1, hspow.2]
      simp
    have hβ_exp : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * β) - ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p) := by
      rw [← h1γ_eq]
      have h1 : ValGe p 0 (truncExp S_log β) := valGe1_truncExp hp5 hβ_val S_log
      have h2 : ValGe p 0 (1 + γ_lam) := valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
      have hpow_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) ((truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p) := by
        have hfact : (truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p =
            (truncExp S_log β - (1 + γ_lam)) *
            ∑ j ∈ Finset.range e_p, (truncExp S_log β) ^ j * (1 + γ_lam) ^ (e_p - 1 - j) := by
          have := geom_sum₂_mul (truncExp S_log β) (1 + γ_lam) e_p
          rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hgeom0 : ValGe p 0 (∑ j ∈ Finset.range e_p, (truncExp S_log β) ^ j * (1 + γ_lam) ^ (e_p - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow h1 j) (valGe_pow h2 _)
        have hβ_inv' : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ) (truncExp S_log β - (1 + γ_lam)) := hβ_inv
        simpa using valGe_mul hβ_inv' hgeom0
      have hrew : truncExp S_log ((e_p : ℚ) * β) - (1 + γ_lam) ^ e_p =
          -((truncExp S_log β) ^ e_p - truncExp S_log ((e_p : ℚ) * β)) +
          ((truncExp S_log β) ^ e_p - (1 + γ_lam) ^ e_p) := by ring
      rw [hrew]; exact valGe_add (valGe_neg hβ_pow) hpow_diff
    have ha_β : ValGe p 1 ((e_p : ℚ) * β) := by simpa using valGe_mul (valGe_nat_zero (p := p) e_p) hβ_val
    have ha_0 : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (lam0 i)) (hLt_val i))
    have ha_1 : ValGe p 1 ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) e_p)
        (valGe_sum fun i _ => by simpa using valGe_mul (valGe_nat_zero (p := p) (lam i)) (hLt_val i))
    have hadd_β0 := valGe1_truncExp_add hp5 S_log ha_β ha_0
    have hR0_ne : ((monomProd q lam0 : ℚ)) ^ e_p ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr this)
    have hR0_val0 : ValGe p 0 (((monomProd q lam0 : ℚ)) ^ e_p) := by
      simpa using valGe_pow (valGe_nat_zero (p := p) (monomProd q lam0)) e_p
    have hexp_diff : ValGe p ((S_log - S_log / 4 : ℕ) : ℤ)
        (truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i)) := by
      have hrew : truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
          truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) =
          -(truncExp S_log ((e_p : ℚ) * β) * truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) -
            truncExp S_log ((e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i)) +
          truncExp S_log ((e_p : ℚ) * β) *
            (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i) - ((monomProd q lam0 : ℚ)) ^ e_p) +
          (truncExp S_log ((e_p : ℚ) * β) - ((monomProd q lam : ℚ)) ^ e_p / ((monomProd q lam0 : ℚ)) ^ e_p) *
            ((monomProd q lam0 : ℚ)) ^ e_p -
          (truncExp S_log ((e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) - ((monomProd q lam : ℚ)) ^ e_p) := by
        field_simp [hR0_ne]; ring
      rw [hrew]
      refine valGe_sub (valGe_add (valGe_add (valGe_neg hadd_β0) ?_) ?_) hL1
      · simpa using valGe_mul (valGe1_truncExp hp5 ha_β S_log) hL0
      · simpa using valGe_mul hβ_exp hR0_val0
    have hinj := valGe1_truncExp_inj hp5 (by omega : 2 ≤ S_log) (valGe_add ha_β ha_0) ha_1 hexp_diff
    have hfactor : (e_p : ℚ) * β + (e_p : ℚ) * ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i -
        (e_p : ℚ) * ∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i =
        (e_p : ℚ) * (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) := by
      have hsub : ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i =
          (∑ i : Fin (d + 1), (lam i : ℚ) * Ltilde i) - ∑ i : Fin (d + 1), (lam0 i : ℚ) * Ltilde i := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
      rw [hsub]; ring
    rw [hfactor] at hinj
    have hdiv := valGe_div_nat_of_not_dvd hinj hep_ndvd
    have hep_ne : (e_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [mul_div_cancel_left₀ _ hep_ne] using hdiv
  have halg : (∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α =
      (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℚ) / (b (Fin.last d) : ℚ)) *
        (∑ i : Fin (d + 1), (b i : ℚ) * Ltilde i) := by
    dsimp only [α, alphaP5, Ltilde]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hbd_q : (b (Fin.last d) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbd_ne
    have hsum_eq : ∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc =
        (b (Fin.last d) : ℚ) * (∑ j : Fin d, ((lam j.castSucc : ℤ) - (lam0 j.castSucc : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc) -
        ((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℚ) *
          (∑ j : Fin d, (b j.castSucc : ℚ) * LtildeP5 p S_log q j.castSucc) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [etaCoord]; push_cast; ring
    rw [hsum_eq]; field_simp [hbd_q]; ring
  have hdiff_sub : ValGe p ((S - S / 4 : ℕ) : ℤ)
      ((∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α) := by
    rw [halg]
    have hnum : ValGe p 0 (((lam (Fin.last d) : ℤ) - (lam0 (Fin.last d) : ℤ) : ℤ) : ℚ) := valGe_int_zero _
    have hmul := valGe_mul (by push_cast at hnum; exact hnum) hlin
    have hbd_ne' : b (Fin.last d) ≠ 0 := hbd_ne
    have hdiv := valGe_div_int (p := p) hbd_ne' hmul
    rw [zero_add] at hdiv
    rw [div_mul_eq_mul_div]
    refine valGe_mono ?_ hdiv
    dsimp only [S_log, r_bd]; omega
  have hβα : ValGe p ((S - S / 4 : ℕ) : ℤ) (β - α) := by
    have hrew : β - α = (β - ∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) +
        ((∑ i : Fin (d + 1), ((lam i : ℤ) - (lam0 i : ℤ) : ℚ) * Ltilde i) - α) := by ring
    rw [hrew]; exact valGe_add (valGe_mono (by dsimp only [S_log]; omega) hβ_lin) hdiff_sub
  have hα_val : ValGe p 1 α := by
    have hrew : α = β - (β - α) := by ring
    rw [hrew]; exact valGe_sub hβ_val (valGe_mono (by omega) hβα)
  exact ⟨hβ_val, hα_val, hβα⟩

def PsiSigned {d : ℕ} (q : Fin (d + 1) → ℕ) (b : Fin (d + 1) → ℤ)
    (S_box : Finset (Fin (d + 1) → ℕ)) (P : (Fin (d + 1) → ℕ) → ℤ)
    (sgn : (Fin (d + 1) → ℕ) → ℤ) (m : ℕ) (τ : Fin d → ℕ) : ℤ :=
  ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
    (sgn lam * (monomProd q lam : ℤ)) ^ m

lemma psiSigned_shift_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ) {m T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiSigned q b S_box P sgn m τ' = 0)
    (τ σ : Fin d → ℕ) (hτσ : (∑ j : Fin d, τ j) + (∑ j : Fin d, σ j) ≤ T) :
    ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
      (∏ j : Fin d, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
      (sgn lam * (monomProd q lam : ℤ)) ^ m = 0 := by
  have hgen : ∀ (s : Finset (Fin d)) (τ' : Fin d → ℕ),
      (∑ j : Fin d, τ' j) + (∑ j ∈ s, σ j) ≤ T →
      ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ' j) *
        (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
        (sgn lam * (monomProd q lam : ℤ)) ^ m = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro τ' hle
      simp only [Finset.sum_empty, add_zero] at hle
      simp only [Finset.prod_empty, mul_one]
      exact hzero τ' hle
    | insert a s has ih =>
      intro τ' hle
      rw [Finset.sum_insert has] at hle
      have hexp : ∀ lam : Fin (d + 1) → ℕ,
          P lam * (∏ j : Fin d, etaCoord b lam j ^ τ' j) *
            (∏ j ∈ insert a s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m =
          ∑ r ∈ Finset.range (σ a + 1),
            ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
              (P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                (sgn lam * (monomProd q lam : ℤ)) ^ m) := fun lam => by
        rw [Finset.prod_insert has, sub_eq_add_neg, add_pow]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j =
            (∏ j : Fin d, etaCoord b lam j ^ τ' j) * etaCoord b lam a ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j =
              ∏ j ∈ Finset.univ.erase a, etaCoord b lam j ^ τ' j :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ lam ∈ S_box, _
          = ∑ lam ∈ S_box, ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
                (P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                  (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                  (sgn lam * (monomProd q lam : ℤ)) ^ m) :=
            Finset.sum_congr rfl fun lam _ => hexp lam
        _ = ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) *
                ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ Function.update τ' a (τ' a + r) j) *
                  (∏ j ∈ s, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
                  (sgn lam * (monomProd q lam : ℤ)) ^ m := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (σ a + 1),
              ((σ a).choose r : ℤ) * (-etaCoord b lam0 a) ^ (σ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ σ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ' a (τ' a + r) j = (∑ j : Fin d, τ' j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ' a (τ' a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ' j :=
                Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ' a (τ' a + r)) (by omega)]
        _ = 0 := by simp
  exact hgen Finset.univ τ hτσ

lemma psiSigned_lincomb_pow_zero {d : ℕ} {q : Fin (d + 1) → ℕ} {b : Fin (d + 1) → ℤ}
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ) {m T : ℕ}
    (hzero : ∀ τ' : Fin d → ℕ, (∑ j : Fin d, τ' j) ≤ T → PsiSigned q b S_box P sgn m τ' = 0)
    (w : Fin d → ℚ) (τ : Fin d → ℕ) (t : ℕ) (hτt : (∑ j : Fin d, τ j) + t ≤ T) :
    ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
      (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * w j) ^ t *
      ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m = 0 := by
  have hpow_expand : ∀ (lam : Fin (d + 1) → ℕ),
      (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * w j) ^ t =
      ∑ f : Fin t → Fin d,
        (∏ r : Fin t, w (f r)) *
        (∏ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) ^
          ((Finset.univ.filter (fun r : Fin t => f r = j)).card)) := by
    intro lam
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin t)))
      (t := (Finset.univ : Finset (Fin d))) (g := f)
      (f := fun r => ((etaCoord b lam (f r) - etaCoord b lam0 (f r) : ℤ) : ℚ))
      (fun r _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconst : ∏ r ∈ Finset.univ.filter (fun r : Fin t => f r = j),
        ((etaCoord b lam (f r) - etaCoord b lam0 (f r) : ℤ) : ℚ) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin t => f r = j),
          ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) :=
      Finset.prod_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const]
  simp_rw [hpow_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  let σ : Fin d → ℕ := fun j => (Finset.univ.filter (fun r : Fin t => f r = j)).card
  have hσ_sum : ∑ j : Fin d, σ j = t := by
    dsimp only [σ]
    have hcard := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t)))
      (t := (Finset.univ : Finset (Fin d))) (f := f) (fun r _ => Finset.mem_univ _)
    simpa using hcard.symm
  have hterm_eq : ∑ lam ∈ S_box,
      (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        ((∏ r : Fin t, w (f r)) * ∏ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) ^ σ j) *
        ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m =
      (∏ r : Fin t, w (f r)) *
        ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
          (∏ j : Fin d, (etaCoord b lam j - etaCoord b lam0 j) ^ σ j) *
          (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : ℚ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [hterm_eq, psiSigned_shift_zero lam0 hzero τ σ (by omega), Int.cast_zero, mul_zero]

theorem signed_truncExpPoly_aux_eval_valGe {p d h Δ V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (a_step b_shift : ℕ) (τ : Fin d → ℕ)
    (hzero : ∀ (m : Fin h) (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ (∑ j : Fin d, τ j) + (Δ - 1) →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn (a_step * m.val + b_shift) τ' = 0) :
    let S := h * Δ
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
    ∀ x : ℤ,
      ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * alphaP5 p S_log q b lam lam0)) := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ]
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hcongr : ∀ lam ∈ S_box, ValGe p 1 (β lam) ∧ ValGe p 1 (α lam) ∧
      ValGe p ((S - S / 4 : ℕ) : ℤ) (β lam - α lam) := fun lam hlam =>
    coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
  let Q_poly : ℚ[X] := ∑ lam ∈ S_box,
    C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
      truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)
  have hdeg : ∀ k ≥ h * Δ, Q_poly.coeff k = 0 := by
    intro k hk
    dsimp only [Q_poly]
    rw [show (∑ lam ∈ S_box, C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
        truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).coeff k =
        ∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).coeff k by
      simpa using map_sum (Polynomial.lcoeff ℚ k) _ S_box]
    refine Finset.sum_eq_zero fun lam _ => ?_
    rw [coeff_C_mul, truncExpPoly_coeff_eq_zero S _ _ hk, mul_zero]
  have htaylor : ∀ (i : Fin h) (t : ℕ), t < Δ →
      ValGe p ((S - S / 4 : ℕ) : ℤ) ((Q_poly.comp (X + C (i.val : ℚ))).coeff t) := by
    intro i t ht
    have hcoeff_eq : (Q_poly.comp (X + C (i.val : ℚ))).coeff t =
        ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
          ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * truncExp (S - t) (((a_step * i.val + b_shift : ℕ) : ℚ) * α lam) := by
      dsimp only [Q_poly]
      rw [Polynomial.sum_comp, show (∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).comp (X + C (i.val : ℚ))).coeff t =
          ∑ lam ∈ S_box, ((C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
            truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).comp (X + C (i.val : ℚ))).coeff t by
        simpa using map_sum (Polynomial.lcoeff ℚ t) _ S_box]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [mul_comp, C_comp, coeff_C_mul, truncExpPoly_comp_shift_coeff S _ _ (i.val : ℚ) (by dsimp only [S]; nlinarith)]
      have harg : (a_step : ℚ) * α lam * (i.val : ℚ) + (b_shift : ℚ) * α lam =
          ((a_step * i.val + b_shift : ℕ) : ℚ) * α lam := by push_cast; ring
      rw [harg, mul_pow]; ring
    rw [hcoeff_eq]
    set m : ℕ := a_step * i.val + b_shift

    have hzero_m : ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m = 0 := by
      have hrew : ∀ lam : Fin (d + 1) → ℕ,
          (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          ((1 / (b (Fin.last d) : ℚ)) ^ t / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) *
            ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
              (∑ j : Fin d, ((etaCoord b lam j - etaCoord b lam0 j : ℤ) : ℚ) * LtildeP5 p S_log q j.castSucc) ^ t *
              ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) ^ m) := fun lam => by
        dsimp only [α, alphaP5]; rw [mul_pow, div_pow]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [psiSigned_lincomb_pow_zero lam0 (hzero i) (fun j => LtildeP5 p S_log q j.castSucc) τ t (by omega), mul_zero]
    have hsub_eq : ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          (α lam) ^ t * truncExp (S - t) ((m : ℚ) * α lam) =
        ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) * (a_step : ℚ) ^ t *
          ((α lam) ^ t / (t.factorial : ℚ)) *
          (truncExp (S - t) ((m : ℚ) * α lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have h0 : ((a_step : ℚ) ^ t / (t.factorial : ℚ)) *
          ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (α lam) ^ t * (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m = 0 := by rw [hzero_m, mul_zero]
      rw [← sub_zero (((a_step : ℚ) ^ t / (t.factorial : ℚ)) * _), ← h0, ← mul_sub,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => by ring
    rw [hsub_eq]
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨hβ1, hα1, hβα⟩ := hcongr lam hlam
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) * (a_step : ℚ) ^ t) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      have h3 : ValGe p 0 ((a_step : ℚ) ^ t) := by simpa using valGe_pow (valGe_nat_zero (p := p) a_step) t
      simpa using valGe_mul (valGe_mul h1 h2) h3
    have hαt : ValGe p ((t - t / 4 : ℕ) : ℤ) ((α lam) ^ t / (t.factorial : ℚ)) :=
      valGe1_pow_div_factorial hp5 hα1 t
    have hSt_ge1 : 1 ≤ S - t := by
      have ht1 : t + 1 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ, ht]
      omega
    have hSt_le : S - t ≤ S_log := by dsimp only [S_log]; omega
    have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
        ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
      valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
    have hdiff_St : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
        (truncExp (S - t) ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have hmα : ValGe p 1 ((m : ℚ) * α lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hα1
      have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
      have h1 : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
          (truncExp (S - t) ((m : ℚ) * α lam) - truncExp (S - t) ((m : ℚ) * β lam)) := by
        refine valGe1_truncExp_sub hp5 (S - t) hmα hmβ ?_
        have hsub : (m : ℚ) * α lam - (m : ℚ) * β lam = -(m : ℚ) * (β lam - α lam) := by ring
        rw [hsub]
        have := valGe_mul (valGe_neg (valGe_nat_zero (p := p) m)) hβα
        refine valGe_mono ?_ this; omega
      have h2 := valGe_neg (valGe1_truncExp_pow hp5 (S - t) hβ1 m)
      have h3 : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
          ((truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
        have hinv : ValGe p (((S - t) - (S - t) / 4 : ℕ) : ℤ)
            (truncExp (S - t) (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
          have h := valGe1_truncExp_truncLog_le hp5 hSt_ge1 hSt_le hγ_lam
          have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
              ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
          rw [h1γ] at h; exact h
        have ha0 : ValGe p 0 (truncExp (S - t) (β lam)) := valGe1_truncExp hp5 hβ1 (S - t)
        have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
          have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
              1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
          rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
        have hfact : (truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
            (truncExp (S - t) (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
            ∑ j ∈ Finset.range m, (truncExp (S - t) (β lam)) ^ j *
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
          cases hm : m with
          | zero => simp
          | succ k =>
            have := geom_sum₂_mul (truncExp (S - t) (β lam))
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
            rw [mul_comm] at this; exact this.symm
        rw [hfact]
        have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp (S - t) (β lam)) ^ j *
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
          valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
        simpa using valGe_mul hinv hg0
      have hrew : truncExp (S - t) ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          (truncExp (S - t) ((m : ℚ) * α lam) - truncExp (S - t) ((m : ℚ) * β lam)) +
          (-((truncExp (S - t) (β lam)) ^ m - truncExp (S - t) ((m : ℚ) * β lam))) +
          ((truncExp (S - t) (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
      rw [hrew]; exact valGe_add (valGe_add h1 h2) h3
    have hmul := valGe_mul (valGe_mul hP0 hαt) hdiff_St
    refine valGe_mono ?_ hmul
    have htS : t ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ, ht]
    omega
  dsimp only
  intro x
  have hQ_eval : Q_poly.eval (x : ℚ) =
      ∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * α lam) := by
    dsimp only [Q_poly]
    rw [show (∑ lam ∈ S_box, C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
        truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).eval (x : ℚ) =
        ∑ lam ∈ S_box, (C ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) *
          truncExpPoly S ((a_step : ℚ) * α lam) ((b_shift : ℚ) * α lam)).eval (x : ℚ) by
      exact map_sum (Polynomial.evalRingHom (x : ℚ)) _ S_box]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [eval_mul, eval_C, truncExpPoly_eval]
    congr 2; ring
  change ValGe p ((h * Δ / 4 : ℕ) : ℤ)
    (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
      truncExp S (((a_step : ℚ) * (x : ℚ) + (b_shift : ℚ)) * α lam))
  rw [← hQ_eval]
  exact valGe_mono (quarter_h_delta_le_p5 hp5 hh)
    (padic_hermite_poly_valGe_p5 hp5 (by omega) hΔ hdeg htaylor x)

private lemma dvd_psiSigned_of_truncExp_proxy {p d S V M : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hS2 : 2 ≤ S) (hM : M ≤ S - S / 4)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : S + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (m : ℕ) (τ : Fin d → ℕ)
    (hproxy :
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log := S + 2 * padicValInt p (b (Fin.last d)) + 4
      ValGe p (M : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m : ℚ) * alphaP5 p S_log q b lam lam0))) :
    ((p : ℤ) ^ M) ∣ PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ := by
  have hp : p.Prime := Fact.out
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
    have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
    have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
      have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
      exact_mod_cast this
    exact_mod_cast mul_ne_zero h1 h2
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  have hdiff : ValGe p (M : ℤ)
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        (truncExp S ((m : ℚ) * α lam) -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) := by
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨hβ1, hα1, hβα⟩ := coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      simpa using valGe_mul h1 h2
    have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
        ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
      valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
    have hmα : ValGe p 1 ((m : ℚ) * α lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hα1
    have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
    have h1 : ValGe p ((S - S / 4 : ℕ) : ℤ) (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) := by
      refine valGe1_truncExp_sub hp5 S hmα hmβ ?_
      have hsub : (m : ℚ) * α lam - (m : ℚ) * β lam = -(m : ℚ) * (β lam - α lam) := by ring
      rw [hsub]; simpa using valGe_mul (valGe_neg (valGe_nat_zero (p := p) m)) hβα
    have h2 := valGe_neg (valGe1_truncExp_pow hp5 S hβ1 m)
    have h3 : ValGe p ((S - S / 4 : ℕ) : ℤ)
        ((truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
      have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
        have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
        have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
        rw [h1γ] at h; exact h
      have ha0 : ValGe p 0 (truncExp S (β lam)) := valGe1_truncExp hp5 hβ1 S
      have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
        have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
            1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
        rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
      have hfact : (truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
          ∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
        cases hm : m with
        | zero => simp
        | succ k =>
          have := geom_sum₂_mul (truncExp S (β lam))
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
          rw [mul_comm] at this; exact this.symm
      rw [hfact]
      have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
        valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
      simpa using valGe_mul hinv hg0
    have hrew : truncExp S ((m : ℚ) * α lam) -
        (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
        (truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) +
        (-((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam))) +
        ((truncExp S (β lam)) ^ m -
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
    rw [hrew]
    have hsum3 : ValGe p ((S - S / 4 : ℕ) : ℤ)
        ((truncExp S ((m : ℚ) * α lam) - truncExp S ((m : ℚ) * β lam)) +
          (-((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam))) +
          ((truncExp S (β lam)) ^ m -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) :=
      valGe_add (valGe_add h1 h2) h3
    simpa only [zero_add] using valGe_mul hP0 (valGe_mono (by exact_mod_cast hM) hsum3)
  have hval_div : ValGe p (M : ℤ)
      ((PsiSigned q b S_box P sgn m τ : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
    have hrew : (PsiSigned q b S_box P sgn m τ : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m =
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m : ℚ) * α lam)) -
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          (truncExp S ((m : ℚ) * α lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m)) := by
      dsimp only [PsiSigned]; push_cast
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun lam _ => by rw [div_pow]; ring
    rw [hrew]; exact valGe_sub hproxy hdiff
  have hval_psi : ValGe p (M : ℤ) (PsiSigned q b S_box P sgn m τ : ℚ) := by
    have hm0 : ValGe p 0 (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
      simpa using valGe_pow (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ))) m
    have hmul := valGe_mul hval_div hm0
    have hne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m ≠ 0 := pow_ne_zero m hs0_ne
    rw [div_mul_cancel₀ _ hne, add_zero] at hmul
    exact hmul
  exact dvd_int_of_valGe hval_psi

theorem signed_phase1_double_step {p d h Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ' = 0)
    (harch : ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| : ℝ) < (p : ℝ) ^ (h * Δ / 4)) :
    ∀ (m : ℕ), m < 2 * h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ = 0 := by
  intro m hm τ hτ
  have hS2 : 2 ≤ h * Δ := by nlinarith only [hh, hΔ]
  have heval := signed_truncExpPoly_aux_eval_valGe hp5 hh hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
    1 0 τ (fun m' τ' hτ' => by
      have : 1 * m'.val + 0 = m'.val := by omega
      rw [this]; exact hzero m'.val m'.isLt τ' (by omega)) (m : ℤ)
  have hproxy :
      let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
      let S_log := h * Δ + 2 * padicValInt p (b (Fin.last d)) + 4
      ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp (h * Δ) ((m : ℚ) * alphaP5 p S_log q b lam lam0)) := by
    simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Int.cast_natCast] using heval
  have hdiv := dvd_psiSigned_of_truncExp_proxy hp5 hS2 (by omega : h * Δ / 4 ≤ h * Δ - (h * Δ) / 4)
    hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset m τ hproxy
  by_contra hne
  have hle_z : (p : ℤ) ^ (h * Δ / 4) ≤ |PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| :=
    sqp_int_le_abs_of_dvd hne hdiv
  have hle_r : (p : ℝ) ^ (h * Δ / 4) ≤ (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ| : ℝ) := by
    exact_mod_cast hle_z
  linarith only [hle_r, harch m hm τ hτ]

theorem signed_phase3_reset_step {p d h Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hh : 4 ≤ h) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn (2 * m + 1) τ' = 0)
    (harch : ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (|PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m' τ| : ℝ) < (p : ℝ) ^ (h * Δ / 4)) :
    ∀ (m' : ℕ), m' < h → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m' τ = 0 := by
  have hp : p.Prime := Fact.out
  set S : ℕ := h * Δ
  have hS2 : 2 ≤ S := by dsimp only [S]; nlinarith only [hh, hΔ]
  have h2_ndvd : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
  have hcop : Nat.Coprime 2 (p ^ S) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd).pow_right S
  have hbez := Nat.gcd_eq_gcd_ab 2 (p ^ S)
  rw [hcop.gcd_eq_one] at hbez
  set d2 : ℤ := Nat.gcdA 2 (p ^ S)
  have hd2 : ((p : ℤ) ^ S) ∣ (2 * d2 - 1) :=
    ⟨-Nat.gcdB 2 (p ^ S), by
      have h1 : (1 : ℤ) = 2 * d2 + (p : ℤ) ^ S * Nat.gcdB 2 (p ^ S) := by exact_mod_cast hbez
      linarith only [h1]⟩
  intro m' hm' τ hτ
  set w0 : ℤ := d2 * ((m' : ℤ) - 1)
  have hw0_congr : ((p : ℤ) ^ S) ∣ (2 * w0 + 1 - (m' : ℤ)) := by
    have hrew : 2 * w0 + 1 - (m' : ℤ) = (2 * d2 - 1) * ((m' : ℤ) - 1) := by dsimp only [w0]; ring
    rw [hrew]; exact dvd_mul_of_dvd_left hd2 _
  have heval := signed_truncExpPoly_aux_eval_valGe hp5 hh hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
    2 1 τ (fun m τ' hτ' => hzero m.val m.isLt τ' (by omega)) w0
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set α : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  have hdiff_sum : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
      ((∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam)) -
       (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S ((m' : ℚ) * α lam))) := by
    rw [← Finset.sum_sub_distrib]
    refine valGe_sum fun lam hlam => ?_
    obtain ⟨_, hα1, _⟩ := coset_alpha_congr_p5 hp5 hS2 hq hbd_ne hdvd hV (hsgn lam hlam) hsgn0 (hcoset lam hlam)
    have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
      have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
      have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
        simpa using valGe_prod (p := p) (s := Finset.univ)
          (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
          (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
      simpa using valGe_mul h1 h2
    have harg1 : ValGe p 1 (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam) := by
      have : ((2 : ℚ) * (w0 : ℚ) + 1) = ((2 * w0 + 1 : ℤ) : ℚ) := by push_cast; ring
      rw [this]; simpa using valGe_mul (valGe_int_zero (p := p) (2 * w0 + 1)) hα1
    have harg2 : ValGe p 1 ((m' : ℚ) * α lam) := by
      simpa using valGe_mul (valGe_nat_zero (p := p) m') hα1
    have harg_diff : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (((2 : ℚ) * (w0 : ℚ) + 1) * α lam - (m' : ℚ) * α lam) := by
      have hrew : ((2 : ℚ) * (w0 : ℚ) + 1) * α lam - (m' : ℚ) * α lam =
          ((2 * w0 + 1 - (m' : ℤ) : ℤ) : ℚ) * α lam := by push_cast; ring
      rw [hrew]
      have h1 := valGe_int_of_dvd (p := p) hw0_congr
      exact valGe_mono (by dsimp only [S]; omega) (valGe_mul h1 hα1)
    have hsub := valGe1_truncExp_sub hp5 S harg1 harg2 harg_diff
    rw [← mul_sub]; simpa using valGe_mul hP0 hsub
  have hproxy : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
      (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
        truncExp S ((m' : ℚ) * α lam)) := by
    have heval' : ValGe p ((h * Δ / 4 : ℕ) : ℤ)
        (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
          truncExp S (((2 : ℚ) * (w0 : ℚ) + (1 : ℚ)) * α lam)) := by
      simpa only [Nat.cast_ofNat, Nat.cast_one] using heval
    have hrew := valGe_sub heval' hdiff_sum
    simpa only [sub_sub_cancel] using hrew
  have hdiv := dvd_psiSigned_of_truncExp_proxy hp5 hS2 (by dsimp only [S]; omega)
    hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset m' τ hproxy
  by_contra hne
  have hle_z : (p : ℤ) ^ (h * Δ / 4) ≤ |PsiSigned q b S_box P sgn m' τ| :=
    sqp_int_le_abs_of_dvd hne hdiv
  have hle_r : (p : ℝ) ^ (h * Δ / 4) ≤ (|PsiSigned q b S_box P sgn m' τ| : ℝ) := by exact_mod_cast hle_z
  linarith only [hle_r, harch m' hm' τ hτ]

private lemma signedRadEigenval_le_sum_box {d : ℕ}
    {q : Fin (d + 1) → ℕ} (hq_pos : ∀ i, 0 < q i)
    (b : Fin (d + 1) → ℤ) (S_box : Finset (Fin (d + 1) → ℕ))
    (P : (Fin (d + 1) → ℕ) → ℤ) (sgn : (Fin (d + 1) → ℕ) → ℤ)
    (sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ)
    (hsgn_slice : ∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1)
    (m : ℕ) (τ : Fin d → ℕ) (s : SignedIdx (d + 1)) :
    let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
      (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
        ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
    let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
      P (fun i => 2 * μ i + (α.2 i).val)
    let c : SignedIdx (d + 1) → ℤ := fun α =>
      (∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) *
      ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m
    ‖signedRadEigenval q c s‖ ≤
      ∑ lam ∈ S_box, (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
  classical
  intro S_slice P_slice c
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : Fin (d + 1) → Fin 2),
      monomProd q (fun i => 2 * μ i + (ε i).val) =
        monomProd q μ ^ 2 * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm 2 (μ i), pow_mul]
  dsimp only [signedRadEigenval]
  calc ‖∑ α : SignedIdx (d + 1), (c α : ℂ) *
          ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ i : Fin (d + 1), (((-1 : ℂ) ^ (s.2 i).val * (Real.sqrt (q i : ℝ) : ℂ)) ^ (α.2 i).val))‖
      ≤ ∑ α : SignedIdx (d + 1), ‖(c α : ℂ) *
          ((((-1 : ℂ) ^ s.1.val * Complex.I) ^ α.1.val) *
            ∏ i : Fin (d + 1), (((-1 : ℂ) ^ (s.2 i).val * (Real.sqrt (q i : ℝ) : ℂ)) ^ (α.2 i).val))‖ :=
        norm_sum_le _ _
    _ = ∑ α : SignedIdx (d + 1), (|c α| : ℝ) *
          (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_pow, norm_neg, norm_one,
            one_pow, one_mul, Complex.norm_I, one_pow, one_mul, norm_prod, Complex.norm_intCast,
            ← Int.cast_abs]
        congr 1
        dsimp only [monomProd]; push_cast
        have hpr : ∀ t : Finset (Fin (d + 1)),
            (∏ i ∈ t, ((q i : ℝ) ^ (α.2 i).val) ^ ((1 : ℝ) / 2)) =
              (∏ i ∈ t, (q i : ℝ) ^ (α.2 i).val) ^ ((1 : ℝ) / 2) := fun t => by
          induction t using Finset.induction_on with
          | empty => simp
          | insert x t hxt ih =>
            rw [Finset.prod_insert hxt, Finset.prod_insert hxt, ih,
                Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                  (Finset.prod_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)]
        rw [← hpr Finset.univ]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [norm_pow, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
            ← Real.rpow_natCast ((q i : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (Nat.cast_nonneg _),
            ← Real.rpow_natCast (q i : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
        exact congrArg ((q i : ℝ) ^ ·) (by ring)
    _ ≤ ∑ α : SignedIdx (d + 1), ∑ μ ∈ S_slice α,
          (|P_slice α μ| : ℝ) *
            (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
            (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have hc_abs : (|c α| : ℝ) ≤
            (∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
              (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
              (monomProd q μ : ℝ) ^ (2 * m + 1)) *
            (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m := by
          dsimp only [c]
          rw [Int.cast_mul, abs_mul]
          have hfactor_abs : |((((if α.1.val = 1 then (-1 : ℤ) else 1) *
              (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m : ℤ) : ℝ)| =
              (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m := by
            have h1 : |((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : ℝ)| = 1 := by
              split_ifs <;> norm_num
            rw [Int.cast_pow, Int.cast_mul, Int.cast_natCast, abs_pow, abs_mul, h1, one_mul,
                abs_of_nonneg (Nat.cast_nonneg _)]
          rw [hfactor_abs]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) m)
          push_cast
          calc |∑ μ ∈ S_slice α, (P_slice α μ : ℝ) *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j : ℝ) ^ (τ j)) *
                  ((sgn_slice α μ : ℝ) * (monomProd q μ : ℝ)) ^ (2 * m + 1)|
              ≤ ∑ μ ∈ S_slice α, |(P_slice α μ : ℝ) *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j : ℝ) ^ (τ j)) *
                  ((sgn_slice α μ : ℝ) * (monomProd q μ : ℝ)) ^ (2 * m + 1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (2 * m + 1) := by
                refine Finset.sum_congr rfl fun μ _ => ?_
                have hs1 : |(sgn_slice α μ : ℝ)| = 1 := by
                  rcases hsgn_slice α μ with h | h <;> rw [h] <;> norm_num
                have hmn : |(monomProd q μ : ℝ)| = (monomProd q μ : ℝ) :=
                  abs_of_nonneg (Nat.cast_nonneg _)
                rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, abs_mul, hs1, one_mul, hmn,
                    ← Int.cast_abs]
                congr 2
                refine Finset.prod_congr rfl fun j _ => by rw [abs_pow, ← Int.cast_abs]
        calc (|c α| : ℝ) * (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2)
            ≤ ((∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                  (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                  (monomProd q μ : ℝ) ^ (2 * m + 1)) *
                (monomProd q (fun i => (α.2 i).val) : ℝ) ^ m) *
                (monomProd q (fun i => (α.2 i).val) : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hc_abs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = ∑ μ ∈ S_slice α, (|P_slice α μ| : ℝ) *
                (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
                (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
              rw [mul_assoc, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [mul_assoc]; congr 1
              have hRμ_pos : (0 : ℝ) < (monomProd q μ : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              have hRε_pos : (0 : ℝ) < (monomProd q (fun i => (α.2 i).val) : ℝ) := by
                exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hq_pos i) _
              rw [hmonom_split μ α.2]; push_cast
              rw [Real.mul_rpow (pow_nonneg hRμ_pos.le _) hRε_pos.le,
                  ← Real.rpow_natCast (monomProd q μ : ℝ) 2,
                  ← Real.rpow_mul hRμ_pos.le,
                  Real.rpow_add hRε_pos, Real.rpow_natCast]
              have hexp : ((2 : ℕ) : ℝ) * ((m : ℝ) + (1 : ℝ) / 2) = ((2 * m + 1 : ℕ) : ℝ) := by
                push_cast; ring
              rw [hexp, Real.rpow_natCast]
    _ = ∑ lam ∈ S_box, (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
          (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2) := by
        symm
        let g_idx : (Fin (d + 1) → ℕ) → SignedIdx (d + 1) := fun lam =>
          (⟨if sgn lam = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
           fun i => ⟨lam i % 2, Nat.mod_lt _ (by norm_num)⟩)
        have hfib := (Finset.sum_fiberwise_of_maps_to (s := S_box)
          (t := (Finset.univ : Finset (SignedIdx (d + 1)))) (g := g_idx)
          (f := fun lam => (|P lam| : ℝ) * (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
            (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2))
          (fun _ _ => Finset.mem_univ _)).symm
        rw [hfib]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hfilt_eq : S_box.filter (fun lam => g_idx lam = α) =
            S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
              ∀ i, lam i % 2 = (α.2 i).val) := by
          ext lam
          simp only [g_idx, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, funext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (f := fun μ => (|P_slice α μ| : ℝ) *
          (∏ j : Fin d, (|etaCoord b (fun i => 2 * μ i + (α.2 i).val) j| : ℝ) ^ (τ j)) *
          (monomProd q (fun i => 2 * μ i + (α.2 i).val) : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2))
          (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / 2) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2.2
          have hm2 := (Finset.mem_filter.mp h2).2.2
          funext i
          have hdiv : lam₁ i / 2 = lam₂ i / 2 := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) 2
          have h2' := Nat.div_add_mod (lam₂ i) 2
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          have hmod := (Finset.mem_filter.mp hlam).2.2
          have hrec : (fun i => 2 * (lam i / 2) + (α.2 i).val) = lam := by
            funext i; rw [← hmod i]; exact Nat.div_add_mod (lam i) 2
          dsimp only [P_slice]; rw [hrec]

set_option maxHeartbeats 800000 in

theorem signed_phase2_halving_step {p d h_R h0 Δ T V : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hhR : 4 ≤ h_R) (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T)
    {q : Fin (d + 1) → ℕ} (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ}
    (hbd_ne : (u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ) ≠ 0)
    (hdvd : ((p : ℤ) ^ V) ∣ (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)))
    (hV : h_R * Δ + 2 * padicValInt p ((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) + 4 ≤ V)
    {S_box : Finset (Fin (d + 1) → ℕ)} {P : (Fin (d + 1) → ℕ) → ℤ}
    {sgn : (Fin (d + 1) → ℕ) → ℤ} (lam0 : Fin (d + 1) → ℕ)
    (hsgn : ∀ lam ∈ S_box, sgn lam = 1 ∨ sgn lam = -1)
    (hsgn0 : sgn lam0 = 1 ∨ sgn lam0 = -1)
    (hcoset : ∀ lam ∈ S_box, (p : ℤ) ∣ (sgn lam * (monomProd q lam : ℤ) - sgn lam0 * (monomProd q lam0 : ℤ)))
    (hzero : ∀ (m : ℕ), m < h_R → ∀ (τ' : Fin d → ℕ), (∑ j : Fin d, τ' j) ≤ T →
      PsiSigned q (fun i => (u i : ℤ) - (v i : ℤ)) S_box P sgn m τ' = 0)
    (harch : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      (∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2)) ^ (2 ^ (d + 2)) <
        (p : ℝ) ^ (h_R * Δ / 4)) :
    let b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
    let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
      (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
        ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
    let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
      P (fun i => 2 * μ i + (α.2 i).val)
    ∃ sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ,
      (∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1) ∧
      (∀ (α : SignedIdx (d + 1)) (μ₁ μ₂ : Fin (d + 1) → ℕ),
        μ₁ ∈ S_slice α → μ₂ ∈ S_slice α →
        (p : ℤ) ∣ (sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ))) ∧
      (∀ (α : SignedIdx (d + 1)) (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
        PsiSigned q b (S_slice α) (P_slice α) (sgn_slice α) (2 * m + 1) τ = 0) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  set S : ℕ := h_R * Δ
  set M : ℕ := S / 4
  have hS4 : 4 ≤ S := by dsimp only [S]; nlinarith only [hhR, hΔ]
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  set S_log : ℕ := S + 2 * r_bd + 4
  set β : (Fin (d + 1) → ℕ) → ℚ := fun lam => betaP5 S_log q (sgn lam) (sgn lam0) lam lam0
  set α_fun : (Fin (d + 1) → ℕ) → ℚ := fun lam => alphaP5 p S_log q b lam lam0
  let S_slice : SignedIdx (d + 1) → Finset (Fin (d + 1) → ℕ) := fun α =>
    (S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
      ∀ i, lam i % 2 = (α.2 i).val)).image (fun lam i => lam i / 2)
  let P_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
    P (fun i => 2 * μ i + (α.2 i).val)
  have hmonom_ndvd : ∀ e : Fin (d + 1) → ℕ, ¬ p ∣ monomProd q e := fun e =>
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right fun i _ =>
      (hp.coprime_iff_not_dvd.mpr (hq i)).pow_right _)
  have hmonom_split : ∀ (μ : Fin (d + 1) → ℕ) (ε : Fin (d + 1) → Fin 2),
      monomProd q (fun i => 2 * μ i + (ε i).val) =
        monomProd q μ ^ 2 * monomProd q (fun i => (ε i).val) := fun μ ε => by
    dsimp only [monomProd]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by rw [pow_add, mul_comm 2 (μ i), pow_mul]

  obtain ⟨g, hg_ndvd, hg_nsq⟩ := exists_quad_nonresidue_nat hp hp2
  have hneg1_ndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun hd =>
    (Nat.prime_iff_prime_int.mp hp).not_unit (isUnit_of_dvd_one (dvd_neg.mp hd))
  obtain ⟨r_neg, hr_neg_ndvd, hr_neg_sq⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hneg1_ndvd
  have hex_r : ∀ i : Fin (d + 1), ∃ r : Zsqrtd (g : ℤ),
      ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r ∧
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (r ^ 2 - (q i : Zsqrtd (g : ℤ))) := fun i => by
    have hqi : ¬ (p : ℤ) ∣ (q i : ℤ) := fun h => hq i (Int.natCast_dvd_natCast.mp h)
    obtain ⟨r, h1, h2⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hqi
    exact ⟨r, h1, by simpa only [Int.cast_natCast] using h2⟩
  choose r hr_ndvd hr_sq using hex_r
  have hs0_ndvd : ¬ (p : ℤ) ∣ (sgn lam0 * (monomProd q lam0 : ℤ)) := fun hd => by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hsgn0 with h | h <;> rw [h] at h1
      · exact hp_int.not_unit (isUnit_of_dvd_one h1)
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp h1))
    · exact hmonom_ndvd lam0 (Int.natCast_dvd_natCast.mp h2)
  obtain ⟨r0, hr0_ndvd, hr0_sq⟩ := exists_zsqrtd_sq_root_mod hp hp2 hM1 hg_ndvd hg_nsq hs0_ndvd
  let r_base : SignedIdx (d + 1) → Zsqrtd (g : ℤ) := fun α =>
    r_neg ^ α.1.val * ∏ i : Fin (d + 1), r i ^ (α.2 i).val

  have hr_base_sq : ∀ α : SignedIdx (d + 1),
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((r_base α) ^ 2 -
          (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
    intro α
    set Pz : Zsqrtd (g : ℤ) := (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ))
    have h1 : Pz ∣ ((r_neg ^ α.1.val) ^ 2 - ((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))) := by
      have hcases : α.1.val = 0 ∨ α.1.val = 1 := by omega
      rcases hcases with h | h
      · simp [h]
      · simp only [h, pow_one, ↓reduceIte, Int.cast_neg, Int.cast_one]; exact hr_neg_sq
    have h2 : Pz ∣ ((∏ i : Fin (d + 1), r i ^ (α.2 i).val) ^ 2 -
        ((monomProd q (fun i => (α.2 i).val) : ℤ) : Zsqrtd (g : ℤ))) := by
      rw [← Finset.prod_pow]; dsimp only [monomProd]; push_cast
      have hprod_dvd : ∀ s : Finset (Fin (d + 1)),
          Pz ∣ ((∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) - ∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih =>
          rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
          have hx : Pz ∣ ((r x ^ (α.2 x).val) ^ 2 - (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val) := by
            have hc : (α.2 x).val = 0 ∨ (α.2 x).val = 1 := by omega
            rcases hc with h | h <;> simp [h, hr_sq x]
          have hrew : (r x ^ (α.2 x).val) ^ 2 * (∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) -
              (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val * (∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) =
              ((r x ^ (α.2 x).val) ^ 2 - (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val) *
                (∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) +
              (q x : Zsqrtd (g : ℤ)) ^ (α.2 x).val *
                ((∏ i ∈ s, (r i ^ (α.2 i).val) ^ 2) - ∏ i ∈ s, (q i : Zsqrtd (g : ℤ)) ^ (α.2 i).val) := by ring
          rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right ih _)
      exact hprod_dvd Finset.univ
    dsimp only [r_base]
    rw [mul_pow, Int.cast_mul]
    set A1 := (r_neg ^ α.1.val) ^ 2
    set B1 := ((if α.1.val = 1 then (-1 : ℤ) else 1 : ℤ) : Zsqrtd (g : ℤ))
    set A2 := (∏ i : Fin (d + 1), r i ^ (α.2 i).val) ^ 2
    set B2 := ((monomProd q (fun i => (α.2 i).val) : ℤ) : Zsqrtd (g : ℤ))
    have hrew : A1 * A2 - B1 * B2 = (A1 - B1) * A2 + B1 * (A2 - B2) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_left h1 A2) (dvd_mul_of_dvd_right h2 B1)
  have hr_base_ndvd : ∀ α : SignedIdx (d + 1), ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ r_base α := by
    intro α hd
    have hsq : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (r_base α) ^ 2 := dvd_pow hd (by norm_num)
    have h1 := hr_base_sq α
    have hp_dvd_pM : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) := by
      have : (p : ℤ) ∣ (p : ℤ) ^ M := dvd_pow_self _ (by omega)
      rcases this with ⟨k, hk⟩
      exact ⟨(k : Zsqrtd (g : ℤ)), by rw [hk, Int.cast_mul]⟩
    have hsub := dvd_sub hsq (dvd_trans hp_dvd_pM h1)
    rw [sub_sub_cancel] at hsub
    rw [zsqrtd_int_dvd_iff] at hsub
    have hre : (p : ℤ) ∣ ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) := by
      have := hsub.1
      rwa [Zsqrtd.re_intCast] at this
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hre with hsign | hmon
    · split_ifs at hsign
      · exact hp_int.not_unit (isUnit_of_dvd_one (dvd_neg.mp hsign))
      · exact hp_int.not_unit (isUnit_of_dvd_one hsign)
    · exact hmonom_ndvd _ (Int.natCast_dvd_natCast.mp hmon)

  let sgn_slice : SignedIdx (d + 1) → (Fin (d + 1) → ℕ) → ℤ := fun α μ =>
    if ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0) then 1 else -1
  have hsgn_slice_valid : ∀ α μ, sgn_slice α μ = 1 ∨ sgn_slice α μ = -1 := fun α μ => by
    dsimp only [sgn_slice]; split_ifs <;> simp

  have hsgn_slice_mod_p : ∀ (α : SignedIdx (d + 1)) (μ : Fin (d + 1) → ℕ),
      μ ∈ S_slice α →
      ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0) := by
    intro α μ hμ
    obtain ⟨lam, hlam_f, hlam_eq⟩ := Finset.mem_image.mp hμ
    obtain ⟨hlam_box, hlam_δ, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
    have hrec : lam = fun i => 2 * μ i + (α.2 i).val := by
      funext i; rw [← hlam_eq, ← hlam_mod i]; exact (Nat.div_add_mod (lam i) 2).symm
    have hsgn_lam_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
      rcases hsgn lam hlam_box with h1 | h1 <;> simp [h1] at hlam_δ ⊢ <;> omega

    have hsq_p : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 - r0 ^ 2) := by
      have hp_dvd_pM : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) := by
        rcases dvd_pow_self (p : ℤ) (by omega : M ≠ 0) with ⟨k, hk⟩
        exact ⟨(k : Zsqrtd (g : ℤ)), by rw [hk, Int.cast_mul]⟩
      have hA : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 -
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [hsgn_lam_eq, hrec, hmonom_split μ α.2, mul_pow]
        have h1 := dvd_trans hp_dvd_pM (hr_base_sq α)
        have hrew : (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 * (r_base α) ^ 2 -
            (((if α.1.val = 1 then (-1 : ℤ) else 1) * ((monomProd q μ ^ 2 * monomProd q (fun i => (α.2 i).val) : ℕ) : ℤ) : ℤ) : Zsqrtd (g : ℤ)) =
            (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 *
              ((r_base α) ^ 2 - (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right h1 _
      have hB : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [← Int.cast_sub, zsqrtd_int_dvd_iff]
        exact ⟨by simpa [Zsqrtd.re_intCast] using hcoset lam hlam_box, by simp [Zsqrtd.im_intCast]⟩
      have hC : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ)) - r0 ^ 2) :=
        dvd_neg.mp (by simpa only [neg_sub] using dvd_trans hp_dvd_pM hr0_sq)
      have hrew : ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 - r0 ^ 2 =
          (((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) ^ 2 -
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ)) - r0 ^ 2) := by ring
      rw [hrew]; exact dvd_add (dvd_add hA hB) hC
    rcases zsqrtd_sq_eq_mod_prime_cases hp hg_nsq hsq_p with hminus | hplus
    · dsimp only [sgn_slice]; rw [if_pos hminus]; simpa using hminus
    · dsimp only [sgn_slice]
      by_cases hm : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0)
      · rw [if_pos hm]; simpa using hm
      · rw [if_neg hm]
        have hrew : ((-1 : ℤ) : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α - r0 =
            -((monomProd q μ : Zsqrtd (g : ℤ)) * r_base α + r0) := by push_cast; ring
        rw [hrew]; exact dvd_neg.mpr hplus

  have hcoset_pres : ∀ (α : SignedIdx (d + 1)) (μ₁ μ₂ : Fin (d + 1) → ℕ),
      μ₁ ∈ S_slice α → μ₂ ∈ S_slice α →
      (p : ℤ) ∣ (sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ)) := by
    intro α μ₁ μ₂ h1 h2
    have hd1 := hsgn_slice_mod_p α μ₁ h1
    have hd2 := hsgn_slice_mod_p α μ₂ h2
    have hdiff := dvd_sub hd1 hd2
    have hrew : ((sgn_slice α μ₁ : Zsqrtd (g : ℤ)) * (monomProd q μ₁ : Zsqrtd (g : ℤ)) * r_base α - r0) -
        ((sgn_slice α μ₂ : Zsqrtd (g : ℤ)) * (monomProd q μ₂ : Zsqrtd (g : ℤ)) * r_base α - r0) =
        ((sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ) : ℤ) : Zsqrtd (g : ℤ)) *
          r_base α := by push_cast; ring
    rw [hrew] at hdiff

    set diff_int : ℤ := sgn_slice α μ₁ * (monomProd q μ₁ : ℤ) - sgn_slice α μ₂ * (monomProd q μ₂ : ℤ)
    by_contra hndvd
    rw [zsqrtd_int_dvd_iff] at hdiff
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,
      zero_mul, add_zero, mul_zero] at hdiff
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hre : (p : ℤ) ∣ (r_base α).re := (hp_int.dvd_or_dvd hdiff.1).resolve_left hndvd
    have him : (p : ℤ) ∣ (r_base α).im := (hp_int.dvd_or_dvd hdiff.2).resolve_left hndvd
    exact hr_base_ndvd α (zsqrtd_int_dvd_iff.mpr ⟨hre, him⟩)

  have h2_ndvd_p : ¬ 2 ∣ p := fun h2 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2; omega
  have hp_ndvd_2 : ¬ p ∣ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h; omega
  have hcop_2p : Nat.Coprime 2 (p ^ S) := (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_p).pow_right S
  have hbez2 := Nat.gcd_eq_gcd_ab 2 (p ^ S)
  rw [hcop_2p.gcd_eq_one] at hbez2
  set d2 : ℤ := Nat.gcdA 2 (p ^ S)
  have hd2 : ((p : ℤ) ^ S) ∣ (2 * d2 - 1) :=
    ⟨-Nat.gcdB 2 (p ^ S), by
      have h1 : (1 : ℤ) = 2 * d2 + (p : ℤ) ^ S * Nat.gcdB 2 (p ^ S) := by exact_mod_cast hbez2
      linarith only [h1]⟩

  have hex_eint : ∀ lam : Fin (d + 1) → ℕ, ∃ e : ℤ,
      lam ∈ S_box →
      ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e : ℚ)) := fun lam => by
    by_cases hlam : lam ∈ S_box
    · obtain ⟨hβ1, _, _⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
        (hsgn lam hlam) hsgn0 (hcoset lam hlam)
      have hβ2 : ValGe p 1 (β lam / 2) := by
        simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
      obtain ⟨e, he⟩ := exists_int_approx_of_valGe0 (valGe1_truncExp hp5 hβ2 S) M
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hlam⟩
  choose e_int he_int using hex_eint

  have heint_zsqrtd : ∀ (α : SignedIdx (d + 1)) (μ : Fin (d + 1) → ℕ) (hμ : μ ∈ S_slice α),
      let lam : Fin (d + 1) → ℕ := fun i => 2 * μ i + (α.2 i).val
      (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α -
          (e_int lam : Zsqrtd (g : ℤ)) * r0) := by
    intro α μ hμ lam
    obtain ⟨lam', hlam'_f, hlam'_eq⟩ := Finset.mem_image.mp hμ
    obtain ⟨hlam'_box, hlam'_δ, hlam'_mod⟩ := Finset.mem_filter.mp hlam'_f
    have hlam_eq : lam = lam' := by
      funext i; dsimp only [lam]; rw [← hlam'_eq, ← hlam'_mod i]; exact Nat.div_add_mod (lam' i) 2
    have hlam_box : lam ∈ S_box := hlam_eq ▸ hlam'_box
    have hsgn_lam_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
      rw [hlam_eq]
      rcases hsgn lam' hlam'_box with h1 | h1 <;> simp [h1] at hlam'_δ ⊢ <;> omega
    obtain ⟨hβ1, _, _⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
      (hsgn lam hlam_box) hsgn0 (hcoset lam hlam_box)
    have hβ2 : ValGe p 1 (β lam / 2) := by
      simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
    have he_approx : ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e_int lam : ℚ)) := he_int lam hlam_box

    have he_mod_p : (p : ℤ) ∣ (e_int lam - 1) := by
      have h1 := valGe1_truncExp_sub_one hp5 (by omega : 1 ≤ S) hβ2
      have h2 := valGe_mono (by omega : (1 : ℤ) ≤ (M : ℤ)) he_approx
      have hsub : ((e_int lam - 1 : ℤ) : ℚ) = (truncExp S (β lam / 2) - 1) - (truncExp S (β lam / 2) - (e_int lam : ℚ)) := by
        push_cast; ring
      have hv : ValGe p 1 ((e_int lam - 1 : ℤ) : ℚ) := by rw [hsub]; exact valGe_sub h1 h2
      simpa using dvd_int_of_valGe hv

    have he_sq_int : ((p : ℤ) ^ M) ∣
        (e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) - sgn lam * (monomProd q lam : ℤ)) := by
      have hpow2 := valGe1_truncExp_pow hp5 S hβ2 2
      have h2mul : ((2 : ℕ) : ℚ) * (β lam / 2) = β lam := by push_cast; ring
      rw [h2mul] at hpow2
      have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
        have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
        have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
          have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
          exact_mod_cast this
        exact_mod_cast mul_ne_zero h1 h2
      have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
        valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam_box)
      have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
          (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
        have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
        have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
            ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
        rw [h1γ] at h; exact h
      have he_sq_diff : ValGe p (M : ℤ) ((e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2) := by
        have hrew : (e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2 =
            -(truncExp S (β lam / 2) - (e_int lam : ℚ)) * ((e_int lam : ℚ) + truncExp S (β lam / 2)) := by ring
        rw [hrew]
        have hsum0 : ValGe p 0 ((e_int lam : ℚ) + truncExp S (β lam / 2)) :=
          valGe_add (valGe_int_zero _) (valGe1_truncExp hp5 hβ2 S)
        simpa using valGe_mul (valGe_neg he_approx) hsum0
      have hdiv_val : ValGe p (M : ℤ)
          ((e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
        have hrew : (e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
            ((e_int lam : ℚ) ^ 2 - (truncExp S (β lam / 2)) ^ 2) +
            ((truncExp S (β lam / 2)) ^ 2 - truncExp S (β lam)) +
            (truncExp S (β lam) - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by ring
        rw [hrew]
        exact valGe_add (valGe_add he_sq_diff (valGe_mono (by dsimp only [M]; omega) hpow2))
          (valGe_mono (by dsimp only [M]; omega) hinv)
      have hmul := valGe_mul hdiv_val (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ)))
      have hrew : ((e_int lam : ℚ) ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) *
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
          ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) - sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) := by
        rw [sub_mul, div_mul_cancel₀ _ hs0_ne]; push_cast; ring
      rw [hrew, add_zero] at hmul
      exact dvd_int_of_valGe hmul

    set U_z : Zsqrtd (g : ℤ) := (sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α
    set V_z : Zsqrtd (g : ℤ) := (e_int lam : Zsqrtd (g : ℤ)) * r0
    have hUV_sq : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z ^ 2 - V_z ^ 2) := by
      have hsgn_sq : ((sgn_slice α μ : Zsqrtd (g : ℤ)) ^ 2) = 1 := by
        rcases hsgn_slice_valid α μ with h | h <;> rw [h] <;> norm_num
      have hA : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (U_z ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
        dsimp only [U_z]
        rw [mul_pow, mul_pow, hsgn_sq, one_mul, hsgn_lam_eq,
            show lam = fun i => 2 * μ i + (α.2 i).val from rfl, hmonom_split μ α.2]
        have hrew : (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 * (r_base α) ^ 2 -
            (((if α.1.val = 1 then (-1 : ℤ) else 1) * ((monomProd q μ ^ 2 * monomProd q (fun i => (α.2 i).val) : ℕ) : ℤ) : ℤ) : Zsqrtd (g : ℤ)) =
            (monomProd q μ : Zsqrtd (g : ℤ)) ^ 2 *
              ((r_base α) ^ 2 - (((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right (hr_base_sq α) _
      have hB : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ))) := by
        rw [← Int.cast_sub, zsqrtd_int_dvd_iff]
        refine ⟨?_, by rw [Zsqrtd.im_intCast]; exact dvd_zero _⟩
        rw [Zsqrtd.re_intCast]
        have hneg := dvd_neg.mpr he_sq_int
        simpa only [neg_sub] using hneg
      have hC : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          (((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) - V_z ^ 2) := by
        dsimp only [V_z]; rw [mul_pow]
        have hrew : ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) -
            (e_int lam : Zsqrtd (g : ℤ)) ^ 2 * r0 ^ 2 =
            -(e_int lam : Zsqrtd (g : ℤ)) ^ 2 * (r0 ^ 2 - ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : Zsqrtd (g : ℤ))) := by
          push_cast; ring
        rw [hrew]; exact dvd_mul_of_dvd_right hr0_sq _
      have hrew : U_z ^ 2 - V_z ^ 2 =
          (U_z ^ 2 - ((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ))) +
          (((sgn lam * (monomProd q lam : ℤ) : ℤ) : Zsqrtd (g : ℤ)) -
            ((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ))) +
          (((e_int lam ^ 2 * (sgn lam0 * (monomProd q lam0 : ℤ)) : ℤ) : Zsqrtd (g : ℤ)) - V_z ^ 2) := by ring
      rw [hrew]; exact dvd_add (dvd_add hA hB) hC
    have hUV_not_plus : ¬ ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z + V_z) := by
      intro hd_plus
      have hd1 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (U_z - r0) := hsgn_slice_mod_p α μ hμ
      have hd2 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ (V_z - r0) := by
        dsimp only [V_z]
        have hrew : (e_int lam : Zsqrtd (g : ℤ)) * r0 - r0 = ((e_int lam - 1 : ℤ) : Zsqrtd (g : ℤ)) * r0 := by
          push_cast; ring
        rw [hrew]
        have h1 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((e_int lam - 1 : ℤ) : Zsqrtd (g : ℤ)) :=
          zsqrtd_int_dvd_iff.mpr ⟨by simpa [Zsqrtd.re_intCast] using he_mod_p, by simp [Zsqrtd.im_intCast]⟩
        exact dvd_mul_of_dvd_left h1 r0
      have h2r0 : ((p : ℤ) : Zsqrtd (g : ℤ)) ∣ ((2 : ℤ) * r0) := by
        have hrew : (2 : ℤ) * r0 = (U_z + V_z) - (U_z - r0) - (V_z - r0) := by push_cast; ring
        rw [hrew]; exact dvd_sub (dvd_sub hd_plus hd1) hd2
      rw [zsqrtd_int_dvd_iff] at h2r0
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have h2_ndvd : ¬ (p : ℤ) ∣ 2 := fun h => hp_ndvd_2 (Int.ofNat_dvd.mp h)
      have hre : (p : ℤ) ∣ r0.re := by
        have : (p : ℤ) ∣ (2 * r0.re) := by simpa [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using h2r0.1
        exact (hp_int.dvd_or_dvd this).resolve_left h2_ndvd
      have him : (p : ℤ) ∣ r0.im := by
        have : (p : ℤ) ∣ (2 * r0.im) := by simpa [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] using h2r0.2
        exact (hp_int.dvd_or_dvd this).resolve_left h2_ndvd
      exact hr0_ndvd (zsqrtd_int_dvd_iff.mpr ⟨hre, him⟩)
    exact zsqrtd_sq_sub_dvd_pow hp hg_nsq hUV_sq hUV_not_plus

  have hslice_eta_zero : ∀ (m : ℕ), m < h0 → ∀ (τ : Fin d → ℕ), (∑ j : Fin d, τ j) ≤ T - Δ →
      ∀ (α : SignedIdx (d + 1)),
        ∑ μ ∈ S_slice α, P_slice α μ *
          (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
          (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) = 0 := by
    intro m hm τ hτ

    set x0 : ℤ := (m : ℤ) + d2
    have heval := signed_truncExpPoly_aux_eval_valGe hp5 hhR hΔ hq hbd_ne hdvd hV lam0 hsgn hsgn0 hcoset
      1 0 τ (fun m' τ' hτ' => by
        have : 1 * m'.val + 0 = m'.val := by omega
        rw [this]; exact hzero m'.val m'.isLt τ' (by omega)) x0

    have hsum_int_dvd : ((p : ℤ) ^ M) ∣
        ∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
          (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam := by
      have hs0_ne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ≠ 0 := by
        have h1 : sgn lam0 ≠ 0 := by rcases hsgn0 with h | h <;> rw [h] <;> norm_num
        have h2 : (monomProd q lam0 : ℤ) ≠ 0 := by
          have : monomProd q lam0 ≠ 0 := fun h0 => hmonom_ndvd lam0 (h0 ▸ dvd_zero p)
          exact_mod_cast this
        exact_mod_cast mul_ne_zero h1 h2
      have hterm_diff : ∀ lam ∈ S_box,
          ValGe p (M : ℤ)
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ)) := by
        intro lam hlam
        obtain ⟨hβ1, hα1, hβα⟩ := coset_alpha_congr_p5 hp5 (by omega : 2 ≤ S) hq hbd_ne hdvd hV
          (hsgn lam hlam) hsgn0 (hcoset lam hlam)
        have hβ2 : ValGe p 1 (β lam / 2) := by
          simpa only [Nat.cast_ofNat] using valGe_div_nat_of_not_dvd hβ1 hp_ndvd_2
        have hx0_congr : ValGe p (M : ℤ) ((x0 : ℚ) * α_fun lam - ((m : ℚ) * β lam + β lam / 2)) := by
          have h1 : ValGe p (M : ℤ) ((x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam) := by
            have hrew : (x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam = -(x0 : ℚ) * (β lam - α_fun lam) := by ring
            rw [hrew]; exact valGe_mono (by dsimp only [M]; omega)
              (valGe_mul (valGe_neg (valGe_int_zero (p := p) x0)) hβα)
          have h2 : ValGe p (M : ℤ) ((x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2)) := by
            have hrew : (x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2) =
                ((2 * d2 - 1 : ℤ) : ℚ) * (β lam / 2) := by dsimp only [x0]; push_cast; ring
            rw [hrew]; exact valGe_mono (by dsimp only [M]; omega) (valGe_mul (valGe_int_of_dvd hd2) hβ2)
          have hrew : (x0 : ℚ) * α_fun lam - ((m : ℚ) * β lam + β lam / 2) =
              ((x0 : ℚ) * α_fun lam - (x0 : ℚ) * β lam) +
              ((x0 : ℚ) * β lam - ((m : ℚ) * β lam + β lam / 2)) := by ring
          rw [hrew]; exact valGe_add h1 h2
        have harg1 : ValGe p 1 ((x0 : ℚ) * α_fun lam) := by
          simpa using valGe_mul (valGe_int_zero (p := p) x0) hα1
        have hmβ : ValGe p 1 ((m : ℚ) * β lam) := by
          simpa using valGe_mul (valGe_nat_zero (p := p) m) hβ1
        have hstep1 := valGe1_truncExp_sub hp5 S harg1 (valGe_add hmβ hβ2) hx0_congr
        have hstep2 : ValGe p (M : ℤ) (-(truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / 2) -
            truncExp S ((m : ℚ) * β lam + β lam / 2))) :=
          valGe_mono (by dsimp only [M]; omega) (valGe_neg (valGe1_truncExp_add hp5 S hmβ hβ2))
        have hγ_lam : ValGe p 1 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) :=
          valGe1_int_ratio_sub_one hs0_ndvd (hcoset lam hlam)
        have hstep3 : ValGe p (M : ℤ)
            (truncExp S ((m : ℚ) * β lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
          have hp_pow := valGe_neg (valGe1_truncExp_pow hp5 S hβ1 m)
          have hinv : ValGe p ((S - S / 4 : ℕ) : ℤ)
              (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) := by
            have h := valGe1_truncExp_truncLog_le hp5 (S := S) (S' := S_log) (by omega) (by dsimp only [S_log]; omega) hγ_lam
            have h1γ : 1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) =
                ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) / ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) := by ring
            rw [h1γ] at h; exact h
          have ha0 := valGe1_truncExp hp5 hβ1 S
          have hb0 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
            have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
                1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
            rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
          have hpow_d : ValGe p ((S - S / 4 : ℕ) : ℤ)
              ((truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
            have hfact : (truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
                (truncExp S (β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ))) *
                ∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
                  (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                    ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j) := by
              cases hm' : m with
              | zero => simp
              | succ k =>
                have := geom_sum₂_mul (truncExp S (β lam))
                  (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                    ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) (k + 1)
                rw [mul_comm] at this; exact this.symm
            rw [hfact]
            have hg0 : ValGe p 0 (∑ j ∈ Finset.range m, (truncExp S (β lam)) ^ j *
                (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ (m - 1 - j)) :=
              valGe_sum fun j _ => by simpa using valGe_mul (valGe_pow ha0 j) (valGe_pow hb0 _)
            simpa using valGe_mul hinv hg0
          have hrew : truncExp S ((m : ℚ) * β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m =
              -((truncExp S (β lam)) ^ m - truncExp S ((m : ℚ) * β lam)) +
              ((truncExp S (β lam)) ^ m - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by ring
          rw [hrew]; exact valGe_mono (by dsimp only [M]; omega) (valGe_add hp_pow hpow_d)
        have hstep4 : ValGe p (M : ℤ) (truncExp S (β lam / 2) - (e_int lam : ℚ)) := he_int lam hlam
        have hratio0 : ValGe p 0 ((((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) := by
          have h1 : ValGe p 0 (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) := by
            have h1γ : ((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) =
                1 + (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                  ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) - 1) := by ring
            rw [h1γ]; exact valGe_add (valGe_nat_zero 1) (valGe_mono (by omega) hγ_lam)
          simpa using valGe_pow h1 m
        have hrew : truncExp S ((x0 : ℚ) * α_fun lam) -
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ) =
            (truncExp S ((x0 : ℚ) * α_fun lam) - truncExp S ((m : ℚ) * β lam + β lam / 2)) +
            (-(truncExp S ((m : ℚ) * β lam) * truncExp S (β lam / 2) -
              truncExp S ((m : ℚ) * β lam + β lam / 2))) +
            (truncExp S ((m : ℚ) * β lam) - (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m) * truncExp S (β lam / 2) +
            (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
              ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m *
              (truncExp S (β lam / 2) - (e_int lam : ℚ)) := by ring
        rw [hrew]
        refine valGe_add (valGe_add (valGe_add hstep1 hstep2) ?_) ?_
        · simpa using valGe_mul hstep3 (valGe1_truncExp hp5 hβ2 S)
        · simpa using valGe_mul hratio0 hstep4
      have hdiff_all : ValGe p (M : ℤ)
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ))) := by
        refine valGe_sum fun lam hlam => ?_
        have hP0 : ValGe p 0 ((P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j)) := by
          have h1 : ValGe p 0 (P lam : ℚ) := valGe_int_zero _
          have h2 : ValGe p 0 (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) := by
            simpa using valGe_prod (p := p) (s := Finset.univ)
              (f := fun j : Fin d => (etaCoord b lam j : ℚ) ^ τ j) (g := fun _ => 0)
              (fun j _ => by simpa using valGe_pow (valGe_int_zero (p := p) (etaCoord b lam j)) (τ j))
          simpa using valGe_mul h1 h2
        simpa using valGe_mul hP0 (hterm_diff lam hlam)
      have heval' : ValGe p (M : ℤ)
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            truncExp S ((x0 : ℚ) * α_fun lam)) := by
        simpa only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero] using heval
      have hsub := valGe_sub heval' hdiff_all
      have hrew : (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            truncExp S ((x0 : ℚ) * α_fun lam)) -
          (∑ lam ∈ S_box, (P lam : ℚ) * (∏ j : Fin d, (etaCoord b lam j : ℚ) ^ τ j) *
            (truncExp S ((x0 : ℚ) * α_fun lam) -
              (((sgn lam * (monomProd q lam : ℤ) : ℤ) : ℚ) /
                ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ)) ^ m * (e_int lam : ℚ))) =
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) /
            ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m := by
        push_cast; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun lam _ => by rw [div_pow]; ring
      rw [hrew] at hsub
      have hpow0 : ValGe p 0 (((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m) := by
        have h1 := valGe_pow (valGe_int_zero (p := p) (sgn lam0 * (monomProd q lam0 : ℤ))) m
        rwa [mul_zero] at h1
      have hmul := valGe_mul hsub hpow0
      have hne : ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m ≠ 0 := pow_ne_zero m hs0_ne
      have hcancel : ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) /
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m *
          ((sgn lam0 * (monomProd q lam0 : ℤ) : ℤ) : ℚ) ^ m =
          ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : ℚ) := div_mul_cancel₀ _ hne
      rw [hcancel, add_zero] at hmul
      exact dvd_int_of_valGe hmul

    let c : SignedIdx (d + 1) → ℤ := fun α =>
      (∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) *
      ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m
    have hrad_sum_dvd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
        ∑ α : SignedIdx (d + 1), (c α : Zsqrtd (g : ℤ)) * r_base α := by

      have h1 : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
            ((e_int lam : Zsqrtd (g : ℤ)) * r0) := by
        have hpull : ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int lam : Zsqrtd (g : ℤ)) * r0) =
            ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : Zsqrtd (g : ℤ)) * r0 := by
          push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun lam _ => by ring
        rw [hpull]
        have hd : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
            ((∑ lam ∈ S_box, P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m * e_int lam : ℤ) : Zsqrtd (g : ℤ)) :=
          zsqrtd_int_dvd_iff.mpr ⟨by rw [Zsqrtd.re_intCast]; exact hsum_int_dvd, by rw [Zsqrtd.im_intCast]; exact dvd_zero _⟩
        exact dvd_mul_of_dvd_left hd r0

      let g_idx : (Fin (d + 1) → ℕ) → SignedIdx (d + 1) := fun lam =>
        (⟨if sgn lam = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
         fun i => ⟨lam i % 2, Nat.mod_lt _ (by norm_num)⟩)
      have hfib : ∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
            (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
            ((e_int lam : Zsqrtd (g : ℤ)) * r0) =
          ∑ α : SignedIdx (d + 1), ∑ μ ∈ S_slice α,
            ((P_slice α μ * (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
              ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              ((sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m)) : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int (fun i => 2 * μ i + (α.2 i).val) : Zsqrtd (g : ℤ)) * r0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S_box)
          (t := (Finset.univ : Finset (SignedIdx (d + 1)))) (g := g_idx) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hfilt_eq : S_box.filter (fun lam => g_idx lam = α) =
            S_box.filter (fun lam => (if sgn lam = 1 then 0 else 1) = α.1.val ∧
              ∀ i, lam i % 2 = (α.2 i).val) := by
          ext lam; simp only [g_idx, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, funext_iff]
        rw [hfilt_eq]
        symm
        refine (Finset.sum_image (g := fun (lam : Fin (d + 1) → ℕ) i => lam i / 2) ?_).trans ?_
        · intro lam₁ h1 lam₂ h2 heq
          have hm1 := (Finset.mem_filter.mp h1).2.2; have hm2 := (Finset.mem_filter.mp h2).2.2
          funext i; have hdiv : lam₁ i / 2 = lam₂ i / 2 := congrFun heq i
          have h1' := Nat.div_add_mod (lam₁ i) 2; have h2' := Nat.div_add_mod (lam₂ i) 2
          rw [hm1 i, hdiv] at h1'; rw [hm2 i] at h2'; omega
        · refine Finset.sum_congr rfl fun lam hlam => ?_
          obtain ⟨hlam_box, hlam_δ, hlam_mod⟩ := Finset.mem_filter.mp hlam
          have hrec : (fun i => 2 * (lam i / 2) + (α.2 i).val) = lam := by
            funext i; rw [← hlam_mod i]; exact Nat.div_add_mod (lam i) 2
          have hsgn_eq : sgn lam = if α.1.val = 1 then -1 else 1 := by
            rcases hsgn lam hlam_box with h1 | h1 <;> simp [h1] at hlam_δ ⊢ <;> omega
          have hsgn_sq : (sgn_slice α (fun i => lam i / 2)) ^ 2 = 1 := by
            rcases hsgn_slice_valid α (fun i => lam i / 2) with h | h <;> rw [h] <;> norm_num
          have hpow_eq : ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
              (sgn lam * (monomProd q lam : ℤ)) ^ m := by
            have hm_eq : monomProd q lam = monomProd q (fun i => lam i / 2) ^ 2 * monomProd q (fun i => (α.2 i).val) := by
              conv_lhs => rw [← hrec]
              exact hmonom_split _ _
            have h2m : (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
                ((monomProd q (fun i => lam i / 2) : ℤ) ^ 2) ^ m := by
              rw [pow_mul, mul_pow, hsgn_sq, one_mul]
            rw [hm_eq, hsgn_eq, h2m, ← mul_pow]
            push_cast; congr 1; ring
          dsimp only [P_slice]; rw [hrec]
          congr 1; exact_mod_cast (by rw [← hpow_eq]; ring :
            P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
              (sgn_slice α (fun i => lam i / 2) * (monomProd q (fun i => lam i / 2) : ℤ)) ^ (2 * m) =
            P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) * (sgn lam * (monomProd q lam : ℤ)) ^ m)
      have hdiff_rad : (((p : ℤ) ^ M : ℤ) : Zsqrtd (g : ℤ)) ∣
          ((∑ α : SignedIdx (d + 1), (c α : Zsqrtd (g : ℤ)) * r_base α) -
            (∑ lam ∈ S_box, ((P lam * (∏ j : Fin d, etaCoord b lam j ^ τ j) *
              (sgn lam * (monomProd q lam : ℤ)) ^ m : ℤ) : Zsqrtd (g : ℤ)) *
              ((e_int lam : Zsqrtd (g : ℤ)) * r0))) := by
        rw [hfib, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun α _ => ?_
        have hc_expand : (c α : Zsqrtd (g : ℤ)) * r_base α =
            ∑ μ ∈ S_slice α,
              ((P_slice α μ * (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ j)) *
                ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m *
                ((sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m)) : ℤ) : Zsqrtd (g : ℤ)) *
              ((sgn_slice α μ : Zsqrtd (g : ℤ)) * (monomProd q μ : Zsqrtd (g : ℤ)) * r_base α) := by
          dsimp only [c]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => by rw [pow_succ]; ring
        rw [hc_expand, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun μ hμ => ?_
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (heint_zsqrtd α μ hμ) _
      have hadd := dvd_add hdiff_rad h1
      simpa only [sub_add_cancel] using hadd

    have hdet_dvd : ((p : ℤ) ^ M) ∣ (signedRadMat q c).det :=
      signedRadMat_padic_dvd hr_neg_sq hr_sq hrad_sum_dvd
    have hc_all_zero : ∀ α : SignedIdx (d + 1), c α = 0 := by
      by_contra hne; push Not at hne
      have hdet_ne : (signedRadMat q c).det ≠ 0 := signedRadMat_det_ne_zero hq_inj hq_prime hne
      have hpM_le : (p : ℝ) ^ M ≤ ‖((signedRadMat q c).det : ℂ)‖ := by
        have hle_z : (p : ℤ) ^ M ≤ |(signedRadMat q c).det| :=
          sqp_int_le_abs_of_dvd hdet_ne hdet_dvd
        have hle_r : (p : ℝ) ^ M ≤ (|(signedRadMat q c).det| : ℝ) := by exact_mod_cast hle_z
        simpa [Complex.norm_intCast] using hle_r
      rw [signedRadMat_det_eq_prod_complex (fun i => (hq_prime i).pos) c, norm_prod] at hpM_le
      set U_arch : ℝ := ∑ lam ∈ S_box, (|P lam| : ℝ) *
        (∏ j : Fin d, (|etaCoord b lam j| : ℝ) ^ (τ j)) *
        (monomProd q lam : ℝ) ^ ((m : ℝ) + (1 : ℝ) / 2)
      have hprod_le : ∏ s : SignedIdx (d + 1), ‖signedRadEigenval q c s‖ ≤ U_arch ^ (2 ^ (d + 2)) := by
        have hcard : Fintype.card (SignedIdx (d + 1)) = 2 ^ (d + 2) := by
          simp only [SignedIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
          simp [pow_succ, mul_comm]
        calc ∏ s : SignedIdx (d + 1), ‖signedRadEigenval q c s‖
            ≤ ∏ _s : SignedIdx (d + 1), U_arch :=
              Finset.prod_le_prod (fun s _ => norm_nonneg (signedRadEigenval q c s))
                (fun s _ => signedRadEigenval_le_sum_box (fun i => (hq_prime i).pos) b S_box P sgn
                  sgn_slice hsgn_slice_valid m τ s)
          _ = U_arch ^ (2 ^ (d + 2)) := by rw [Finset.prod_const, Finset.card_univ, hcard]
      linarith only [hpM_le, hprod_le, harch m hm τ hτ]
    intro α
    have hc0 := hc_all_zero α
    dsimp only [c] at hc0
    have hfac_ne : ((if α.1.val = 1 then (-1 : ℤ) else 1) * (monomProd q (fun i => (α.2 i).val) : ℤ)) ^ m ≠ 0 := by
      refine pow_ne_zero m (mul_ne_zero ?_ ?_)
      · split_ifs <;> norm_num
      · exact_mod_cast (Finset.prod_pos fun i _ => pow_pos (hq_prime i).pos _).ne'
    exact (mul_eq_zero.mp hc0).resolve_right hfac_ne

  refine ⟨sgn_slice, hsgn_slice_valid, hcoset_pres, ?_⟩
  intro α m hm τ hτ
  have hgen : ∀ (s : Finset (Fin d)) (τ₁ τ₂ : Fin d → ℕ),
      (∑ j : Fin d, τ₁ j) + (∑ j ∈ s, τ₂ j) ≤ T - Δ →
      ∑ μ ∈ S_slice α, P_slice α μ *
        (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
        (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
        (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro τ₁ τ₂ hsum
      simp only [Finset.sum_empty, add_zero] at hsum
      simp only [Finset.prod_empty, mul_one]
      exact hslice_eta_zero m hm τ₁ hsum α
    | insert a s has ih =>
      intro τ₁ τ₂ hsum
      rw [Finset.sum_insert has] at hsum
      have hlin : ∀ μ : Fin (d + 1) → ℕ,
          (2 : ℤ) * etaCoord b μ a =
            etaCoord b (fun i => 2 * μ i + (α.2 i).val) a - etaCoord b (fun i => (α.2 i).val) a := fun μ => by
        dsimp only [etaCoord]; push_cast; ring
      have hexp : ∀ μ : Fin (d + 1) → ℕ,
          P_slice α μ *
            (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
            (∏ j ∈ insert a s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
            (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) =
          ∑ r ∈ Finset.range (τ₂ a + 1),
            ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
              (P_slice α μ *
                (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                  (Function.update τ₁ a (τ₁ a + r) j)) *
                (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) := fun μ => by
        rw [Finset.prod_insert has, hlin μ, sub_eq_add_neg, add_pow]
        have h1 : ∀ r : ℕ,
            ∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
              (Function.update τ₁ a (τ₁ a + r) j) =
            (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j)) *
              (etaCoord b (fun i => 2 * μ i + (α.2 i).val) a) ^ r := fun r => by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (Function.update τ₁ a (τ₁ a + r) j) =
              ∏ j ∈ Finset.univ.erase a, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^ (τ₁ j) :=
            Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest, Function.update_self, pow_add]; ring
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [h1 r]; ring
      calc ∑ μ ∈ S_slice α, _
          = ∑ μ ∈ S_slice α, ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
                (P_slice α μ *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1)) :=
            Finset.sum_congr rfl fun μ _ => hexp μ
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) *
                ∑ μ ∈ S_slice α, P_slice α μ *
                  (∏ j : Fin d, (etaCoord b (fun i => 2 * μ i + (α.2 i).val) j) ^
                    (Function.update τ₁ a (τ₁ a + r) j)) *
                  (∏ j ∈ s, ((2 : ℤ) * etaCoord b μ j) ^ (τ₂ j)) *
                  (sgn_slice α μ * (monomProd q μ : ℤ)) ^ (2 * m + 1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r ∈ Finset.range (τ₂ a + 1),
              ((τ₂ a).choose r : ℤ) * (-etaCoord b (fun i => (α.2 i).val) a) ^ (τ₂ a - r) * 0 := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ τ₂ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsum_upd : ∑ j : Fin d, Function.update τ₁ a (τ₁ a + r) j =
                (∑ j : Fin d, τ₁ j) + r := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
                  ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
              have hrest : ∑ j ∈ Finset.univ.erase a, Function.update τ₁ a (τ₁ a + r) j =
                  ∑ j ∈ Finset.univ.erase a, τ₁ j :=
                Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [hrest, Function.update_self]; omega
            rw [ih (Function.update τ₁ a (τ₁ a + r)) τ₂ (by omega)]
        _ = 0 := by simp
  have h0 := hgen Finset.univ 0 τ (by simpa using hτ)
  have hmul_eq : (2 : ℤ) ^ (∑ j : Fin d, τ j) *
      PsiSigned q b (S_slice α) (P_slice α) (sgn_slice α) (2 * m + 1) τ = 0 := by
    rw [← h0]; dsimp only [PsiSigned]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    have hprod_2 : ∏ j : Fin d, ((2 : ℤ) * etaCoord b μ j) ^ (τ j) =
        (2 : ℤ) ^ (∑ j : Fin d, τ j) * ∏ j : Fin d, (etaCoord b μ j) ^ (τ j) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => mul_pow _ _ _
    rw [hprod_2]; ring
  exact (mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero _ (by norm_num))

end AbcResearch
end

-- AbcResearch.Baker.LinearPadicBaker
-- Adapted from Miyamoto-Renya/ABC-RESEARCH, Apache-2.0.
section

namespace AbcResearch

open Finset

def simplexFinset (d T : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (T + 1)).filter
    (fun τ => ∑ j : Fin d, τ j ≤ T)

lemma mem_simplexFinset {d T : ℕ} {τ : Fin d → ℕ} :
    τ ∈ simplexFinset d T ↔ ∑ j : Fin d, τ j ≤ T := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun j => ?_, hsum⟩
    have hj : τ j ≤ ∑ i : Fin d, τ i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

private lemma sum_range_add_choose_eq (d T : ℕ) :
    ∑ m ∈ Finset.range (T + 1), (m + d).choose d = (T + d + 1).choose (d + 1) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + d + 1 = (k + d + 1) + 1 := by omega
    have h2 : k + 1 + d = k + d + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (k + d + 1) d, Nat.succ_eq_add_one]
    omega

theorem card_simplexFinset (d T : ℕ) :
    (simplexFinset d T).card = (T + d).choose d := by
  induction d generalizing T with
  | zero =>
    have huniv : simplexFinset 0 T = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro τ; exact mem_simplexFinset.mpr (by simp)
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ d ih =>
    have hfib : (simplexFinset (d + 1) T).card =
        ∑ k ∈ Finset.range (T + 1),
          ((simplexFinset (d + 1) T).filter (fun τ => τ (Fin.last d) = k)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext τ
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hτ
          refine ⟨τ (Fin.last d), ?_, hτ, rfl⟩
          have hsum := mem_simplexFinset.mp hτ
          have hle : τ (Fin.last d) ≤ ∑ i : Fin (d + 1), τ i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        · rintro ⟨_, _, hτ, _⟩; exact hτ
      · intro k₁ _ k₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro τ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]
    have hcard_k : ∀ k ∈ Finset.range (T + 1),
        ((simplexFinset (d + 1) T).filter (fun τ => τ (Fin.last d) = k)).card =
          (simplexFinset d (T - k)).card := by
      intro k hk
      have hk_le : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.card_bij (fun τ _ => Fin.init τ) ?_ ?_ ?_
      · intro τ hτ
        obtain ⟨hmem, hlast⟩ := Finset.mem_filter.mp hτ
        rw [mem_simplexFinset] at hmem ⊢
        rw [Fin.sum_univ_castSucc, hlast] at hmem
        have hinit : ∑ j : Fin d, Fin.init τ j = ∑ j : Fin d, τ j.castSucc :=
          Finset.sum_congr rfl fun j _ => rfl
        rw [hinit]; omega
      · intro τ₁ h1 τ₂ h2 heq
        have hl1 := (Finset.mem_filter.mp h1).2
        have hl2 := (Finset.mem_filter.mp h2).2
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hl1, hl2]
        · exact congrFun heq j
      · intro σ hσ
        refine ⟨Fin.snoc σ k, ?_, by simp⟩
        rw [Finset.mem_filter, mem_simplexFinset]
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        have hcast : ∑ j : Fin d, (Fin.snoc σ k : Fin (d + 1) → ℕ) j.castSucc = ∑ j : Fin d, σ j :=
          Finset.sum_congr rfl fun j _ => by simp
        rw [hcast]
        have hσ_le := mem_simplexFinset.mp hσ
        omega
    rw [Finset.sum_congr rfl hcard_k]
    have hsum_ih : ∑ k ∈ Finset.range (T + 1), (simplexFinset d (T - k)).card =
        ∑ k ∈ Finset.range (T + 1), ((T - k) + d).choose d :=
      Finset.sum_congr rfl fun k _ => ih (T - k)
    have href : ∑ m ∈ Finset.range (T + 1), (m + d).choose d =
        ∑ k ∈ Finset.range (T + 1), (T - k + d).choose d := by
      rw [← Finset.sum_range_reflect (fun m => (m + d).choose d) (T + 1)]
      exact Finset.sum_congr rfl fun k _ => congrArg (fun m => Nat.choose m d) (by omega)
    rw [hsum_ih, ← href, sum_range_add_choose_eq]
    exact congrArg (fun m => Nat.choose m (d + 1)) (by omega)

theorem card_simplexFinset_real_le {d : ℕ} (hd : 1 ≤ d) (T : ℕ) :
    ((simplexFinset d T).card : ℝ) ≤ (8 * ((T : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d := by
  rw [card_simplexFinset]
  have hdesc : d.factorial * (T + d).choose d ≤ (T + d) ^ d := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (T + d) d
  have hdesc_r : (d.factorial : ℝ) * (((T + d).choose d : ℕ) : ℝ) ≤ ((T : ℝ) + (d : ℝ)) ^ d := by
    have : ((d.factorial * (T + d).choose d : ℕ) : ℝ) ≤ (((T + d) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using this
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hchoose_le : (((T + d).choose d : ℕ) : ℝ) ≤ ((T : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr (by linarith only [hdesc_r])
  have hexp_fac : ((d : ℝ) + 1) ^ d / (d.factorial : ℝ) ≤ Real.exp ((d : ℝ) + 1) :=
    Real.pow_div_factorial_le_exp ((d : ℝ) + 1) hd1_pos.le d
  have hexp_le_8 : Real.exp ((d : ℝ) + 1) ≤ (8 : ℝ) ^ d := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2d : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith only [hd_r]
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith only [h1, hsq, Real.exp_pos 1]
    calc Real.exp ((d : ℝ) + 1)
        ≤ Real.exp ((d : ℕ) * (2 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [h2d])
      _ = (Real.exp 2) ^ d := Real.exp_nat_mul (2 : ℝ) d
      _ ≤ (8 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 2).le he2 d
  have hfac_bound : ((d : ℝ) + 1) ^ d / (d.factorial : ℝ) ≤ (8 : ℝ) ^ d :=
    le_trans hexp_fac hexp_le_8
  have hrew : (8 * ((T : ℝ) + (d : ℝ)) / ((d : ℝ) + 1)) ^ d =
      ((T : ℝ) + (d : ℝ)) ^ d / ((d : ℝ) + 1) ^ d * (8 : ℝ) ^ d := by
    rw [div_pow, mul_pow]; ring
  rw [hrew]
  have hstep : ((T : ℝ) + (d : ℝ)) ^ d / (d.factorial : ℝ) =
      ((T : ℝ) + (d : ℝ)) ^ d / ((d : ℝ) + 1) ^ d * (((d : ℝ) + 1) ^ d / (d.factorial : ℝ)) := by
    field_simp [pow_ne_zero d hd1_pos.ne', hfac_pos.ne']
  rw [hstep] at hchoose_le
  exact le_trans hchoose_le (mul_le_mul_of_nonneg_left hfac_bound (by positivity))

noncomputable def linearPadicW1 {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  Real.log ((2 * B : ℝ) + 2) +
    Real.log ((∏ i : Fin n, Real.log (q i : ℝ)) + 2) +
    Real.log ((p : ℝ) + 2) +
    Real.log ((n : ℝ) + 2) + 4

noncomputable def linearPadicWStar {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  linearPadicW1 p q B + (n : ℝ) * Real.log ((n : ℝ) * linearPadicW1 p q B + 2)

noncomputable def linearPadicBakerExpr {n : ℕ} (p : ℕ) (q : Fin n → ℕ) (B : ℕ) : ℝ :=
  (2 : ℝ) ^ (54 + 24 * n) * (p : ℝ) * (∏ i : Fin n, Real.log (q i : ℝ)) *
    (linearPadicWStar p q B) ^ (5 + n)

private lemma sum_half_pow_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have hgeom : ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k = 2 * (1 - ((1 : ℝ) / 2) ^ m) := by
    have h := geom_sum_eq (by norm_num : ((1 : ℝ) / 2) ≠ 1) m
    rw [h]; ring
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m := by positivity
  linarith only [hnn]

private lemma sum_div_two_pow_le (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ k ∈ Finset.range m, c / (2 : ℝ) ^ k ≤ 2 * c := by
  have hrew : ∑ k ∈ Finset.range m, c / (2 : ℝ) ^ k =
      c * ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hrew]
  nlinarith only [hc, sum_half_pow_le_two m]

private lemma real_one_le_prod_lin {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith only [ha, hs]

private lemma padicValInt_le_two_log {p : ℕ} (hp : p.Prime) {b : ℤ} {B : ℕ}
    (hb_ne : b ≠ 0) (hb_le : |b| ≤ (B : ℤ)) :
    (padicValInt p b : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnat_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb_ne
  have hdvd : p ^ padicValInt p b ∣ b.natAbs := by
    rw [padicValInt]
    exact sun_pow_padicValNat_dvd p b.natAbs
  have hpow_le : p ^ padicValInt p b ≤ b.natAbs := Nat.le_of_dvd hnat_pos hdvd
  have h2pow : 2 ^ padicValInt p b ≤ b.natAbs :=
    le_trans (Nat.pow_le_pow_left hp.two_le _) hpow_le
  have hba_le : b.natAbs ≤ B := by
    have h1 := abs_le.mp hb_le; omega
  have h2pow_r : (2 : ℝ) ^ padicValInt p b ≤ (2 * B : ℝ) + 2 := by
    have : ((2 ^ padicValInt p b : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans h2pow hba_le
    push_cast at this
    have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    linarith only [this, hBnn]
  have hlog : (padicValInt p b : ℝ) * Real.log 2 ≤ Real.log ((2 * B : ℝ) + 2) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ padicValInt p b := by positivity
    have := Real.log_le_log hpos h2pow_r
    rwa [Real.log_pow] at this
  have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hvn : (0 : ℝ) ≤ (padicValInt p b : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hvn]

private structure LinearParamSetup (d : ℕ) where
  U : ℝ
  K : ℕ
  h0 : ℕ
  T0 : ℕ
  L : Fin (d + 1) → ℕ
  L_cap : ℕ
  A0 : ℝ
  δ_step : ℕ → ℕ → ℕ
  Δ2_step : ℕ → ℕ
  Δ3_step : ℕ → ℕ
  M_sieg : ℕ
  hU_ge10 : 10 ≤ U
  h4U_lt_2K : 4 * U < (2 : ℝ) ^ K
  hh0_ge16 : 16 ≤ h0
  hh0_dvd4 : 4 ∣ h0
  hT0_ge_d : d ≤ T0
  hL_le_cap : ∀ i, L i ≤ L_cap
  hL_cap_le : (L_cap : ℝ) ≤ 3 * U
  hL_div_2K : ∀ i, L i / 2 ^ K = 0
  hMsieg_pos : 1 ≤ M_sieg
  hA0_pos : 0 < A0
  hδ_ge1 : ∀ j k, 1 ≤ δ_step j k
  hΔ2_ge1 : ∀ j, 1 ≤ Δ2_step j
  hΔ3_ge1 : ∀ j, 1 ≤ Δ3_step j

set_option maxHeartbeats 600000 in

private lemma linear_baker_param_bounds {d p B C_coset D_rad R : ℕ}
    (hd : 1 ≤ d) (hp : p.Prime) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime)
    (hC_pos : 1 ≤ C_coset) (hC_le : C_coset ≤ 27 * p)
    (hD_pos : 1 ≤ D_rad) (hR_le : R ≤ 3 * d + 7) (h16D_le : 16 * D_rad ≤ 2 ^ R) :
    ∃ P : LinearParamSetup d,

      (∀ i, P.L i = ⌊P.U / Real.log (q i : ℝ)⌋₊) ∧
      (P.M_sieg = (2 * B * P.L_cap) ^ P.T0 * (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0) ∧

      (2 * C_coset * (P.h0 * (simplexFinset d P.T0).card) < ∏ i : Fin (d + 1), (P.L i + 1)) ∧

      (∑ j ∈ Finset.range P.K,
        ((∑ k ∈ Finset.range R, P.δ_step j k) + P.Δ2_step j + P.Δ3_step j) ≤ P.T0) ∧

      (((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℝ) *
        (2 * ((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℝ) * (P.M_sieg : ℝ)) *
        ((2 * B * P.L_cap : ℕ) : ℝ) ^ P.T0 ≤ Real.exp P.A0) ∧

      (∀ j < P.K, ∀ k < R,
        Real.exp (P.A0 + (2 * (2 ^ k * P.h0) : ℕ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) <
          (p : ℝ) ^ ((2 ^ k * P.h0) * P.δ_step j k / 4)) ∧

      (∀ j < P.K,
        (Real.exp (P.A0 + ((P.h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j))) ^ D_rad <
          (p : ℝ) ^ ((2 ^ R * P.h0) * P.Δ2_step j / 4)) ∧

      (∀ j < P.K,
        Real.exp (P.A0 + (P.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) <
          (p : ℝ) ^ (P.h0 * P.Δ3_step j / 4)) ∧

      (∀ r_bd : ℕ, (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) →
        (∀ j < P.K, ∀ k < R,
          ((2 * ((2 ^ k * P.h0) * P.δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B) ∧
        (∀ j < P.K,
          ((2 * ((2 ^ R * P.h0) * P.Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B) ∧
        (∀ j < P.K,
          ((2 * (P.h0 * P.Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
            linearPadicBakerExpr p q B)) := by
  let n : ℕ := d + 1
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set Ω : ℝ := ∏ i : Fin (d + 1), Real.log (q i : ℝ)
  have hlogq_ge : ∀ i : Fin (d + 1), (0.5 : ℝ) < Real.log (q i : ℝ) := fun i => by
    have hq2 : (2 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hprime i).two_le
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq2]
  have hOm_pos : 0 < Ω := Finset.prod_pos fun i _ => by linarith only [hlogq_ge i]
  have h2n_Om : (1 : ℝ) ≤ (2 : ℝ) ^ n * Ω := by
    have h2n : (2 : ℝ) ^ n = ∏ _i : Fin (d + 1), (2 : ℝ) := by simp [n]
    rw [h2n, show Ω = ∏ i : Fin (d + 1), Real.log (q i : ℝ) from rfl, ← Finset.prod_mul_distrib]
    exact real_one_le_prod_lin Finset.univ _ fun i _ => by linarith only [hlogq_ge i]
  set W1 : ℝ := linearPadicW1 p q B
  set Wstar : ℝ := linearPadicWStar p q B
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hlogB_nn : 0 ≤ Real.log ((2 * B : ℝ) + 2) := Real.log_nonneg (by linarith only [hB_ge2])
  have hlogOm_nn : 0 ≤ Real.log (Ω + 2) := Real.log_nonneg (by linarith only [hOm_pos])
  have hlogp_nn : 0 ≤ Real.log ((p : ℝ) + 2) := Real.log_nonneg (by linarith only [hp_ge2])
  have hlogn_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith only [hn_ge2])
  have hW1_ge4 : 4 ≤ W1 := by
    dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogOm_nn, hlogp_nn, hlogn_nn]
  have hlog_nW1_ge2 : 2 ≤ Real.log ((n : ℝ) * W1 + 2) := by
    have h10 : (10 : ℝ) ≤ (n : ℝ) * W1 + 2 := by nlinarith only [hn_ge2, hW1_ge4]
    have he2 : Real.exp 2 < 10 := by
      have h1 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, hsq, Real.exp_pos 1]
    have hle := Real.log_le_log (Real.exp_pos 2) (le_trans he2.le h10)
    rwa [Real.log_exp] at hle
  have hWstar_ge_W1 : W1 ≤ Wstar := by
    dsimp only [Wstar, linearPadicWStar]
    have : 0 ≤ (n : ℝ) * Real.log ((n : ℝ) * W1 + 2) := by positivity
    linarith only [this]
  have hWstar_ge4 : 4 ≤ Wstar := le_trans hW1_ge4 hWstar_ge_W1
  have h2n_le_Wstar : 2 * (n : ℝ) ≤ Wstar := by
    dsimp only [Wstar, linearPadicWStar]
    nlinarith only [hW1_ge4, hlog_nW1_ge2, hn_ge2]
  have hWstar_le_sq : Wstar ≤ ((n : ℝ) * W1 + 2) ^ 2 := by
    have hlog_le : Real.log ((n : ℝ) * W1 + 2) ≤ (n : ℝ) * W1 + 2 :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have h1 : Wstar ≤ W1 + (n : ℝ) * ((n : ℝ) * W1 + 2) := by
      dsimp only [Wstar, linearPadicWStar]
      nlinarith only [hlog_le, hn_pos]
    have h2 : W1 + (n : ℝ) * ((n : ℝ) * W1 + 2) ≤ ((n : ℝ) * W1 + 2) ^ 2 := by
      have hnW1_ge8 : 8 ≤ (n : ℝ) * W1 := by nlinarith only [hn_ge2, hW1_ge4]
      have hn2W1 : (n : ℝ) * ((n : ℝ) * W1) ≤ ((n : ℝ) * W1) ^ 2 := by
        have h1 : (n : ℝ) ≤ (n : ℝ) * W1 := by nlinarith only [hn_pos, hW1_ge4]
        nlinarith only [h1, hnW1_ge8]
      nlinarith only [hn_ge2, hW1_ge4, hnW1_ge8, hn2W1]
    linarith only [h1, h2]
  have hlog_Wstar : Real.log Wstar ≤ 2 * Real.log ((n : ℝ) * W1 + 2) := by
    have h1 := Real.log_le_log (by linarith only [hWstar_ge4] : (0 : ℝ) < Wstar) hWstar_le_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1

  set U : ℝ := (2 : ℝ) ^ (20 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d)
  set K : ℕ := 200 + ⌊200 * Wstar⌋₊
  have hU_pos : 0 < U := by positivity
  have hU_ge10 : 10 ≤ U := by
    have hsplit : U = (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) * Wstar ^ (3 + d) := by
      dsimp only [U]
      have hpow : (2 : ℝ) ^ (20 + 20 * n) = (2 : ℝ) ^ (20 + 19 * n) * (2 : ℝ) ^ n := by
        rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
      rw [hpow]; ring
    rw [hsplit]
    have h1 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 + 19 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ Wstar ^ (3 + d) := one_le_pow₀ (by linarith only [hWstar_ge4])
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) := by
      nlinarith only [h1, h2n_Om]
    have h4 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) := by
      nlinarith only [h1, h2n_Om]
    have h5 : (2 : ℝ) ^ 20 * 2 ≤ (2 : ℝ) ^ (20 + 19 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) := by
      nlinarith only [h4, hp_ge2]
    nlinarith only [h5, h2]
  have hK_ge : 200 * Wstar ≤ (K : ℝ) := by
    dsimp only [K]; push_cast
    have := Nat.lt_floor_add_one (200 * Wstar)
    linarith only [this]
  have hK_le : (K : ℝ) ≤ 250 * Wstar := by
    dsimp only [K]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 200 * Wstar)
    linarith only [this, hWstar_ge4]
  have hlog_4U : Real.log (4 * U) ≤ 17 * Wstar := by
    have h4U_eq : 4 * U = (2 : ℝ) ^ (22 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d) := by
      dsimp only [U]
      have hpow : (2 : ℝ) ^ (22 + 20 * n) = 4 * (2 : ℝ) ^ (20 + 20 * n) := by
        have : 22 + 20 * n = 2 + (20 + 20 * n) := by omega
        rw [this, pow_add]; norm_num
      rw [hpow]; ring
    rw [h4U_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hOm_pos.ne',
        Real.log_mul (by positivity) (by linarith only [hp_ge2] : (p : ℝ) ≠ 0),
        Real.log_pow, Real.log_pow]
    have hlog2_le : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have ht1 : ((22 + 20 * n : ℕ) : ℝ) * Real.log 2 ≤ 11 * Wstar := by
      push_cast; nlinarith only [hlog2_le, h2n_le_Wstar, hWstar_ge4]
    have ht2 : Real.log (p : ℝ) ≤ Wstar := by
      have hp1 := Real.log_le_log (by linarith only [hp_ge2]) (by linarith : (p : ℝ) ≤ (p : ℝ) + 2)
      have hp2 : Real.log ((p : ℝ) + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogOm_nn, hlogn_nn]
      linarith only [hp1, hp2, hWstar_ge_W1]
    have ht3 : Real.log Ω ≤ Wstar := by
      have ho1 := Real.log_le_log hOm_pos (by linarith : Ω ≤ Ω + 2)
      have ho2 : Real.log (Ω + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogB_nn, hlogp_nn, hlogn_nn]
      linarith only [ho1, ho2, hWstar_ge_W1]
    have ht4 : ((3 + d : ℕ) : ℝ) * Real.log Wstar ≤ 4 * Wstar := by
      have hd3_le : ((3 + d : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : 3 + d ≤ 2 * n := by omega
        exact_mod_cast this
      have hlog_nn : 0 ≤ Real.log Wstar := Real.log_nonneg (by linarith only [hWstar_ge4])
      have hnw : (n : ℝ) * Real.log ((n : ℝ) * W1 + 2) ≤ Wstar := by
        dsimp only [Wstar, linearPadicWStar]; linarith only [hW1_ge4]
      nlinarith only [hd3_le, hlog_Wstar, hlog_nn, hnw]
    linarith only [ht1, ht2, ht3, ht4]
  have h4U_lt_2K : 4 * U < (2 : ℝ) ^ K := by
    have hlog2 : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlt : Real.log (4 * U) < (K : ℝ) * Real.log 2 := by
      nlinarith only [hlog_4U, hK_ge, hlog2, hWstar_ge4]
    rw [← Real.log_pow] at hlt
    exact (Real.log_lt_log_iff (mul_pos (by norm_num : (0 : ℝ) < 4) hU_pos)
      (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mp hlt
  have hlog_6BU : Real.log (6 * (B : ℝ) * U) ≤ 18 * Wstar := by
    have hle : 6 * (B : ℝ) * U ≤ ((2 * B : ℝ) + 2) * (4 * U) := by
      nlinarith only [hB_ge2, hU_pos]
    have h1 := Real.log_le_log (by positivity) hle
    conv_rhs at h1 => rw [Real.log_mul (by linarith only [hB_ge2]) (by positivity)]
    have hB1 : Real.log ((2 * B : ℝ) + 2) ≤ Wstar := by
      have : Real.log ((2 * B : ℝ) + 2) ≤ W1 := by
        dsimp only [W1, linearPadicW1]; linarith only [hlogOm_nn, hlogp_nn, hlogn_nn]
      linarith only [this, hWstar_ge_W1]
    linarith only [h1, hB1, hlog_4U]
  have hlog_6BU_pos : 0 < Real.log (6 * (B : ℝ) * U) :=
    Real.log_pos (by nlinarith only [hB_ge2, hU_ge10])

  set h0 : ℕ := 4 * (⌊25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U)⌋₊ + 4)
  have hh0_ge16 : 16 ≤ h0 := by dsimp only [h0]; omega
  have hh0_dvd4 : 4 ∣ h0 := ⟨_, rfl⟩
  have hh0_ge_100 : 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ (h0 : ℝ) := by
    dsimp only [h0]; push_cast
    have := Nat.lt_floor_add_one (25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U))
    linarith only [this]
  have hh0_le : (h0 : ℝ) ≤ (2 : ℝ) ^ 19 * Wstar ^ 2 := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 25 * (K : ℝ) * Real.log (6 * (B : ℝ) * U))
    have h1 : (h0 : ℝ) ≤ 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) + 16 := by
      dsimp only [h0]; push_cast; linarith only [hfl]
    have h2 : 100 * (K : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ 450000 * Wstar ^ 2 := by
      have hnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith only [hK_le, hlog_6BU, hlog_6BU_pos, hnn, hWstar_ge4]
    nlinarith only [h1, h2, hWstar_ge4]
  set T0 : ℕ := ⌊2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U⌋₊ + 2 * d
  have hT0_ge_d : d ≤ T0 := by dsimp only [T0]; omega
  have hT0_ge_main : 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U ≤ (T0 : ℝ) := by
    dsimp only [T0]; conv_rhs => rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hfl := Nat.lt_floor_add_one (2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hfl, hd1]
  have hR_le_7n : (R : ℝ) ≤ 7 * (n : ℝ) := by
    have : R ≤ 7 * n := by omega
    exact_mod_cast this
  have hT0_plus_d : ((T0 : ℝ) + (d : ℝ)) ≤ (52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U := by
    have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U)
    have h1 : (T0 : ℝ) + (d : ℝ) ≤ 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U + 3 * (d : ℝ) := by
      dsimp only [T0]; push_cast; linarith only [hfl]
    have h3d : 3 * (d : ℝ) ≤ (n : ℝ) * U := by
      have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
      nlinarith only [hdn, hU_ge10]
    linarith only [h1, h3d]
  set L : Fin (d + 1) → ℕ := fun i => ⌊U / Real.log (q i : ℝ)⌋₊
  set L_cap : ℕ := ⌊2 * U⌋₊ + 1
  have hL_le_cap : ∀ i, L i ≤ L_cap := fun i => by
    have h1 : U / Real.log (q i : ℝ) < 2 * U := by
      rw [div_lt_iff₀ (by linarith only [hlogq_ge i])]
      nlinarith only [hlogq_ge i, hU_pos]
    have h2 : L i ≤ ⌊2 * U⌋₊ := Nat.floor_mono h1.le
    dsimp only [L_cap]; omega
  have hL_cap_le : (L_cap : ℝ) ≤ 3 * U := by
    dsimp only [L_cap]; push_cast
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * U)
    linarith only [this, hU_ge10]
  have hL_div_2K : ∀ i, L i / 2 ^ K = 0 := fun i => by
    refine Nat.div_eq_of_lt ?_
    have h1 : (L i : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
      have hle : (L i : ℝ) ≤ (L_cap : ℝ) := Nat.cast_le.mpr (hL_le_cap i)
      rw [Nat.cast_pow, Nat.cast_ofNat]
      linarith only [hle, hL_cap_le, h4U_lt_2K, hU_pos]
    exact (Nat.cast_lt (α := ℝ)).mp h1
  set M_sieg : ℕ := (2 * B * L_cap) ^ T0 * (∏ i : Fin (d + 1), q i ^ L i) ^ h0
  have hMsieg_pos : 1 ≤ M_sieg := by
    dsimp only [M_sieg]
    refine Nat.mul_pos (pow_pos ?_ _) (pow_pos (Finset.prod_pos fun i _ => pow_pos (hprime i).pos _) _)
    have : 1 ≤ L_cap := by dsimp only [L_cap]; omega
    nlinarith only [hB, this]
  set A0 : ℝ := 2 * (n : ℝ) * Real.log (8 * U) + 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) +
    (h0 : ℝ) * (n : ℝ) * U
  have hlog_8U_pos : 0 < Real.log (8 * U) := Real.log_pos (by linarith only [hU_ge10])
  have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
  set δ_step : ℕ → ℕ → ℕ := fun j k =>
    ⌊8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1
  set Δ2_step : ℕ → ℕ := fun j =>
    ⌊A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1
  set Δ3_step : ℕ → ℕ := fun j =>
    ⌊8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j⌋₊ + 1

  have hSiegel : 2 * C_coset * (h0 * (simplexFinset d T0).card) < ∏ i : Fin (d + 1), (L i + 1) := by
    set G : ℝ := 8 * (52 * (K : ℝ) + 66 * (R : ℝ) + 29)
    have hG_le : G ≤ (2 : ℝ) ^ 17 * Wstar := by
      dsimp only [G]
      have h52K : 52 * (K : ℝ) ≤ 13000 * Wstar := by linarith only [hK_le]
      have h66R : 66 * (R : ℝ) ≤ 231 * Wstar := by nlinarith only [hR_le_7n, h2n_le_Wstar]
      nlinarith only [h52K, h66R, hWstar_ge4]
    have hsimp_le : ((simplexFinset d T0).card : ℝ) ≤ (G * U) ^ d := by
      refine le_trans (card_simplexFinset_real_le hd T0) (pow_le_pow_left₀ (by positivity) ?_ d)
      have hn_eq : ((d : ℝ) + 1) = (n : ℝ) := by dsimp only [n]; push_cast; ring
      rw [hn_eq, div_le_iff₀ hn_pos]
      have hrew : G * U * (n : ℝ) = 8 * ((52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U) := by
        dsimp only [G]; ring
      rw [hrew]; linarith only [hT0_plus_d]
    have hbox_gt : U ^ n / Ω < ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
      have hprod_lt : (∏ i : Fin (d + 1), (U / Real.log (q i : ℝ))) <
          ∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ) := by
        have hpos1 : ∀ i : Fin (d + 1), 0 < U / Real.log (q i : ℝ) := fun i =>
          div_pos hU_pos (by linarith only [hlogq_ge i])
        have hlt_each : ∀ i : Fin (d + 1), U / Real.log (q i : ℝ) < ((L i + 1 : ℕ) : ℝ) := fun i => by
          dsimp only [L]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        have hlog_lt : Real.log (∏ i : Fin (d + 1), (U / Real.log (q i : ℝ))) <
            Real.log (∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ)) := by
          rw [Real.log_prod (fun i _ => (hpos1 i).ne'),
              Real.log_prod (fun i _ => (lt_trans (hpos1 i) (hlt_each i)).ne')]
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            Real.log_lt_log (hpos1 i) (hlt_each i)
        exact (Real.log_lt_log_iff (Finset.prod_pos fun i _ => hpos1 i)
          (Finset.prod_pos fun i _ => lt_trans (hpos1 i) (hlt_each i))).mp hlog_lt
      have hprod_eq : ∏ i : Fin (d + 1), (U / Real.log (q i : ℝ)) = U ^ n / Ω := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_eq] at hprod_lt
      simpa only [Nat.cast_prod] using hprod_lt
    have hC_r : (C_coset : ℝ) ≤ 27 * (p : ℝ) := by exact_mod_cast hC_le
    have hG_pow : G ^ d ≤ (2 : ℝ) ^ (17 * d) * Wstar ^ d := by
      calc G ^ d ≤ ((2 : ℝ) ^ 17 * Wstar) ^ d := pow_le_pow_left₀ (by positivity) hG_le d
        _ = (2 : ℝ) ^ (17 * d) * Wstar ^ d := by rw [mul_pow, ← pow_mul]
    have hU_ge_siegel : 2 * (C_coset : ℝ) * Ω * (h0 : ℝ) * G ^ d ≤ U := by
      have h2C : 2 * (C_coset : ℝ) ≤ (2 : ℝ) ^ 6 * (p : ℝ) := by linarith only [hC_r]
      have hpow_le : (2 : ℝ) ^ (25 + 17 * d) ≤ (2 : ℝ) ^ (20 + 20 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hW_le : Wstar ^ (2 + d) ≤ Wstar ^ (3 + d) :=
        pow_le_pow_right₀ (by linarith only [hWstar_ge4]) (by omega)
      have hW_pos : (0 : ℝ) < Wstar := by linarith only [hWstar_ge4]
      have hG_nn : (0 : ℝ) ≤ G := by
        dsimp only [G]
        have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        linarith only [hK_nn, hR_nn]
      have hm1 : 2 * (C_coset : ℝ) * Ω ≤ (2 : ℝ) ^ 6 * (p : ℝ) * Ω :=
        mul_le_mul_of_nonneg_right h2C hOm_pos.le
      have hm2 : (2 * (C_coset : ℝ) * Ω) * (h0 : ℝ) ≤
          ((2 : ℝ) ^ 6 * (p : ℝ) * Ω) * ((2 : ℝ) ^ 19 * Wstar ^ 2) :=
        mul_le_mul hm1 hh0_le (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6) (Nat.cast_nonneg p)) hOm_pos.le)
      have hm3 : (2 * (C_coset : ℝ) * Ω * (h0 : ℝ)) * G ^ d ≤
          ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
            ((2 : ℝ) ^ (17 * d) * Wstar ^ d) :=
        mul_le_mul hm2 hG_pow (pow_nonneg hG_nn d)
          (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6) (Nat.cast_nonneg p)) hOm_pos.le)
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 19) (pow_nonneg hW_pos.le 2)))
      have hrew : ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
            ((2 : ℝ) ^ (17 * d) * Wstar ^ d) =
          (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) := by
        have h1 : (2 : ℝ) ^ 6 * (2 : ℝ) ^ 19 * (2 : ℝ) ^ (17 * d) = (2 : ℝ) ^ (25 + 17 * d) := by
          rw [← pow_add, ← pow_add]
        have h2 : Wstar ^ 2 * Wstar ^ d = Wstar ^ (2 + d) := by
          rw [← pow_add]
        calc ((2 : ℝ) ^ 6 * (p : ℝ) * Ω * ((2 : ℝ) ^ 19 * Wstar ^ 2)) *
              ((2 : ℝ) ^ (17 * d) * Wstar ^ d)
            = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 19 * (2 : ℝ) ^ (17 * d)) * (p : ℝ) * Ω *
                (Wstar ^ 2 * Wstar ^ d) := by ring
          _ = (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) := by rw [h1, h2]
      rw [hrew] at hm3
      have hm4 : (2 : ℝ) ^ (25 + 17 * d) * (p : ℝ) * Ω * Wstar ^ (2 + d) ≤ U := by
        dsimp only [U]
        have a1 : (2 : ℝ) ^ (25 + 17 * d) * ((p : ℝ) * Ω) ≤
            (2 : ℝ) ^ (20 + 20 * n) * ((p : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le)
        have a2 := mul_le_mul a1 hW_le (pow_nonneg hW_pos.le _)
          (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le))
        linarith only [a2]
      exact le_trans hm3 hm4
    have hreal_lt : (2 * C_coset * (h0 * (simplexFinset d T0).card) : ℝ) <
        ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) := by
      have h1 : (2 * C_coset * (h0 * (simplexFinset d T0).card) : ℝ) ≤
          2 * (C_coset : ℝ) * (h0 : ℝ) * G ^ d * U ^ d := by
        have hmul := mul_le_mul_of_nonneg_left hsimp_le (by positivity : (0 : ℝ) ≤ 2 * (C_coset : ℝ) * (h0 : ℝ))
        rw [mul_pow] at hmul; linarith only [hmul]
      have h2 : 2 * (C_coset : ℝ) * (h0 : ℝ) * G ^ d * U ^ d ≤ U ^ n / Ω := by
        rw [le_div_iff₀ hOm_pos]
        have hUn : U ^ n = U * U ^ d := by dsimp only [n]; rw [pow_succ']
        rw [hUn]
        have hmul := mul_le_mul_of_nonneg_right hU_ge_siegel (pow_nonneg hU_pos.le d)
        linarith only [hmul]
      exact lt_of_le_of_lt (le_trans h1 h2) hbox_gt
    exact_mod_cast hreal_lt

  have hBudget : ∑ j ∈ Finset.range K,
      ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) ≤ T0 := by
    have hBudget_r : ((∑ j ∈ Finset.range K,
        ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) : ℕ) : ℝ) ≤ (T0 : ℝ) := by
      have hstep_j : ∀ j : ℕ,
          (((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j : ℕ) : ℝ) ≤
            25 * A0 / (h0 : ℝ) + (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) + ((R : ℝ) + 2) := by
        intro j
        have hδ_sum : ((∑ k ∈ Finset.range R, δ_step j k : ℕ) : ℝ) ≤
            16 * A0 / (h0 : ℝ) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (R : ℝ) := by
          push_cast
          have hle_each : ∀ k ∈ Finset.range R,
              (δ_step j k : ℝ) ≤ (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k +
                (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := fun k _ => by
            dsimp only [δ_step]; rw [Nat.cast_add, Nat.cast_one]
            have hfl := Nat.floor_le (by positivity :
              (0 : ℝ) ≤ 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j)
            have hdiv : 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) = (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k := by
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
            linarith only [hfl, hdiv]
          calc ∑ k ∈ Finset.range R, (δ_step j k : ℝ)
              ≤ ∑ k ∈ Finset.range R, ((8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k +
                  (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1)) := Finset.sum_le_sum hle_each
            _ = (∑ k ∈ Finset.range R, (8 * A0 / (h0 : ℝ)) / (2 : ℝ) ^ k) +
                  (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ 2 * (8 * A0 / (h0 : ℝ)) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j + 1) := by
                linarith only [sum_div_two_pow_le R (by positivity : (0 : ℝ) ≤ 8 * A0 / (h0 : ℝ))]
            _ = 16 * A0 / (h0 : ℝ) + (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (R : ℝ) := by ring
        have hΔ2 : (Δ2_step j : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j + 1 := by
          dsimp only [Δ2_step]; rw [Nat.cast_add, Nat.cast_one]
          have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j)
          linarith only [hfl]
        have hΔ3 : (Δ3_step j : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j + 1 := by
          dsimp only [Δ3_step]; rw [Nat.cast_add, Nat.cast_one]
          have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j)
          linarith only [hfl]
        have hring : (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) =
            (R : ℝ) * (16 * (n : ℝ) * U / (2 : ℝ) ^ j) + (n : ℝ) * U / (2 : ℝ) ^ j +
              4 * (n : ℝ) * U / (2 : ℝ) ^ j := by ring
        have hringA : 25 * A0 / (h0 : ℝ) =
            16 * A0 / (h0 : ℝ) + A0 / (h0 : ℝ) + 8 * A0 / (h0 : ℝ) := by ring
        rw [Nat.cast_add, Nat.cast_add]; linarith only [hδ_sum, hΔ2, hΔ3, hring, hringA]
      have htot : ((∑ j ∈ Finset.range K,
          ((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j) : ℕ) : ℝ) ≤
          25 * (K : ℝ) * A0 / (h0 : ℝ) + 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U + (K : ℝ) * ((R : ℝ) + 2) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.range K, (((∑ k ∈ Finset.range R, δ_step j k) + Δ2_step j + Δ3_step j : ℕ) : ℝ)
            ≤ ∑ j ∈ Finset.range K,
                (25 * A0 / (h0 : ℝ) + (16 * (R : ℝ) + 5) * ((n : ℝ) * U / (2 : ℝ) ^ j) + ((R : ℝ) + 2)) :=
              Finset.sum_le_sum fun j _ => hstep_j j
          _ = (K : ℝ) * (25 * A0 / (h0 : ℝ)) +
              (16 * (R : ℝ) + 5) * (∑ j ∈ Finset.range K, ((n : ℝ) * U) / (2 : ℝ) ^ j) +
              (K : ℝ) * ((R : ℝ) + 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ (K : ℝ) * (25 * A0 / (h0 : ℝ)) + (16 * (R : ℝ) + 5) * (2 * ((n : ℝ) * U)) +
              (K : ℝ) * ((R : ℝ) + 2) := by
              have hgeom := sum_div_two_pow_le K (by positivity : (0 : ℝ) ≤ (n : ℝ) * U)
              have h16R : (0 : ℝ) ≤ 16 * (R : ℝ) + 5 := by positivity
              have hmul := mul_le_mul_of_nonneg_left hgeom h16R
              linarith only [hmul]
          _ = 25 * (K : ℝ) * A0 / (h0 : ℝ) + 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U +
              (K : ℝ) * ((R : ℝ) + 2) := by ring

      have hKA0 : 25 * (K : ℝ) * A0 / (h0 : ℝ) ≤ (T0 : ℝ) / 2 + (n : ℝ) + 25 * (K : ℝ) * (n : ℝ) * U := by
        have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
        rw [div_le_iff₀ hh0_pos]
        have hlog8_le : Real.log (8 * U) ≤ Real.log (6 * (B : ℝ) * U) :=
          Real.log_le_log (by positivity) (by nlinarith only [hB_ge2, hU_pos])
        have ht1 : 50 * (K : ℝ) * (n : ℝ) * Real.log (8 * U) ≤ (n : ℝ) * (h0 : ℝ) := by
          have h1 : 50 * (K : ℝ) * Real.log (8 * U) ≤ (h0 : ℝ) := by
            have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
            nlinarith only [hh0_ge_100, hlog8_le, hlog_6BU_pos, hKnn]
          nlinarith only [h1, hn_pos]
        have ht2 : 50 * (K : ℝ) * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ ((T0 : ℝ) / 2) * (h0 : ℝ) := by
          have hT0_nn : 0 ≤ (T0 : ℝ) := Nat.cast_nonneg T0
          nlinarith only [hh0_ge_100, hT0_nn]
        have hexp : 25 * (K : ℝ) * A0 =
            50 * (K : ℝ) * (n : ℝ) * Real.log (8 * U) +
            50 * (K : ℝ) * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) +
            25 * (K : ℝ) * (n : ℝ) * U * (h0 : ℝ) := by
          dsimp only [A0]; ring
        linarith only [hexp, ht1, ht2]
      have hKR : (K : ℝ) * ((R : ℝ) + 2) ≤ (K : ℝ) * (n : ℝ) * U := by
        have hR2 : (R : ℝ) + 2 ≤ (n : ℝ) * U := by nlinarith only [hR_le_7n, hU_ge10, hn_ge2]
        have hKnn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hR2, hKnn]
      have hn_le : (n : ℝ) ≤ (n : ℝ) * U := by nlinarith only [hn_pos, hU_ge10]
      have hT0_half : 26 * (K : ℝ) * (n : ℝ) * U + 33 * (R : ℝ) * (n : ℝ) * U + 14 * (n : ℝ) * U ≤ (T0 : ℝ) / 2 := by
        have hrew : 2 * (26 * (K : ℝ) + 33 * (R : ℝ) + 14) * (n : ℝ) * U =
            2 * (26 * (K : ℝ) * (n : ℝ) * U + 33 * (R : ℝ) * (n : ℝ) * U + 14 * (n : ℝ) * U) := by ring
        linarith only [hT0_ge_main, hrew]
      have hRnU_nn : (0 : ℝ) ≤ (R : ℝ) * (n : ℝ) * U := by positivity
      have hnU_nn : (0 : ℝ) ≤ (n : ℝ) * U := by positivity
      have h2_expand : 2 * (16 * (R : ℝ) + 5) * (n : ℝ) * U = 32 * (R : ℝ) * (n : ℝ) * U + 10 * (n : ℝ) * U := by ring
      linarith only [htot, hKA0, hKR, hn_le, hT0_half, hRnU_nn, hnU_nn, h2_expand]
    exact_mod_cast hBudget_r

  have hArch0 : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) *
      (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) * (M_sieg : ℝ)) *
      ((2 * B * L_cap : ℕ) : ℝ) ^ T0 ≤ Real.exp A0 := by
    have hbox_le : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ≤ (4 * U) ^ n := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin (d + 1), ((L i + 1 : ℕ) : ℝ)
          ≤ ∏ _i : Fin (d + 1), (4 * U) :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => by
              have h1 : (L i : ℝ) ≤ (L_cap : ℝ) := by exact_mod_cast hL_le_cap i
              push_cast; linarith only [h1, hL_cap_le, hU_ge10]
        _ = (4 * U) ^ n := by simp [n]
    have h2N2 : 2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ Real.exp (2 * (n : ℝ) * Real.log (8 * U)) := by
      have h2n_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
        have : 1 ≤ 2 * n := by omega
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
      have hsq : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ (4 * U) ^ (2 * n) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hbox_le 2
        rw [← pow_mul, mul_comm n 2] at this; exact this
      have hmul : 2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2 ≤ (8 * U) ^ (2 * n) := by
        have h8 : (2 : ℝ) ^ (2 * n) * (4 * U) ^ (2 * n) = (8 * U) ^ (2 * n) := by
          rw [← mul_pow]; ring
        rw [← h8]; exact mul_le_mul h2n_ge2 hsq (by positivity) (by positivity)
      have hexp : (8 * U) ^ (2 * n) = Real.exp (2 * (n : ℝ) * Real.log (8 * U)) := by
        conv_lhs => rw [← Real.exp_log (mul_pos (by norm_num : (0 : ℝ) < 8) hU_pos), ← Real.exp_nat_mul]
        exact congrArg Real.exp (by rw [Nat.cast_mul, Nat.cast_ofNat])
      linarith only [hmul, hexp]
    have h2BL : ((2 * B * L_cap : ℕ) : ℝ) ≤ 6 * (B : ℝ) * U := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; nlinarith only [hL_cap_le, hB_ge2]
    have h2BL_pow : ((2 * B * L_cap : ℕ) : ℝ) ^ (2 * T0) ≤
        Real.exp (2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2BL (2 * T0)
      have h2 : (6 * (B : ℝ) * U) ^ (2 * T0) = Real.exp (2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U)) := by
        conv_lhs => rw [← Real.exp_log (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) (by linarith only [hB_ge2])) hU_pos), ← Real.exp_nat_mul]
        exact congrArg Real.exp (by rw [Nat.cast_mul, Nat.cast_ofNat])
      linarith only [h1, h2]
    have hqL_le : (((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ)) ^ h0 ≤ Real.exp ((h0 : ℝ) * (n : ℝ) * U) := by
      have hprod_le : ((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ) ≤ Real.exp ((n : ℝ) * U) := by
        rw [Nat.cast_prod]
        calc ∏ i : Fin (d + 1), ((q i ^ L i : ℕ) : ℝ)
            = ∏ i : Fin (d + 1), Real.exp ((L i : ℝ) * Real.log (q i : ℝ)) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              conv_lhs => rw [Nat.cast_pow, ← Real.exp_log (Nat.cast_pos.mpr (hprime i).pos), ← Real.exp_nat_mul]
          _ = Real.exp (∑ i : Fin (d + 1), (L i : ℝ) * Real.log (q i : ℝ)) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp ((n : ℝ) * U) := by
              refine Real.exp_le_exp.mpr ?_
              calc ∑ i : Fin (d + 1), (L i : ℝ) * Real.log (q i : ℝ)
                  ≤ ∑ _i : Fin (d + 1), U := Finset.sum_le_sum fun i _ => by
                    have hfl := Nat.floor_le (div_nonneg hU_pos.le (by linarith only [hlogq_ge i]))
                    exact (le_div_iff₀ (by linarith only [hlogq_ge i])).mp hfl
                _ = (n : ℝ) * U := by simp [n]
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le h0
      rwa [← Real.exp_nat_mul, ← mul_assoc] at hpow
    have hrew : ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) *
        (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) * (M_sieg : ℝ)) *
        ((2 * B * L_cap : ℕ) : ℝ) ^ T0 =
        (2 * ((∏ i : Fin (d + 1), (L i + 1) : ℕ) : ℝ) ^ 2) *
        (((2 * B * L_cap : ℕ) : ℝ) ^ (2 * T0)) *
        (((∏ i : Fin (d + 1), q i ^ L i : ℕ) : ℝ) ^ h0) := by
      dsimp only [M_sieg]; push_cast
      rw [show 2 * T0 = T0 + T0 by omega, pow_add]; ring
    rw [hrew]
    have hmul1 := mul_le_mul h2N2 h2BL_pow (by positivity) (Real.exp_pos _).le
    have hmul2 := mul_le_mul hmul1 hqL_le (by positivity) (by positivity)
    rwa [← Real.exp_add, ← Real.exp_add] at hmul2

  have hlogp_gt : (0.5 : ℝ) < Real.log (p : ℝ) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hp_ge2
    linarith [Real.log_two_gt_d9]
  have hPhase1 : ∀ j < K, ∀ k < R,
      Real.exp (A0 + (2 * (2 ^ k * h0) : ℕ) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) <
        (p : ℝ) ^ ((2 ^ k * h0) * δ_step j k / 4) := by
    intro j _ k _
    have h4dvd : 4 ∣ (2 ^ k * h0) * δ_step j k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh0_dvd4 _) _
    have hdiv_eq : (((2 ^ k * h0) * δ_step j k / 4 : ℕ) : ℝ) =
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ ((2 ^ k * h0) * δ_step j k / 4) =
        Real.exp ((((2 ^ k * h0) * δ_step j k / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have hhk_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) := by positivity
    have hδ_gt : 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j < (δ_step j k : ℝ) := by
      dsimp only [δ_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : A0 + 2 * ((2 ^ k * h0 : ℕ) : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) <
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 8 := by
      have h1 := mul_lt_mul_of_pos_left hδ_gt (by positivity : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) / 8)
      have h2 : ((2 ^ k * h0 : ℕ) : ℝ) / 8 *
          (8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U / (2 : ℝ) ^ j) =
          A0 + 2 * ((2 ^ k * h0 : ℕ) : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) := by
        field_simp [hhk_pos.ne']; ring
      linarith only [h1, h2]
    have hδ_pos : (0 : ℝ) < (δ_step j k : ℝ) := by dsimp only [δ_step]; positivity
    have hprod_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) := mul_pos hhk_pos hδ_pos
    have hlt2 : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 8 <
        ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    have hcast : ((2 * (2 ^ k * h0) : ℕ) : ℝ) = 2 * ((2 ^ k * h0 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; linarith only [hmul, hlt2]
  have hPhase2 : ∀ j < K,
      (Real.exp (A0 + ((h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) ^ D_rad <
        (p : ℝ) ^ ((2 ^ R * h0) * Δ2_step j / 4) := by
    intro j _
    rw [← Real.exp_nat_mul]
    have h4dvd : 4 ∣ (2 ^ R * h0) * Δ2_step j :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh0_dvd4 _) _
    have hdiv_eq : (((2 ^ R * h0) * Δ2_step j / 4 : ℕ) : ℝ) =
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ ((2 ^ R * h0) * Δ2_step j / 4) =
        Real.exp ((((2 ^ R * h0) * Δ2_step j / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have h16D_r : 16 * (D_rad : ℝ) ≤ (2 : ℝ) ^ R := by exact_mod_cast h16D_le
    have hΔ2_gt : A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j < (Δ2_step j : ℝ) := by
      dsimp only [Δ2_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hhR_pos : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) := by positivity
    have hΔ2_pos : (0 : ℝ) < (Δ2_step j : ℝ) := by dsimp only [Δ2_step]; positivity
    have hmul : ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) <
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 8 := by
      have := mul_lt_mul_of_pos_left hΔ2_gt (by positivity : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) / 8)
      linarith only [this]
    have hD_le_lhs : (D_rad : ℝ) * (A0 + ((h0 : ℝ) + 1) * ((n : ℝ) * U / (2 : ℝ) ^ j)) ≤
        ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) := by
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
      have hh0_ge1 : (1 : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ h0)
      have hrew : ((2 ^ R * h0 : ℕ) : ℝ) / 8 * (A0 / (h0 : ℝ) + (n : ℝ) * U / (2 : ℝ) ^ j) =
          ((2 : ℝ) ^ R / 8) * A0 + ((2 : ℝ) ^ R / 8) * (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ j) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hh0_pos.ne']
      rw [hrew]
      have ha1 : (D_rad : ℝ) * A0 ≤ ((2 : ℝ) ^ R / 8) * A0 := by
        nlinarith only [h16D_r, hA0_pos]
      have ha2 : (D_rad : ℝ) * ((h0 : ℝ) + 1) ≤ ((2 : ℝ) ^ R / 8) * (h0 : ℝ) := by
        nlinarith only [h16D_r, hh0_ge1]
      have hterm_nn : (0 : ℝ) ≤ (n : ℝ) * U / (2 : ℝ) ^ j := by positivity
      have ha2' := mul_le_mul_of_nonneg_right ha2 hterm_nn
      linarith only [ha1, ha2']
    have hprod_pos : (0 : ℝ) < ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) := mul_pos hhR_pos hΔ2_pos
    have hlt2 : ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 8 <
        ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    linarith only [hD_le_lhs, hmul, hlt2]
  have hPhase3 : ∀ j < K,
      Real.exp (A0 + (h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ (j + 1))) <
        (p : ℝ) ^ (h0 * Δ3_step j / 4) := by
    intro j _
    have h4dvd : 4 ∣ h0 * Δ3_step j := dvd_mul_of_dvd_left hh0_dvd4 _
    have hdiv_eq : ((h0 * Δ3_step j / 4 : ℕ) : ℝ) = (h0 : ℝ) * (Δ3_step j : ℝ) / 4 := by
      rw [Nat.cast_div h4dvd (by norm_num), Nat.cast_mul]; norm_num
    have hp_exp : (p : ℝ) ^ (h0 * Δ3_step j / 4) =
        Real.exp (((h0 * Δ3_step j / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [← Real.exp_log (by linarith only [hp_ge2] : (0 : ℝ) < (p : ℝ)), ← Real.exp_nat_mul]
    rw [hp_exp, Real.exp_lt_exp, hdiv_eq]
    have hh0_pos : (0 : ℝ) < (h0 : ℝ) := by positivity
    have hΔ3_gt : 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j < (Δ3_step j : ℝ) := by
      dsimp only [Δ3_step]; conv_rhs => rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hmul : A0 + (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ (j + 1)) < (h0 : ℝ) * (Δ3_step j : ℝ) / 8 := by
      have h1 := mul_lt_mul_of_pos_left hΔ3_gt (by positivity : (0 : ℝ) < (h0 : ℝ) / 8)
      have h2 : (h0 : ℝ) / 8 * (8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U / (2 : ℝ) ^ j) =
          A0 + (h0 : ℝ) * ((n : ℝ) * U / (2 : ℝ) ^ (j + 1)) := by
        rw [pow_succ]; field_simp [hh0_pos.ne']; ring
      linarith only [h1, h2]
    have hΔ3_pos : (0 : ℝ) < (Δ3_step j : ℝ) := by dsimp only [Δ3_step]; positivity
    have hprod_pos : (0 : ℝ) < (h0 : ℝ) * (Δ3_step j : ℝ) := mul_pos hh0_pos hΔ3_pos
    have hlt2 : (h0 : ℝ) * (Δ3_step j : ℝ) / 8 < (h0 : ℝ) * (Δ3_step j : ℝ) / 4 * Real.log (p : ℝ) := by
      nlinarith only [hlogp_gt, hprod_pos]
    linarith only [hmul, hlt2]

  have hV_bound : ∀ r_bd : ℕ, (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) →
      (∀ j < K, ∀ k < R,
        ((2 * ((2 ^ k * h0) * δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) ∧
      (∀ j < K,
        ((2 * ((2 ^ R * h0) * Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) ∧
      (∀ j < K,
        ((2 * (h0 * Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) ≤
          linearPadicBakerExpr p q B) := by

    have hA0_le : A0 ≤ (2 : ℝ) ^ 21 * Wstar ^ 2 * (n : ℝ) * U := by
      have hlog8 : Real.log (8 * U) ≤ 18 * Wstar :=
        le_trans (Real.log_le_log (by positivity) (by nlinarith only [hB_ge2, hU_pos])) hlog_6BU
      have hT0_le : (T0 : ℝ) ≤ 27000 * Wstar * (n : ℝ) * U := by
        have h1 : 52 * (K : ℝ) + 66 * (R : ℝ) + 29 ≤ 27000 * Wstar := by
          have h52K : 52 * (K : ℝ) ≤ 13000 * Wstar := by linarith only [hK_le]
          have h66R : 66 * (R : ℝ) ≤ 231 * Wstar := by nlinarith only [hR_le_7n, h2n_le_Wstar]
          linarith only [h52K, h66R, hWstar_ge4]
        have h2 : (T0 : ℝ) ≤ (52 * (K : ℝ) + 66 * (R : ℝ) + 29) * (n : ℝ) * U := by
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          linarith only [hT0_plus_d, hd_nn]
        have hnU_nn : (0 : ℝ) ≤ (n : ℝ) * U := by positivity
        nlinarith only [h1, h2, hnU_nn]
      have ht1 : 2 * (n : ℝ) * Real.log (8 * U) ≤ 36 * Wstar ^ 2 * (n : ℝ) * U := by
        have h1 : 2 * (n : ℝ) * Real.log (8 * U) ≤ 36 * Wstar * (n : ℝ) := by
          nlinarith only [hlog8, hn_pos]
        have h2 : 36 * Wstar * (n : ℝ) ≤ 36 * Wstar ^ 2 * (n : ℝ) * U := by
          have hWU : (1 : ℝ) ≤ Wstar * U := by nlinarith only [hWstar_ge4, hU_ge10]
          have hpos : (0 : ℝ) ≤ 36 * Wstar * (n : ℝ) := by
            have hWpos : (0 : ℝ) < Wstar := by linarith only [hWstar_ge4]
            exact mul_nonneg (mul_nonneg (by norm_num) hWpos.le) hn_pos.le
          have hm := mul_le_mul_of_nonneg_left hWU hpos
          have hring : 36 * Wstar * (n : ℝ) * (Wstar * U) = 36 * Wstar ^ 2 * (n : ℝ) * U := by ring
          linarith only [hm, hring]
        linarith only [h1, h2]
      have ht2 : 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤ 972000 * Wstar ^ 2 * (n : ℝ) * U := by
        have hWnn : (0 : ℝ) ≤ Wstar := by linarith only [hWstar_ge4]
        have hm1 : 2 * (T0 : ℝ) * Real.log (6 * (B : ℝ) * U) ≤
            2 * (27000 * Wstar * (n : ℝ) * U) * (18 * Wstar) :=
          mul_le_mul (by linarith only [hT0_le]) hlog_6BU hlog_6BU_pos.le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27000) hWnn) hn_pos.le) hU_pos.le))
        have hring : 2 * (27000 * Wstar * (n : ℝ) * U) * (18 * Wstar) = 972000 * Wstar ^ 2 * (n : ℝ) * U := by ring
        linarith only [hm1, hring]
      have ht3 : (h0 : ℝ) * (n : ℝ) * U ≤ (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by
        have hm := mul_le_mul_of_nonneg_right hh0_le (mul_nonneg hn_pos.le hU_pos.le)
        have hring1 : (h0 : ℝ) * ((n : ℝ) * U) = (h0 : ℝ) * (n : ℝ) * U := by ring
        have hring2 : (2 : ℝ) ^ 19 * Wstar ^ 2 * ((n : ℝ) * U) = (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by ring
        linarith only [hm, hring1, hring2]
      have hsum_coeff : (36 : ℝ) + 972000 + (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 21 := by norm_num
      have hW2nU_nn : (0 : ℝ) ≤ Wstar ^ 2 * (n : ℝ) * U :=
        mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hWstar_ge4]) 2) hn_pos.le) hU_pos.le
      dsimp only [A0]
      nlinarith only [ht1, ht2, ht3, hsum_coeff, hW2nU_nn]
    have h2R_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ (5 + 3 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hMaster : (2 : ℝ) * ((2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1))) +
        4 * Wstar + 4 ≤ linearPadicBakerExpr p q B := by
      have h1 : 8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) ≤
          (2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U := by
        have h16 : (16 * (n : ℝ) * U + 1) ≤ 17 * (n : ℝ) * U := by nlinarith only [hn_ge2, hU_ge10]
        have hh0_term : (h0 : ℝ) * (16 * (n : ℝ) * U + 1) ≤ 17 * (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by
          have hm := mul_le_mul hh0_le h16 (by nlinarith only [hn_pos, hU_pos])
            (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 19) (pow_nonneg (by linarith only [hWstar_ge4]) 2))
          have hring : (2 : ℝ) ^ 19 * Wstar ^ 2 * (17 * (n : ℝ) * U) = 17 * (2 : ℝ) ^ 19 * Wstar ^ 2 * (n : ℝ) * U := by ring
          linarith only [hm, hring]
        have hc : 8 * (2 : ℝ) ^ 21 + 17 * (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 25 := by norm_num
        have hnn : (0 : ℝ) ≤ Wstar ^ 2 * (n : ℝ) * U :=
          mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hWstar_ge4]) 2) hn_pos.le) hU_pos.le
        nlinarith only [hA0_le, hh0_term, hc, hnn]
      have h2 : 2 * ((2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1))) ≤
          (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) := by
        have hm1 : (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) ≤
            (2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U) :=
          mul_le_mul h2R_le h1
            (add_nonneg (by linarith only [hA0_pos]) (mul_nonneg (Nat.cast_nonneg h0) (by nlinarith only [hn_pos, hU_pos])))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        have hm2 : 2 * ((2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) * U)) =
            (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * ((n : ℝ) * Wstar ^ (4 + n)) := by
          dsimp only [U]
          have hp2 : 2 * (2 : ℝ) ^ (5 + 3 * n) * (2 : ℝ) ^ 25 * (2 : ℝ) ^ (20 + 20 * n) =
              (2 : ℝ) ^ (51 + 23 * n) := by
            rw [← pow_succ', ← pow_add, ← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
          have hW2 : Wstar ^ 2 * Wstar ^ (3 + d) = Wstar ^ (4 + n) := by
            rw [← pow_add]; exact congrArg (Wstar ^ ·) (by omega)
          calc 2 * ((2 : ℝ) ^ (5 + 3 * n) * ((2 : ℝ) ^ 25 * Wstar ^ 2 * (n : ℝ) *
                ((2 : ℝ) ^ (20 + 20 * n) * (p : ℝ) * Ω * Wstar ^ (3 + d))))
              = (2 * (2 : ℝ) ^ (5 + 3 * n) * (2 : ℝ) ^ 25 * (2 : ℝ) ^ (20 + 20 * n)) *
                (p : ℝ) * Ω * ((n : ℝ) * (Wstar ^ 2 * Wstar ^ (3 + d))) := by ring
            _ = (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * ((n : ℝ) * Wstar ^ (4 + n)) := by rw [hp2, hW2]
        have hnW : (n : ℝ) * Wstar ^ (4 + n) ≤ Wstar ^ (5 + n) := by
          rw [show 5 + n = (4 + n) + 1 by omega, pow_succ']
          have hle : (n : ℝ) ≤ Wstar := by linarith only [h2n_le_Wstar, hn_pos]
          exact mul_le_mul_of_nonneg_right hle (pow_nonneg (by linarith only [hWstar_ge4] : (0 : ℝ) ≤ Wstar) (4 + n))
        have h3 := mul_le_mul_of_nonneg_left hnW
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (51 + 23 * n)) (Nat.cast_nonneg p)) hOm_pos.le)
        linarith only [hm1, hm2, h3]
      have h3 : 4 * Wstar + 4 ≤ (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) := by
        have hsplit : (2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n) =
            (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) * Wstar ^ (5 + n) := by
          have hp2 : (2 : ℝ) ^ (51 + 23 * n) = (2 : ℝ) ^ (51 + 22 * n) * (2 : ℝ) ^ n := by
            rw [← pow_add]; exact congrArg ((2 : ℝ) ^ ·) (by omega)
          rw [hp2]; ring
        rw [hsplit]
        have h2big : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) :=
          le_trans (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3) (pow_le_pow_right₀ (by norm_num) (by omega))
        have hWpow : Wstar ≤ Wstar ^ (5 + n) := by
          simpa only [pow_one] using pow_le_pow_right₀ (by linarith only [hWstar_ge4]) (by omega : 1 ≤ 5 + n)
        have hprod1 : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) * (p : ℝ) := by
          have a1 : (8 : ℝ) ≤ (2 : ℝ) ^ (51 + 22 * n) * ((2 : ℝ) ^ n * Ω) := by nlinarith only [h2big, h2n_Om]
          nlinarith only [a1, hp_ge2]
        nlinarith only [hprod1, hWpow, hWstar_ge4]
      have h4 : 2 * ((2 : ℝ) ^ (51 + 23 * n) * (p : ℝ) * Ω * Wstar ^ (5 + n)) ≤
          linearPadicBakerExpr p q B := by
        dsimp only [linearPadicBakerExpr]
        have hpow_le : 2 * (2 : ℝ) ^ (51 + 23 * n) ≤ (2 : ℝ) ^ (54 + 24 * n) := by
          rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : (0 : ℝ) ≤ (p : ℝ) * Ω * Wstar ^ (5 + n) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hOm_pos.le)
            (pow_nonneg (by linarith only [hWstar_ge4] : (0 : ℝ) ≤ Wstar) _)
        have hmul := mul_le_mul_of_nonneg_right hpow_le hnn
        have hOm_eq : ∏ i : Fin (d + 1), Real.log (q i : ℝ) = Ω := rfl
        have hW_eq : linearPadicWStar p q B = Wstar := rfl
        rw [hOm_eq, hW_eq]; linarith only [hmul]
      linarith only [h2, h3, h4]
    intro r_bd hr_bd
    have h2rbd : 2 * (r_bd : ℝ) ≤ 4 * Wstar := by
      have hB1 : Real.log ((2 * B : ℝ) + 2) ≤ Wstar := by
        have : Real.log ((2 * B : ℝ) + 2) ≤ W1 := by
          dsimp only [W1, linearPadicW1]; linarith only [hlogOm_nn, hlogp_nn, hlogn_nn]
        linarith only [this, hWstar_ge_W1]
      linarith only [hr_bd, hB1]
    refine ⟨?_, ?_, ?_⟩
    · intro j _ k hk
      have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hδ_le : (δ_step j k : ℝ) ≤ 8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U + 1 := by
        dsimp only [δ_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg (by linarith only [hA0_pos] : (0 : ℝ) ≤ 8 * A0) (Nat.cast_nonneg (2 ^ k * h0)))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn_pos.le) hU_pos.le)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : 16 * (n : ℝ) * U / (2 : ℝ) ^ j ≤ 16 * (n : ℝ) * U :=
          div_le_self (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hn_pos.le) hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hhk_pos : (0 : ℝ) < ((2 ^ k * h0 : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (pow_pos (by norm_num) k) (by omega))
      have hprod : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have h1 : ((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ) ≤
            8 * A0 + ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hm := mul_le_mul_of_nonneg_left hδ_le hhk_pos.le
          have hrw : ((2 ^ k * h0 : ℕ) : ℝ) * (8 * A0 / ((2 ^ k * h0 : ℕ) : ℝ) + 16 * (n : ℝ) * U + 1) =
              8 * A0 + ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) := by
            field_simp [hhk_pos.ne']; ring
          linarith only [hm, hrw]
        have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        have h2 : 8 * A0 ≤ (2 : ℝ) ^ R * (8 * A0) := by nlinarith only [h2R_ge1, hA0_pos]
        have h3 : ((2 ^ k * h0 : ℕ) : ℝ) * (16 * (n : ℝ) * U + 1) ≤
            (2 : ℝ) ^ R * ((h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * (16 * (n : ℝ) * U + 1) :=
            mul_nonneg (Nat.cast_nonneg h0) (by nlinarith only [hn_pos, hU_pos])
          have hm := mul_le_mul_of_nonneg_right h2k_le hnn
          linarith only [hm]
        linarith only [h1, h2, h3]
      have hcast : ((2 * ((2 ^ k * h0) * δ_step j k) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * (((2 ^ k * h0 : ℕ) : ℝ) * (δ_step j k : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
    · intro j _
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hΔ2_le : (Δ2_step j : ℝ) ≤ A0 / (h0 : ℝ) + (n : ℝ) * U + 1 := by
        dsimp only [Δ2_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg hA0_pos.le (Nat.cast_nonneg h0))
          (div_nonneg (mul_nonneg hn_pos.le hU_pos.le) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : (n : ℝ) * U / (2 : ℝ) ^ j ≤ (n : ℝ) * U :=
          div_le_self (mul_nonneg hn_pos.le hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod : ((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hΔ2_le (Nat.cast_nonneg (2 ^ R * h0))
        have hrw : ((2 ^ R * h0 : ℕ) : ℝ) * (A0 / (h0 : ℝ) + (n : ℝ) * U + 1) =
            (2 : ℝ) ^ R * (A0 + (h0 : ℝ) * ((n : ℝ) * U + 1)) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hh0_pos.ne']; ring
        have hle2 : A0 + (h0 : ℝ) * ((n : ℝ) * U + 1) ≤ 8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * ((n : ℝ) * U) := mul_nonneg hh0_pos.le (mul_nonneg hn_pos.le hU_pos.le)
          nlinarith only [hA0_pos, hnn]
        have hle3 := mul_le_mul_of_nonneg_left hle2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) R)
        linarith only [hm, hrw, hle3]
      have hcast : ((2 * ((2 ^ R * h0) * Δ2_step j) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * (((2 ^ R * h0 : ℕ) : ℝ) * (Δ2_step j : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
    · intro j _
      have h2j_ge : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hΔ3_le : (Δ3_step j : ℝ) ≤ 8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U + 1 := by
        dsimp only [Δ3_step]; conv_lhs => rw [Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (add_nonneg
          (div_nonneg (by linarith only [hA0_pos] : (0 : ℝ) ≤ 8 * A0) (Nat.cast_nonneg h0))
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn_pos.le) hU_pos.le)
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)))
        have hdiv : 4 * (n : ℝ) * U / (2 : ℝ) ^ j ≤ 4 * (n : ℝ) * U :=
          div_le_self (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn_pos.le) hU_pos.le) h2j_ge
        linarith only [hfl, hdiv]
      have hh0_pos : (0 : ℝ) < (h0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hprod : (h0 : ℝ) * (Δ3_step j : ℝ) ≤
          (2 : ℝ) ^ R * (8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1)) := by
        have hm := mul_le_mul_of_nonneg_left hΔ3_le hh0_pos.le
        have hrw : (h0 : ℝ) * (8 * A0 / (h0 : ℝ) + 4 * (n : ℝ) * U + 1) =
            8 * A0 + (h0 : ℝ) * (4 * (n : ℝ) * U + 1) := by
          field_simp [hh0_pos.ne']; ring
        have h2R_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
        have hle2 : 8 * A0 + (h0 : ℝ) * (4 * (n : ℝ) * U + 1) ≤
            8 * A0 + (h0 : ℝ) * (16 * (n : ℝ) * U + 1) := by
          have hnn : (0 : ℝ) ≤ (h0 : ℝ) * ((n : ℝ) * U) := mul_nonneg hh0_pos.le (mul_nonneg hn_pos.le hU_pos.le)
          linarith only [hnn]
        nlinarith only [hm, hrw, hle2, h2R_ge1, hA0_pos]
      have hcast : ((2 * (h0 * Δ3_step j) + 2 * r_bd + 4 : ℕ) : ℝ) =
          2 * ((h0 : ℝ) * (Δ3_step j : ℝ)) + 2 * (r_bd : ℝ) + 4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; norm_num
      rw [hcast]; linarith only [hprod, h2rbd, hMaster]
  exact ⟨⟨U, K, h0, T0, L, L_cap, A0, δ_step, Δ2_step, Δ3_step, M_sieg,
      hU_ge10, h4U_lt_2K, hh0_ge16, hh0_dvd4, hT0_ge_d, hL_le_cap, hL_cap_le,
      hL_div_2K, hMsieg_pos, hA0_pos, fun _ _ => Nat.succ_pos _, fun _ => Nat.succ_pos _,
      fun _ => Nat.succ_pos _⟩,
    fun _ => rfl, rfl, hSiegel, hBudget, hArch0, hPhase1, hPhase2, hPhase3, hV_bound⟩

private lemma monomProd_le_exp_div_pow {d : ℕ} {q : Fin (d + 1) → ℕ}
    (hprime : ∀ i, (q i).Prime) {U : ℝ} (hU : 0 < U)
    {L : Fin (d + 1) → ℕ} (hL : ∀ i, L i = ⌊U / Real.log (q i : ℝ)⌋₊)
    {j : ℕ} {μ : Fin (d + 1) → ℕ} (hμ : ∀ i, μ i ≤ L i / 2 ^ j) :
    (monomProd q μ : ℝ) ≤ Real.exp (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) := by
  dsimp only [monomProd]
  rw [Nat.cast_prod]
  have hlog_pos : ∀ i, 0 < Real.log (q i : ℝ) := fun i =>
    Real.log_pos (by exact_mod_cast (hprime i).one_lt)
  calc ∏ i : Fin (d + 1), ((q i ^ μ i : ℕ) : ℝ)
      = ∏ i : Fin (d + 1), Real.exp ((μ i : ℝ) * Real.log (q i : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        conv_lhs => rw [Nat.cast_pow, ← Real.exp_log (Nat.cast_pos.mpr (hprime i).pos), ← Real.exp_nat_mul]
    _ = Real.exp (∑ i : Fin (d + 1), (μ i : ℝ) * Real.log (q i : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) := by
        refine Real.exp_le_exp.mpr ?_
        calc ∑ i : Fin (d + 1), (μ i : ℝ) * Real.log (q i : ℝ)
            ≤ ∑ _i : Fin (d + 1), (U / (2 : ℝ) ^ j) := Finset.sum_le_sum fun i _ => by
              have hdiv_le : (μ i : ℝ) ≤ (L i : ℝ) / (2 : ℝ) ^ j := by
                have h1 : μ i * 2 ^ j ≤ L i := by
                  calc μ i * 2 ^ j ≤ (L i / 2 ^ j) * 2 ^ j := Nat.mul_le_mul_right _ (hμ i)
                    _ ≤ L i := Nat.div_mul_le_self _ _
                have h2 : (μ i : ℝ) * (2 : ℝ) ^ j ≤ (L i : ℝ) := by exact_mod_cast h1
                exact (le_div_iff₀ (by positivity)).mpr h2
              have hL_le : (L i : ℝ) * Real.log (q i : ℝ) ≤ U := by
                rw [hL i]
                have hfl := Nat.floor_le (div_nonneg hU.le (hlog_pos i).le)
                exact (le_div_iff₀ (hlog_pos i)).mp hfl
              calc (μ i : ℝ) * Real.log (q i : ℝ)
                  ≤ ((L i : ℝ) / (2 : ℝ) ^ j) * Real.log (q i : ℝ) :=
                    mul_le_mul_of_nonneg_right hdiv_le (hlog_pos i).le
                _ = ((L i : ℝ) * Real.log (q i : ℝ)) / (2 : ℝ) ^ j := by ring
                _ ≤ U / (2 : ℝ) ^ j := div_le_div_of_nonneg_right hL_le (by positivity)
          _ = ((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma abs_etaCoord_le {d B L_cap : ℕ} {u v : Fin (d + 1) → ℕ}
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    {μ : Fin (d + 1) → ℕ} (hμ : ∀ i, μ i ≤ L_cap) (r : Fin d) :
    |etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| ≤ (2 * B * L_cap : ℤ) := by
  dsimp only [etaCoord]
  have hb : ∀ i, |(u i : ℤ) - (v i : ℤ)| ≤ (B : ℤ) := fun i => by
    have h1 := hu i; have h2 := hv i; rw [abs_le]; omega
  have hμ1 : |(μ r.castSucc : ℤ)| = (μ r.castSucc : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hμ2 : |(μ (Fin.last d) : ℤ)| = (μ (Fin.last d) : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  calc |((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) * (μ r.castSucc : ℤ) -
        ((u r.castSucc : ℤ) - (v r.castSucc : ℤ)) * (μ (Fin.last d) : ℤ)|
      ≤ |((u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)) * (μ r.castSucc : ℤ)| +
        |((u r.castSucc : ℤ) - (v r.castSucc : ℤ)) * (μ (Fin.last d) : ℤ)| := abs_sub _ _
    _ = |(u (Fin.last d) : ℤ) - (v (Fin.last d) : ℤ)| * (μ r.castSucc : ℤ) +
        |(u r.castSucc : ℤ) - (v r.castSucc : ℤ)| * (μ (Fin.last d) : ℤ) := by
        rw [abs_mul, abs_mul, hμ1, hμ2]
    _ ≤ (B : ℤ) * (L_cap : ℤ) + (B : ℤ) * (L_cap : ℤ) := by
        have hle1 : (μ r.castSucc : ℤ) ≤ (L_cap : ℤ) := Int.ofNat_le.mpr (hμ r.castSucc)
        have hle2 : (μ (Fin.last d) : ℤ) ≤ (L_cap : ℤ) := Int.ofNat_le.mpr (hμ (Fin.last d))
        have hm1 := mul_le_mul (hb (Fin.last d)) hle1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hm2 := mul_le_mul (hb r.castSucc) hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [hm1, hm2]
    _ = (2 * B * L_cap : ℤ) := by push_cast; ring

private lemma slice_weighted_sum_le_exp {d B L_cap T0 M_sieg j : ℕ}
    {q : Fin (d + 1) → ℕ} (hprime : ∀ i, (q i).Prime)
    {u v : Fin (d + 1) → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    {U A0 : ℝ} (hU : 0 < U)
    {L : Fin (d + 1) → ℕ} (hL : ∀ i, L i = ⌊U / Real.log (q i : ℝ)⌋₊)
    (hL_cap : ∀ i, L i ≤ L_cap) (h2BL_pos : 1 ≤ 2 * B * L_cap)
    {N_box : ℕ}
    (hArch0 : (N_box : ℝ) * (2 * (N_box : ℝ) * (M_sieg : ℝ)) *
      ((2 * B * L_cap : ℕ) : ℝ) ^ T0 ≤ Real.exp A0)
    {S_j : Finset (Fin (d + 1) → ℕ)} (hcard : S_j.card ≤ N_box)
    (hμ_bd : ∀ μ ∈ S_j, ∀ i, μ i ≤ L i / 2 ^ j)
    {P_j : (Fin (d + 1) → ℕ) → ℤ} (hP_bd : ∀ μ ∈ S_j, |P_j μ| ≤ (2 * N_box * M_sieg : ℤ))
    {τ : Fin d → ℕ} (hτ : ∑ r : Fin d, τ r ≤ T0)
    {α_exp : ℝ} (hα : 0 ≤ α_exp) :
    ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
      (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
      (monomProd q μ : ℝ) ^ α_exp ≤
    Real.exp (A0 + α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
  have h2BL_ge1 : (1 : ℝ) ≤ ((2 * B * L_cap : ℕ) : ℝ) := by exact_mod_cast h2BL_pos
  have hterm : ∀ μ ∈ S_j,
      (|P_j μ| : ℝ) *
        (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
        (monomProd q μ : ℝ) ^ α_exp ≤
      (2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
        Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
    intro μ hμ
    have hP_r : (|P_j μ| : ℝ) ≤ 2 * (N_box : ℝ) * (M_sieg : ℝ) := by
      have := hP_bd μ hμ; exact_mod_cast this
    have hμ_cap : ∀ i, μ i ≤ L_cap := fun i =>
      le_trans (hμ_bd μ hμ i) (le_trans (Nat.div_le_self _ _) (hL_cap i))
    have heta_prod : ∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r) ≤
        ((2 * B * L_cap : ℕ) : ℝ) ^ T0 := by
      calc ∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)
          ≤ ∏ r : Fin d, ((2 * B * L_cap : ℕ) : ℝ) ^ (τ r) :=
            Finset.prod_le_prod (fun r _ => pow_nonneg (by exact_mod_cast abs_nonneg _) _)
              fun r _ => pow_le_pow_left₀ (by exact_mod_cast abs_nonneg _)
                (by exact_mod_cast abs_etaCoord_le hu hv hμ_cap r) _
        _ = ((2 * B * L_cap : ℕ) : ℝ) ^ (∑ r : Fin d, τ r) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ((2 * B * L_cap : ℕ) : ℝ) ^ T0 := pow_le_pow_right₀ h2BL_ge1 hτ
    have hR_pow : (monomProd q μ : ℝ) ^ α_exp ≤
        Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by
      have hR_le := monomProd_le_exp_div_pow hprime hU hL (hμ_bd μ hμ)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hR_le hα
      rwa [← Real.exp_mul, mul_comm (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j) α_exp] at h1
    have hm1 := mul_le_mul hP_r heta_prod
      (Finset.prod_nonneg fun _ _ => pow_nonneg (by exact_mod_cast abs_nonneg _) _)
      (by positivity)
    exact mul_le_mul hm1 hR_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  calc ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
          (∏ r : Fin d, (|etaCoord (fun i => (u i : ℤ) - (v i : ℤ)) μ r| : ℝ) ^ (τ r)) *
          (monomProd q μ : ℝ) ^ α_exp
      ≤ ∑ _μ ∈ S_j, ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) :=
        Finset.sum_le_sum hterm
    _ = (S_j.card : ℝ) * ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N_box : ℝ) * ((2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0 *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((N_box : ℝ) * (2 * (N_box : ℝ) * (M_sieg : ℝ)) * ((2 * B * L_cap : ℕ) : ℝ) ^ T0) *
          Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := by ring
    _ ≤ Real.exp A0 * Real.exp (α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right hArch0 (Real.exp_pos _).le
    _ = Real.exp (A0 + α_exp * (((d + 1 : ℕ) : ℝ) * U / (2 : ℝ) ^ j)) := (Real.exp_add _ _).symm

private lemma abs_psiSigned_le_weighted_sum {d : ℕ} {q : Fin (d + 1) → ℕ}
    {b : Fin (d + 1) → ℤ} {S_j : Finset (Fin (d + 1) → ℕ)}
    {P_j sgn_j : (Fin (d + 1) → ℕ) → ℤ}
    (hsgn : ∀ μ ∈ S_j, sgn_j μ = 1 ∨ sgn_j μ = -1)
    (m : ℕ) (τ : Fin d → ℕ) :
    (|PsiSigned q b S_j P_j sgn_j m τ| : ℝ) ≤
      ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
        (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
        (monomProd q μ : ℝ) ^ (m : ℝ) := by
  dsimp only [PsiSigned]
  rw [Int.cast_sum]
  calc |∑ μ ∈ S_j, ((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (sgn_j μ * (monomProd q μ : ℤ)) ^ m : ℤ) : ℝ)|
      ≤ ∑ μ ∈ S_j, |((P_j μ * (∏ r : Fin d, etaCoord b μ r ^ τ r) *
          (sgn_j μ * (monomProd q μ : ℤ)) ^ m : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ μ ∈ S_j, (|P_j μ| : ℝ) *
          (∏ r : Fin d, (|etaCoord b μ r| : ℝ) ^ (τ r)) *
          (monomProd q μ : ℝ) ^ (m : ℝ) := by
        refine Finset.sum_congr rfl fun μ hμ => ?_
        have hs1 : |(sgn_j μ : ℝ)| = 1 := by
          rcases hsgn μ hμ with h | h <;> rw [h] <;> norm_num
        have hmn : |(monomProd q μ : ℝ)| = (monomProd q μ : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        push_cast
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_pow, abs_mul, hs1, one_mul, hmn,
            ← Int.cast_abs, Real.rpow_natCast]
        congr 2
        refine Finset.prod_congr rfl fun r _ => by rw [abs_pow, ← Int.cast_abs]

private theorem linear_padic_baker_core_p5 {d p B : ℕ} (hd : 1 ≤ d) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hB : 2 ≤ B)
    {q : Fin (d + 1) → ℕ} (hinj : Function.Injective q)
    (hprime : ∀ i, (q i).Prime) (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin (d + 1) → ℕ} (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hlast_ne : u (Fin.last d) ≠ v (Fin.last d)) :
    (padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) : ℝ) ≤ linearPadicBakerExpr p q B := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set V : ℕ := padicValInt p ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
    ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i))
  set b : Fin (d + 1) → ℤ := fun i => (u i : ℤ) - (v i : ℤ)
  have hbd_ne : b (Fin.last d) ≠ 0 := by dsimp only [b]; omega
  have hdiff_ne : (∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) ≠ 0 := by
    intro h0
    have hnat : (∏ i : Fin (d + 1), q i ^ u i) = ∏ i : Fin (d + 1), q i ^ v i := by
      have : ((∏ i : Fin (d + 1), q i ^ u i : ℕ) : ℤ) = ((∏ i : Fin (d + 1), q i ^ v i : ℕ) : ℤ) := by
        push_cast; linarith only [h0]
      exact_mod_cast this
    have hfac := congrArg (fun x => Nat.factorization x (q (Fin.last d))) hnat
    have hfp : ∀ w : Fin (d + 1) → ℕ,
        (∏ i : Fin (d + 1), q i ^ w i).factorization (q (Fin.last d)) = w (Fin.last d) := fun w => by
      have hsum_app : ∀ (s : Finset (Fin (d + 1))) (f : Fin (d + 1) → ℕ →₀ ℕ) (a : ℕ),
          (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := fun s f a => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finsupp.add_apply, ih]
      rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (hprime i).ne_zero), hsum_app]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime (Fin.last d)).factorization_self, smul_eq_mul, mul_one]
      · intro i _ hi
        rw [Nat.factorization_pow, Finsupp.smul_apply, (hprime i).factorization,
            Finsupp.single_eq_of_ne (fun h => hi (hinj h.symm)), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfp u, hfp v] at hfac
    exact hlast_ne hfac
  have hdvd : ((p : ℤ) ^ V) ∣ ((∏ i : Fin (d + 1), (q i : ℤ) ^ (u i)) -
      ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i)) :=
    (padicValInt_dvd_iff _ _).mpr (Or.inr le_rfl)

  by_contra hgt; push Not at hgt
  set R : ℕ := d + 6
  set D_rad : ℕ := 2 ^ (d + 2)
  have h16D : 16 * D_rad ≤ 2 ^ R := by
    dsimp only [D_rad, R]
    have h16 : (16 : ℕ) = 2 ^ 4 := rfl
    have heq : 16 * 2 ^ (d + 2) = 2 ^ (d + 6) := by
      rw [h16, ← pow_add]; exact congrArg (2 ^ ·) (by omega)
    omega
  obtain ⟨P, hL_eq, hMsieg_eq, hSiegel, hBudget, hArch0, hPhase1, hPhase2, hPhase3, hV_bd⟩ :=
    linear_baker_param_bounds hd hp hB hprime (C_coset := p) (D_rad := D_rad) (R := R)
      hp.one_le (by omega) (Nat.one_le_pow _ _ (by norm_num)) (by omega) h16D
  set r_bd : ℕ := padicValInt p (b (Fin.last d))
  have hrbd_le : (r_bd : ℝ) ≤ 2 * Real.log ((2 * B : ℝ) + 2) :=
    padicValInt_le_two_log hp hbd_ne (by dsimp only [b]; have := hu (Fin.last d); have := hv (Fin.last d); rw [abs_le]; omega)
  obtain ⟨hV1, hV2, hV3⟩ := hV_bd r_bd hrbd_le

  set B0 : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun i => Finset.range (P.L i + 1)
  have hB0_card : B0.card = ∏ i : Fin (d + 1), (P.L i + 1) := by
    dsimp only [B0]; rw [Fintype.card_piFinset]; simp
  have hp_pos : 0 < p := hp.pos
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hcard_mul : (Fintype.card (ZMod p)) * (2 * (P.h0 * (simplexFinset d P.T0).card)) < B0.card := by
    rw [ZMod.card p, hB0_card]
    have : p * (2 * (P.h0 * (simplexFinset d P.T0).card)) =
        2 * p * (P.h0 * (simplexFinset d P.T0).card) := by ring
    omega
  obtain ⟨r0, -, hS0_card⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := B0) (t := (Finset.univ : Finset (ZMod p)))
    (f := fun lam => (monomProd q lam : ZMod p))
    (n := 2 * (P.h0 * (simplexFinset d P.T0).card))
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
    (by rw [Finset.card_univ]; exact le_of_lt hcard_mul)
  set S0 : Finset (Fin (d + 1) → ℕ) := B0.filter fun lam => (monomProd q lam : ZMod p) = r0
  have hS0_sub : S0 ⊆ B0 := Finset.filter_subset _ _
  have hS0_le_box : S0.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) := by
    rw [← hB0_card]; exact Finset.card_le_card hS0_sub

  set E_set : Finset (ℕ × (Fin d → ℕ)) := Finset.range P.h0 ×ˢ simplexFinset d P.T0
  have hE_card : E_set.card = P.h0 * (simplexFinset d P.T0).card := by
    dsimp only [E_set]; rw [Finset.card_product, Finset.card_range]
  have hE_pos : 1 ≤ E_set.card := by
    rw [hE_card]
    refine Nat.mul_pos (by have := P.hh0_ge16; omega) ?_
    rw [Finset.card_pos]
    exact ⟨0, mem_simplexFinset.mpr (by simp)⟩
  have h2E_le_N : 2 * E_set.card ≤ S0.card := by rw [hE_card]; exact hS0_card
  let eE : Fin E_set.card ≃ E_set := E_set.equivFin.symm
  let eS : Fin S0.card ≃ S0 := S0.equivFin.symm
  let A_mat : Fin E_set.card → Fin S0.card → ℤ := fun row col =>
    let m := (eE row).val.1
    let τ := (eE row).val.2
    let lam := (eS col).val
    (∏ r : Fin d, etaCoord b lam r ^ τ r) * (monomProd q lam : ℤ) ^ m
  have hA_bound : ∀ row col, |A_mat row col| ≤ (P.M_sieg : ℤ) := by
    intro row col
    dsimp only [A_mat]
    set m := (eE row).val.1
    set τ := (eE row).val.2
    set lam := (eS col).val
    have hE_mem := (eE row).property
    have hm_lt : m < P.h0 := Finset.mem_range.mp (Finset.mem_product.mp hE_mem).1
    have hτ_le : ∑ r : Fin d, τ r ≤ P.T0 := mem_simplexFinset.mp (Finset.mem_product.mp hE_mem).2
    have hlam_B0 : lam ∈ B0 := hS0_sub (eS col).property
    have hlam_L : ∀ i, lam i ≤ P.L i := fun i => by
      have := (Fintype.mem_piFinset.mp hlam_B0) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hlam_cap : ∀ i, lam i ≤ P.L_cap := fun i => le_trans (hlam_L i) (P.hL_le_cap i)
    have h2BL_ge1 : (1 : ℤ) ≤ (2 * B * P.L_cap : ℤ) := by
      have h1 : 1 ≤ P.L_cap := by
        have := P.hU_ge10; have := P.hL_cap_le
        by_contra h0; push Not at h0
        have hLc0 : P.L_cap = 0 := by omega
        have hL0 : ∀ i, P.L i = 0 := fun i => Nat.eq_zero_of_le_zero (hLc0 ▸ P.hL_le_cap i)
        have hbox1 : ∏ i : Fin (d + 1), (P.L i + 1) = 1 := by simp [hL0]
        omega
      have : 1 ≤ 2 * B * P.L_cap := by nlinarith only [hB, h1]
      exact_mod_cast this
    have heta_bd : |∏ r : Fin d, etaCoord b lam r ^ τ r| ≤ ((2 * B * P.L_cap : ℤ)) ^ P.T0 := by
      rw [Finset.abs_prod]
      calc ∏ r : Fin d, |etaCoord b lam r ^ τ r|
          = ∏ r : Fin d, |etaCoord b lam r| ^ τ r := Finset.prod_congr rfl fun r _ => abs_pow _ _
        _ ≤ ∏ r : Fin d, (2 * B * P.L_cap : ℤ) ^ τ r :=
            Finset.prod_le_prod (fun r _ => pow_nonneg (abs_nonneg _) _) fun r _ =>
              pow_le_pow_left₀ (abs_nonneg _) (abs_etaCoord_le hu hv hlam_cap r) _
        _ = (2 * B * P.L_cap : ℤ) ^ (∑ r : Fin d, τ r) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ (2 * B * P.L_cap : ℤ) ^ P.T0 := pow_le_pow_right₀ h2BL_ge1 hτ_le
    have hR_le : (monomProd q lam : ℤ) ^ m ≤ ((∏ i : Fin (d + 1), q i ^ P.L i : ℕ) : ℤ) ^ P.h0 := by
      have h1 : monomProd q lam ≤ ∏ i : Fin (d + 1), q i ^ P.L i :=
        Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_right (hprime i).pos (hlam_L i)
      have h2 : (monomProd q lam) ^ m ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0 := by
        calc (monomProd q lam) ^ m ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ m := Nat.pow_le_pow_left h1 m
          _ ≤ (∏ i : Fin (d + 1), q i ^ P.L i) ^ P.h0 :=
              Nat.pow_le_pow_right (Finset.prod_pos fun i _ => pow_pos (hprime i).pos _) (by omega)
      exact_mod_cast h2
    have hm_nn : |(monomProd q lam : ℤ)| = (monomProd q lam : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, hm_nn, hMsieg_eq]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul heta_bd hR_le (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  obtain ⟨p_vec, ⟨j0_nz, hp_nz⟩, hp_bd, hp_zero⟩ :=
    siegel_lemma_int A_mat hE_pos h2E_le_N P.hMsieg_pos hA_bound
  set P0 : (Fin (d + 1) → ℕ) → ℤ := fun lam =>
    if h : lam ∈ S0 then p_vec (eS.symm ⟨lam, h⟩) else 0
  have hP0_nz : ∃ lam ∈ S0, P0 lam ≠ 0 :=
    ⟨(eS j0_nz).val, (eS j0_nz).property, by
      dsimp only [P0]; rw [dif_pos (eS j0_nz).property]; simpa using hp_nz⟩
  have hP0_bd : ∀ lam ∈ S0, |P0 lam| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
    intro lam hlam
    dsimp only [P0]; rw [dif_pos hlam]
    have h1 := hp_bd (eS.symm ⟨lam, hlam⟩)
    have h2 : (S0.card : ℤ) ≤ ((∏ i : Fin (d + 1), (P.L i + 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hS0_le_box
    have hM_nn : (0 : ℤ) ≤ (P.M_sieg : ℤ) := Nat.cast_nonneg _
    nlinarith only [h1, h2, hM_nn]
  have hP0_zero : ∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ P.T0 →
      PsiSigned q b S0 P0 (fun _ => 1) m τ = 0 := by
    intro m hm τ hτ
    have hmem : (m, τ) ∈ E_set := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm, mem_simplexFinset.mpr hτ⟩
    have hz := hp_zero (eE.symm ⟨(m, τ), hmem⟩)
    dsimp only [PsiSigned]
    have hsum_eq : ∑ lam ∈ S0, P0 lam * (∏ r : Fin d, etaCoord b lam r ^ τ r) *
          ((1 : ℤ) * (monomProd q lam : ℤ)) ^ m =
        ∑ col : Fin S0.card, A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col := by
      rw [← Finset.sum_attach S0]
      exact Fintype.sum_equiv eS.symm
        (fun x : S0 => P0 x.val * (∏ r : Fin d, etaCoord b x.val r ^ τ r) *
          ((1 : ℤ) * (monomProd q x.val : ℤ)) ^ m)
        (fun col : Fin S0.card => A_mat (eE.symm ⟨(m, τ), hmem⟩) col * p_vec col)
        fun x => by
          dsimp only [P0, A_mat]
          rw [dif_pos x.property, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          ring
    rw [hsum_eq]; exact hz

  set drop_j : ℕ → ℕ := fun j => (∑ k ∈ Finset.range R, P.δ_step j k) + P.Δ2_step j + P.Δ3_step j
  set T_rem : ℕ → ℕ := fun j => P.T0 - ∑ j' ∈ Finset.range j, drop_j j'
  have h2BL_pos : 1 ≤ 2 * B * P.L_cap := by
    have h1 : 1 ≤ P.L_cap := by
      by_contra h0; push Not at h0
      have hLc0 : P.L_cap = 0 := by omega
      have hL0 : ∀ i, P.L i = 0 := fun i => Nat.eq_zero_of_le_zero (hLc0 ▸ P.hL_le_cap i)
      have hbox1 : ∏ i : Fin (d + 1), (P.L i + 1) = 1 := by simp [hL0]
      omega
    nlinarith only [hB, h1]

  have hInd : ∀ j ≤ P.K,
      ∃ (S_j : Finset (Fin (d + 1) → ℕ)) (P_j sgn_j : (Fin (d + 1) → ℕ) → ℤ),
        S_j.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) ∧
        (∀ μ ∈ S_j, ∀ i, μ i ≤ P.L i / 2 ^ j) ∧
        (∃ μ ∈ S_j, P_j μ ≠ 0) ∧
        (∀ μ ∈ S_j, |P_j μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ)) ∧
        (∀ μ ∈ S_j, sgn_j μ = 1 ∨ sgn_j μ = -1) ∧
        (∀ μ₁ ∈ S_j, ∀ μ₂ ∈ S_j,
          (p : ℤ) ∣ (sgn_j μ₁ * (monomProd q μ₁ : ℤ) - sgn_j μ₂ * (monomProd q μ₂ : ℤ))) ∧
        (∀ m < P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_rem j →
          PsiSigned q b S_j P_j sgn_j m τ = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨S0, P0, fun _ => 1, hS0_le_box, fun μ hμ i => by
          have := (Fintype.mem_piFinset.mp (hS0_sub hμ)) i
          simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp this),
        hP0_nz, hP0_bd, fun _ _ => Or.inl rfl, fun μ₁ h1 μ₂ h2 => ?_, fun m hm τ hτ => ?_⟩
      · have he1 := (Finset.mem_filter.mp h1).2
        have he2 := (Finset.mem_filter.mp h2).2
        have hsub0 : (((monomProd q μ₁ : ℤ) - (monomProd q μ₂ : ℤ) : ℤ) : ZMod p) = 0 := by
          push_cast; rw [he1, he2, sub_self]
        simpa only [one_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
      · exact hP0_zero m hm τ (by simpa [T_rem] using hτ)
    | succ j ih =>
      intro hjK
      have hj_lt : j < P.K := by omega
      obtain ⟨S_j, P_j, sgn_j, hcard_j, hμ_j, ⟨μ0, hμ0_mem, hμ0_ne⟩, hP_j, hsgn_j, hcoset_j, hzero_j⟩ :=
        ih (by omega)
      have hdrop_le : drop_j j ≤ T_rem j := by
        have hsum_j1 : ∑ j' ∈ Finset.range (j + 1), drop_j j' ≤ P.T0 :=
          le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : j + 1 ≤ P.K))) hBudget
        rw [Finset.sum_range_succ] at hsum_j1
        dsimp only [T_rem]; omega

      set T_in : ℕ → ℕ := fun k => T_rem j - ∑ k' ∈ Finset.range k, P.δ_step j k'
      have hPhase1_loop : ∀ k ≤ R,
          ∀ m < 2 ^ k * P.h0, ∀ τ : Fin d → ℕ, ∑ r : Fin d, τ r ≤ T_in k →
            PsiSigned q b S_j P_j sgn_j m τ = 0 := by
        intro k
        induction k with
        | zero =>
          intro _ m hm τ hτ
          exact hzero_j m (by simpa using hm) τ (by simpa [T_in] using hτ)
        | succ k ihk =>
          intro hkR
          have hk_lt : k < R := by omega
          have hδ_le_Tin : P.δ_step j k ≤ T_in k := by
            have hsum_k1 : ∑ k' ∈ Finset.range (k + 1), P.δ_step j k' ≤ drop_j j := by
              have h1 := Finset.sum_le_sum_of_subset (f := P.δ_step j) (Finset.range_mono (by omega : k + 1 ≤ R))
              dsimp only [drop_j]; omega
            rw [Finset.sum_range_succ] at hsum_k1
            dsimp only [T_in]; omega
          have hTin_succ : T_in (k + 1) = T_in k - P.δ_step j k := by
            dsimp only [T_in]; rw [Finset.sum_range_succ]; omega
          have hV_step : (2 ^ k * P.h0) * P.δ_step j k + 2 * r_bd + 4 ≤ V := by
            have h1 := lt_of_le_of_lt (hV1 j hj_lt k hk_lt) hgt
            have h2 : 2 * ((2 ^ k * P.h0) * P.δ_step j k) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
            omega
          have hstep := signed_phase1_double_step hp5
            (h := 2 ^ k * P.h0) (Δ := P.δ_step j k) (T := T_in k) (V := V)
            (by have := P.hh0_ge16; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
            (P.hδ_ge1 j k) hδ_le_Tin hndvd hbd_ne hdvd hV_step μ0 hsgn_j (hsgn_j μ0 hμ0_mem)
            (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
            (ihk (by omega))
            (fun m hm τ hτ => by
              have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
                have : T_in k - P.δ_step j k ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
                omega
              have hm_le : (m : ℝ) ≤ ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) := by exact_mod_cast hm.le
              have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
                hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j hP_j hτ_T0 (Nat.cast_nonneg m)
              have hexp_mono : Real.exp (P.A0 + (m : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
                  Real.exp (P.A0 + ((2 * (2 ^ k * P.h0) : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
                Real.exp_le_exp.mpr (by
                  have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                    have := P.hU_ge10; positivity
                  nlinarith only [hm_le, hnn])
              exact lt_of_le_of_lt (le_trans (abs_psiSigned_le_weighted_sum hsgn_j m τ) (le_trans hw hexp_mono))
                (hPhase1 j hj_lt k hk_lt))
          intro m hm τ hτ
          rw [hTin_succ] at hτ
          have hm' : m < 2 * (2 ^ k * P.h0) := by rw [pow_succ'] at hm; linarith only [hm]
          exact hstep m hm' τ hτ

      have hΔ2_le_TinR : P.Δ2_step j ≤ T_in R := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hV_p2 : (2 ^ R * P.h0) * P.Δ2_step j + 2 * r_bd + 4 ≤ V := by
        have h1 := lt_of_le_of_lt (hV2 j hj_lt) hgt
        have h2 : 2 * ((2 ^ R * P.h0) * P.Δ2_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hp2 := signed_phase2_halving_step hp5
        (h_R := 2 ^ R * P.h0) (h0 := P.h0) (Δ := P.Δ2_step j) (T := T_in R) (V := V)
        (by have : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 (by norm_num); nlinarith only [this, P.hh0_ge16])
        (P.hΔ2_ge1 j) hΔ2_le_TinR hinj hprime hndvd hbd_ne hdvd hV_p2 μ0 hsgn_j (hsgn_j μ0 hμ0_mem)
        (fun lam hlam => hcoset_j lam hlam μ0 hμ0_mem)
        (hPhase1_loop R le_rfl)
        (fun m hm τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            have : T_in R - P.Δ2_step j ≤ P.T0 := by dsimp only [T_in, T_rem]; omega
            omega
          have hm_le : (m : ℝ) + (1 : ℝ) / 2 ≤ (P.h0 : ℝ) + 1 := by
            have : (m : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm.le
            linarith only [this]
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_j hμ_j hP_j hτ_T0 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1 / 2)
          have hexp_mono : Real.exp (P.A0 + ((m : ℝ) + 1 / 2) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) ≤
              Real.exp (P.A0 + ((P.h0 : ℝ) + 1) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j)) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ j := by
                have := P.hU_ge10; positivity
              nlinarith only [hm_le, hnn])
          have hpow := pow_le_pow_left₀
            (Finset.sum_nonneg fun lam _ => by
              have h1 : (0 : ℝ) ≤ |(P_j lam : ℝ)| := abs_nonneg _
              have h2 : (0 : ℝ) ≤ ∏ r : Fin d, |(etaCoord b lam r : ℝ)| ^ τ r :=
                Finset.prod_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _
              have h3 : (0 : ℝ) ≤ (monomProd q lam : ℝ) ^ ((m : ℝ) + 1 / 2) :=
                Real.rpow_nonneg (Nat.cast_nonneg _) _
              exact mul_nonneg (mul_nonneg h1 h2) h3)
            (le_trans hw hexp_mono) (2 ^ (d + 2))
          exact lt_of_le_of_lt hpow (hPhase2 j hj_lt))
      dsimp only at hp2
      obtain ⟨sgn_slice, hsgn_sl_valid, hcoset_sl, hzero_sl⟩ := hp2

      set αstar : SignedIdx (d + 1) :=
        (⟨if sgn_j μ0 = 1 then 0 else 1, by split_ifs <;> norm_num⟩,
         fun i => ⟨μ0 i % 2, Nat.mod_lt _ (by norm_num)⟩)
      set S_next : Finset (Fin (d + 1) → ℕ) :=
        (S_j.filter (fun lam => (if sgn_j lam = 1 then 0 else 1) = αstar.1.val ∧
          ∀ i, lam i % 2 = (αstar.2 i).val)).image (fun lam i => lam i / 2)
      set P_next : (Fin (d + 1) → ℕ) → ℤ := fun μ => P_j (fun i => 2 * μ i + (αstar.2 i).val)
      set sgn_next : (Fin (d + 1) → ℕ) → ℤ := sgn_slice αstar
      have hcard_next : S_next.card ≤ ∏ i : Fin (d + 1), (P.L i + 1) :=
        le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hcard_j)
      have hμ_next : ∀ μ ∈ S_next, ∀ i, μ i ≤ P.L i / 2 ^ (j + 1) := by
        intro μ hμ i
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        have hlam_S := (Finset.mem_filter.mp hlam_f).1
        have h1 : lam i / 2 ≤ (P.L i / 2 ^ j) / 2 := Nat.div_le_div_right (hμ_j lam hlam_S i)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ] at h1
      have hμ0_next_mem : (fun i => μ0 i / 2) ∈ S_next := by
        refine Finset.mem_image.mpr ⟨μ0, Finset.mem_filter.mpr ⟨hμ0_mem, rfl, fun _ => rfl⟩, rfl⟩
      have hμ0_next_ne : P_next (fun i => μ0 i / 2) ≠ 0 := by
        dsimp only [P_next]
        have hrec : (fun i => 2 * (μ0 i / 2) + (αstar.2 i).val) = μ0 := by
          funext i; exact Nat.div_add_mod (μ0 i) 2
        rw [hrec]; exact hμ0_ne
      have hP_next : ∀ μ ∈ S_next, |P_next μ| ≤ (2 * (∏ i : Fin (d + 1), (P.L i + 1)) * P.M_sieg : ℤ) := by
        intro μ hμ
        obtain ⟨lam, hlam_f, rfl⟩ := Finset.mem_image.mp hμ
        obtain ⟨hlam_S, -, hlam_mod⟩ := Finset.mem_filter.mp hlam_f
        dsimp only [P_next]
        have hrec : (fun i => 2 * (lam i / 2) + (αstar.2 i).val) = lam := by
          funext i; rw [← hlam_mod i]; exact Nat.div_add_mod (lam i) 2
        rw [hrec]; exact hP_j lam hlam_S

      have hΔ3_le : P.Δ3_step j ≤ T_in R - P.Δ2_step j := by
        dsimp only [T_in, drop_j] at hdrop_le ⊢; omega
      have hTrem_succ : T_in R - P.Δ2_step j - P.Δ3_step j = T_rem (j + 1) := by
        dsimp only [T_in, T_rem]; conv_rhs => rw [Finset.sum_range_succ]
        dsimp only [drop_j]; omega
      have hV_p3 : P.h0 * P.Δ3_step j + 2 * r_bd + 4 ≤ V := by
        have h1 := lt_of_le_of_lt (hV3 j hj_lt) hgt
        have h2 : 2 * (P.h0 * P.Δ3_step j) + 2 * r_bd + 4 < V := (Nat.cast_lt (α := ℝ)).mp h1
        omega
      have hzero_next := signed_phase3_reset_step hp5
        (h := P.h0) (Δ := P.Δ3_step j) (T := T_in R - P.Δ2_step j) (V := V)
        (by have := P.hh0_ge16; omega) (P.hΔ3_ge1 j) hΔ3_le hndvd hbd_ne hdvd hV_p3
        (fun i => μ0 i / 2) (fun μ _ => hsgn_sl_valid αstar μ) (hsgn_sl_valid αstar _)
        (fun μ hμ => hcoset_sl αstar μ _ hμ hμ0_next_mem)
        (hzero_sl αstar)
        (fun m' hm' τ hτ => by
          have hτ_T0 : ∑ r : Fin d, τ r ≤ P.T0 := by
            rw [hTrem_succ] at hτ; dsimp only [T_rem] at hτ; omega
          have hm'_le : (m' : ℝ) ≤ (P.h0 : ℝ) := by exact_mod_cast hm'.le
          have hw := slice_weighted_sum_le_exp hprime hu hv (by linarith only [P.hU_ge10])
            hL_eq P.hL_le_cap h2BL_pos hArch0 hcard_next hμ_next hP_next hτ_T0 (Nat.cast_nonneg m')
          have hexp_mono : Real.exp (P.A0 + (m' : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) ≤
              Real.exp (P.A0 + (P.h0 : ℝ) * (((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1))) :=
            Real.exp_le_exp.mpr (by
              have hnn : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * P.U / (2 : ℝ) ^ (j + 1) := by
                have := P.hU_ge10; positivity
              nlinarith only [hm'_le, hnn])
          exact lt_of_le_of_lt
            (le_trans (abs_psiSigned_le_weighted_sum (fun μ _ => hsgn_sl_valid αstar μ) m' τ)
              (le_trans hw hexp_mono))
            (hPhase3 j hj_lt))
      rw [hTrem_succ] at hzero_next
      exact ⟨S_next, P_next, sgn_next, hcard_next, hμ_next, ⟨_, hμ0_next_mem, hμ0_next_ne⟩,
        hP_next, fun μ _ => hsgn_sl_valid αstar μ, fun μ₁ h1 μ₂ h2 => hcoset_sl αstar μ₁ μ₂ h1 h2, hzero_next⟩

  obtain ⟨S_K, P_K, sgn_K, -, hμ_K, ⟨μ_end, hμ_end_mem, hμ_end_ne⟩, -, -, -, hzero_K⟩ := hInd P.K le_rfl
  have hall0 : ∀ μ ∈ S_K, μ = 0 := fun μ hμ => by
    funext i
    have h1 := hμ_K μ hμ i
    rw [P.hL_div_2K i] at h1
    exact Nat.eq_zero_of_le_zero h1
  have hSK_eq : S_K = {0} := by
    ext μ; simp only [Finset.mem_singleton]
    exact ⟨hall0 μ, fun h => h ▸ (hall0 μ_end hμ_end_mem ▸ hμ_end_mem)⟩
  have hz0 := hzero_K 0 (by have := P.hh0_ge16; omega) 0 (by simp)
  rw [hSK_eq] at hz0
  dsimp only [PsiSigned] at hz0
  simp only [Finset.sum_singleton, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hz0
  exact hμ_end_ne (hall0 μ_end hμ_end_mem ▸ hz0)

theorem linear_padic_n_log_baker {n : ℕ} (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {q : Fin n → ℕ} (hinj : Function.Injective q) (hprime : ∀ i, (q i).Prime)
    (hndvd : ∀ i, ¬ p ∣ q i)
    {u v : Fin n → ℕ} {B : ℕ} (hB : 2 ≤ B)
    (hu : ∀ i, u i ≤ B) (hv : ∀ i, v i ≤ B)
    (hne : (∏ i : Fin n, q i ^ (u i)) ≠ ∏ i : Fin n, q i ^ (v i)) :
    (padicValInt p ((∏ i : Fin n, (q i : ℤ) ^ (u i)) - ∏ i : Fin n, (q i : ℤ) ^ (v i)) : ℝ) ≤
      linearPadicBakerExpr p q B := by
  cases n with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    have hex_ne : ∃ i : Fin (d + 1), u i ≠ v i := by
      by_contra hall; push Not at hall
      exact hne (Finset.prod_congr rfl fun i _ => by rw [hall i])
    obtain ⟨i0, hi0⟩ := hex_ne
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i0 (Fin.last d)
    have hprod_u : (∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (u (σ i))) =
        ∏ i : Fin (d + 1), (q i : ℤ) ^ (u i) :=
      Equiv.prod_comp σ (fun i => (q i : ℤ) ^ (u i))
    have hprod_v : (∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (v (σ i))) =
        ∏ i : Fin (d + 1), (q i : ℤ) ^ (v i) :=
      Equiv.prod_comp σ (fun i => (q i : ℤ) ^ (v i))
    have hexpr_eq : linearPadicBakerExpr p (q ∘ σ) B = linearPadicBakerExpr p q B := by
      dsimp only [linearPadicBakerExpr, linearPadicWStar, linearPadicW1]
      have hOm : (∏ i : Fin (d + 1), Real.log ((q (σ i) : ℕ) : ℝ)) =
          ∏ i : Fin (d + 1), Real.log ((q i : ℕ) : ℝ) :=
        Equiv.prod_comp σ (fun i => Real.log ((q i : ℕ) : ℝ))
      simp only [Function.comp_apply, hOm]
    have hlast_ne : u (σ (Fin.last d)) ≠ v (σ (Fin.last d)) := by
      dsimp only [σ]; rw [Equiv.swap_apply_right]; exact hi0
    have hcore : (padicValInt p ((∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (u (σ i))) -
          ∏ i : Fin (d + 1), (q (σ i) : ℤ) ^ (v (σ i))) : ℝ) ≤
        linearPadicBakerExpr p (q ∘ σ) B := by
      exact linear_padic_baker_core_p5 hd hp hp5 hB
          (hinj.comp σ.injective) (fun i => hprime (σ i)) (fun i => hndvd (σ i))
          (fun i => hu (σ i)) (fun i => hv (σ i)) hlast_ne
    rw [hexpr_eq, hprod_u, hprod_v] at hcore
    exact hcore

end AbcResearch
end

theorem OMA.solution : OMA.R_mo_303516_R3_H2_R1.H2 := by
  intro n hn p hp h q hi hq hd u v B hb hu hv he
  exact AbcResearch.linear_padic_n_log_baker hn hp h hi hq hd hb hu hv he
