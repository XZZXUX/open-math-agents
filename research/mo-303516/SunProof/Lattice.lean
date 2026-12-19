import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-!
A certificate lemma for the 2-adic part of the proof of MO 303516.
The integer rows and their congruences are inputs, checked separately.
This module makes no assumption about an algorithm used to produce the rows.
-/
open Matrix Finset
open scoped Matrix BigOperators
namespace Sun303516

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def absHom : ℤ →* ℕ where
  toFun := Int.natAbs
  map_one' := rfl
  map_mul' := Int.natAbs_mul

theorem det_bound (A : Matrix ι ι ℤ) (f : ι → ℕ)
    (h : ∀ i j, (A i j).natAbs ≤ f i) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * ∏ i, f i := by
  rw [Matrix.det_apply']
  refine le_trans (Int.natAbs_sum_le _ _) ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ∏ i, f i := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
      change absHom (∏ i, A (σ i) i) ≤ _
      rw [map_prod, ← Equiv.prod_comp σ f]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => h _ _)
    _ = _ := by simp [Fintype.card_perm]

/-- One coordinate of the linear form is coprime to the modulus. -/
theorem kernel_det_dvd (A : Matrix ι ι ℤ) (z : ι → ℤ) (j : ι)
    (m : ℕ) (hc : m.Coprime (z j).natAbs)
    (h : ∀ i, (m:ℤ) ∣ (A *ᵥ z) i) : (m:ℤ) ∣ A.det := by
  have hi : (m:ℤ) ∣ (A.adjugate *ᵥ (A *ᵥ z)) j := by
    change (m:ℤ) ∣ ∑ i, A.adjugate j i * (A *ᵥ z) i
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (h i) _
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi
  have hb := Int.natAbs_dvd_natAbs.mpr hi
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hb
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  exact hc.dvd_of_dvd_mul_right hb

/-- No nonzero small vector can satisfy the tested congruence. -/
theorem short_kernel_exclusion (B : Matrix ι ι ℤ) (z : ι → ℤ) (j : ι)
    (m L E : ℕ) (hc : m.Coprime (z j).natAbs) (hdet : B.det ≠ 0)
    (hb : ∀ i, (m:ℤ) ∣ (B *ᵥ z) i)
    (hsize : ∀ i k, (B i k).natAbs ≤ L)
    (hbox : (Fintype.card ι).factorial * (E * L^(Fintype.card ι - 1)) < m)
    (v : ι → ℤ) (hv : (m:ℤ) ∣ v ⬝ᵥ z)
    (hsmall : ∀ i, (v i).natAbs ≤ E) : v = 0 := by
  have hzero : Bᵀ.cramer v = 0 := by
    funext i
    rw [Matrix.cramer_transpose_apply, Pi.zero_apply]
    have hrow : ∀ r, (m:ℤ) ∣ ((B.updateRow i v) *ᵥ z) r := by
      intro r
      change (m:ℤ) ∣ (B.updateRow i v) r ⬝ᵥ z
      by_cases hr : r=i
      · subst r
        rw [Matrix.updateRow_self]
        exact hv
      · rw [Matrix.updateRow_ne hr]
        exact hb r
    have hdvd := kernel_det_dvd _ z j m hc hrow
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
    rw [Int.natAbs_natCast]
    let f : ι → ℕ := fun r => if r=i then E else L
    have he : ∀ r k, ((B.updateRow i v) r k).natAbs ≤ f r := by
      intro r k
      by_cases hr : r=i
      · subst r
        rw [Matrix.updateRow_self]
        simpa [f] using hsmall k
      · rw [Matrix.updateRow_ne hr]
        simpa [f,hr] using hsize r k
    have hf : ∏ r, f r = E * L^(Fintype.card ι - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hh : (∏ r ∈ univ.erase i, f r) = ∏ _r ∈ univ.erase i, L := by
        apply Finset.prod_congr rfl
        intro r hr
        simp [f, (Finset.mem_erase.mp hr).1]
      rw [hh, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [f]
    exact lt_of_le_of_lt (det_bound _ f he) (by rw [hf]; exact hbox)
  have hh := Matrix.mulVec_cramer Bᵀ v
  rw [hzero, Matrix.mulVec_zero, Matrix.det_transpose] at hh
  funext i
  have hi := congrFun hh.symm i
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hdet


end Sun303516



/-!
A bridge between congruent smooth numbers and the short vector test.
The input is any function on odd positive integers taking products
to sums modulo m and depending only on the input modulo M.
No computation of p-adic logarithms is asserted by this file.
-/

namespace Sun303516
open Finset Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure LogMap (M m : ℕ) where
  f : ℕ → ℤ
  unit : f 1 ≡ 0 [ZMOD (m:ℤ)]
  mul : ∀ x y, Odd x → Odd y → f (x*y) ≡ f x + f y [ZMOD (m:ℤ)]
  compatible : ∀ x y, Odd x → Odd y → x ≡ y [MOD M] →
    f x ≡ f y [ZMOD (m:ℤ)]

variable {M m : ℕ}

theorem LogMap.powers (L : LogMap M m) (p : ℕ) (hp : Odd p) (a : ℕ) :
    L.f (p^a) ≡ (a:ℤ)*L.f p [ZMOD (m:ℤ)] := by
  induction a with
  | zero => simpa using L.unit
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (L.mul _ _ hp.pow hp).trans (ih.add (Int.ModEq.rfl))

omit [Fintype ι] in
theorem LogMap.products (L : LogMap M m) (p : ι → ℕ) (hp : ∀ i, Odd (p i))
    (a : ι → ℕ) (s : Finset ι) :
    Odd (∏ i ∈ s, p i ^ a i) ∧
    L.f (∏ i ∈ s, p i ^ a i) ≡ ∑ i ∈ s, (a i:ℤ)*L.f (p i) [ZMOD (m:ℤ)] := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact ⟨by simp, L.unit⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ho : Odd (p i ^ a i) := (hp i).pow
    exact ⟨ho.mul ih.1, (L.mul _ _ ho ih.1).trans
      ((L.powers _ (hp i) _).add ih.2)⟩

/-- All factorizations in the given box are separated modulo M. -/
theorem smooth_separation (L : LogMap M m) (p : ι → ℕ) (hp : ∀ i, Odd (p i))
    (B : Matrix ι ι ℤ) (j : ι) (K E : ℕ)
    (hc : m.Coprime (L.f (p j)).natAbs) (hdet : B.det ≠ 0)
    (hb : ∀ i, (m:ℤ) ∣ (B *ᵥ (L.f ∘ p)) i)
    (hsize : ∀ i k, (B i k).natAbs ≤ K)
    (hbox : (Fintype.card ι).factorial * (E * K^(Fintype.card ι - 1)) < m)
    (a b : ι → ℕ) (ha : ∀ i, a i ≤ E) (hd : ∀ i, b i ≤ E)
    (he : (∏ i, p i ^ a i) ≡ (∏ i, p i ^ b i) [MOD M]) :
    a = b := by
  obtain ⟨hoa, hla⟩ := L.products _ hp a univ
  obtain ⟨hob, hlb⟩ := L.products _ hp b univ
  have hlogs := hlb.symm.trans ((L.compatible _ _ hoa hob he).symm.trans hla)
  let x : ι → ℤ := fun i => (a i:ℤ)
  let y : ι → ℤ := fun i => (b i:ℤ)
  have hv : (m:ℤ) ∣ (x-y) ⬝ᵥ (L.f ∘ p) := by
    rw [sub_dotProduct]
    exact Int.modEq_iff_dvd.mp hlogs
  have hvb : ∀ i, ((x-y) i).natAbs ≤ E := by
    intro i
    change ((a i:ℤ) - (b i:ℤ)).natAbs ≤ E
    have := ha i
    have := hd i
    omega
  have hz := short_kernel_exclusion B (L.f ∘ p) j m K E hc hdet hb hsize
    hbox (x-y) hv hvb
  have heq := sub_eq_zero.mp hz
  funext i
  have hh : (a i:ℤ) = (b i:ℤ) := congrFun heq i
  exact_mod_cast hh


end Sun303516
