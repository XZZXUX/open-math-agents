import SunProof.Packed
import Mathlib.Data.ZMod.Basic

/-! Certificate checker. Matrix entries are stored with a common offset
divisible by three. A right inverse modulo three proves nonsingularity
over the integers; the large congruences are checked without division. -/
namespace Sun303516.Checker
open Finset Matrix Sun303516.Dyadic

variable {P : Param} {n K : ℕ}
variable {vec : ℕ → Entry P} {I : ℕ → ℕ} {A : ℕ → ℕ → ℕ}

def shifted (n K : ℕ) (A : ℕ → ℕ → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (A i j:ℤ) - (K:ℤ)

def inverseMat (n : ℕ) (I : ℕ → ℕ) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  Matrix.of fun i j => (inverseCell (I i) j : ZMod 3)

theorem inverse_correct (hn : n ≤ 200) (hk : 3 ∣ K) (hi : rightInv n I)
    (hok : ∀ i : Fin n, inverseOK n (A i) I i) :
    (Int.castRingHom (ZMod 3)).mapMatrix (shifted n K A) * inverseMat n I = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he := inverse_entry hn hi (hok i) j
  have hv := congrArg (fun r : ℕ => (r:ZMod 3)) he
  simp only [ZMod.natCast_mod,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hv
  have hz : (K:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hk
  calc
    _ = ∑ k : Fin n, (A i k:ZMod 3) * (inverseCell (I k) j:ZMod 3) := by
      refine sum_congr rfl fun k _ => ?_
      change (((A i k:ℤ) - K:ℤ):ZMod 3) * _ = _
      rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,hz,sub_zero]
      rfl
    _ = _ := by simpa only [Fin.val_inj] using hv

theorem det_nonzero (hn : n ≤ 200) (hk : 3 ∣ K) (hi : rightInv n I)
    (hok : ∀ i : Fin n, inverseOK n (A i) I i) :
    (shifted n K A).det ≠ 0 := by
  intro he
  have ht := congrArg Matrix.det (inverse_correct hn hk hi hok)
  rw [Matrix.det_mul,← RingHom.map_det,he,map_zero,zero_mul,Matrix.det_one] at ht
  exact zero_ne_one ht

def rowOK (n K : ℕ) (vec : ℕ → Entry P) (a : ℕ → ℕ) : Prop :=
  sumN (fun i => a i * (vec i).value) n % 2^P.b =
    (K * sumN (fun i => (vec i).value) n) % 2^P.b

def sizeOK (n K : ℕ) (a : ℕ → ℕ) := ∀ i : Fin n, a i ≤ 2*K

theorem size_le (h : ∀ i : Fin n, sizeOK n K (A i)) (i j : Fin n) :
    (shifted n K A i j).natAbs ≤ K := by
  have he := h i j
  change ((A i j:ℤ)-K).natAbs ≤ K
  omega

theorem sum_int {ι : Type*} (s : Finset ι) {m : ℤ} {f g : ι → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem rows_ok (hp : Dyadic.Valid P) (ho : ∀ i : Fin n, Odd (vec i).prime)
    (h : ∀ i : Fin n, rowOK n K vec (A i)) (i : Fin n) :
    ((2^P.b:ℕ):ℤ) ∣ (shifted n K A *ᵥ (fun j => (Q (P.k+P.n) (vec j).prime:ℤ))) i := by
  have h1 := h i
  rw [rowOK,sumN_eq,sumN_eq] at h1
  have h2 : (∑ j : Fin n, A i j * (vec j).value) ≡
      K * (∑ j : Fin n, (vec j).value) [MOD 2^P.b] := h1
  have h3 := Int.natCast_modEq_iff.mpr h2
  simp only [Nat.cast_sum,Nat.cast_mul] at h3
  have he : ((2^P.b:ℕ):ℤ) ∣ ∑ j : Fin n, shifted n K A i j * (vec j).value := by
    have hh := Int.modEq_iff_dvd.mp h3.symm
    simp only [shifted,Matrix.of_apply,sub_mul,sum_sub_distrib,← mul_sum]
    exact hh
  have he' : (∑ j : Fin n, shifted n K A i j * (Q (P.k+P.n) (vec j).prime:ℤ)) ≡
      ∑ j : Fin n, shifted n K A i j * (vec j).value [ZMOD ((2^P.b:ℕ):ℤ)] :=
    sum_int _ fun j _ => ((vec j).spec hp (ho j)).mul_left _
  exact he'.dvd_iff.mpr he

end Sun303516.Checker
