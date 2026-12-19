import SunProof.Entry

/-! A ten-bit radix packs a row of a matrix product over the field
with three elements. Each ordinary integer digit is at most 4n. -/
namespace Sun303516.Checker
open Finset

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f 0 + 1024 * pack (fun j => f (j+1)) n

def digit (t j : ℕ) := (t / 1024^j) % 1024
def inverseCell (t j : ℕ) := digit t j % 3

def rightInv (n : ℕ) (I : ℕ → ℕ) : Prop :=
  ∀ k : Fin n, pack (inverseCell (I k)) n = I k

def packedMul (n : ℕ) (a I : ℕ → ℕ) := sumN (fun k => a k%3 * I k) n

def inverseOK (n : ℕ) (a I : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j : Fin n, inverseCell (packedMul n a I) j = if i = j.val then 1 else 0

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

theorem pack_digit {f : ℕ → ℕ} {n j : ℕ} (hf : ∀ j, f j < 1024) (hj : j < n) :
    digit (pack f n) j = f j := by
  induction j generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_zero,Nat.div_one,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,pack,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (f:=fun k => f (k+1)) (fun _ => hf _) (by omega)

theorem pack_mul {m : ℕ} (a : Fin m → ℕ) (b : Fin m → ℕ → ℕ) (n : ℕ) :
    (∑ k, a k * pack (b k) n) = pack (fun j => ∑ k, a k * b k j) n := by
  induction n generalizing b with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,mul_add,sum_add_distrib]
    rw [← ih (fun k j => b k (j+1)),mul_sum]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    exact Nat.mul_left_comm _ _ _

variable {n i : ℕ} {a I : ℕ → ℕ}

theorem inverse_entry (hn : n ≤ 200) (hi : rightInv n I) (hok : inverseOK n a I i)
    (j : Fin n) :
    (∑ k : Fin n, a k%3 * inverseCell (I k) j) % 3 = if i = j.val then 1 else 0 := by
  let f := fun j : ℕ => ∑ k : Fin n, a k%3 * inverseCell (I k) j
  have h1 (j : ℕ) : f j < 1024 := by
    have h2 : f j ≤ ∑ _ : Fin n, 4 := by
      refine sum_le_sum fun k _ => ?_
      have hr : inverseCell (I k) j < 3 := Nat.mod_lt _ (by decide)
      exact (Nat.mul_le_mul (by omega : a k%3 ≤ 2) (by omega : inverseCell (I k) j ≤ 2)).trans (by decide)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h2
    omega
  have h3 : packedMul n a I = pack f n := by
    rw [packedMul,sumN_eq]
    apply Eq.trans _ (pack_mul (fun k : Fin n => a k%3) (fun k => inverseCell (I k)) n)
    exact sum_congr rfl fun k _ => by rw [hi k]
  have ht := hok j
  rw [inverseCell,h3,pack_digit h1 j.isLt] at ht
  exact ht

end Sun303516.Checker
