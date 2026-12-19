import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Constants for the finite cyclic-set bound. Histogram entries use
48 bits, and small prime patterns are encoded in eight bits. -/
namespace Sun303516.Mask

def encode (f : ℕ → Bool) : ℕ :=
  (if f 3 then 1 else 0) + (if f 5 then 2 else 0) +
  (if f 7 then 4 else 0) + (if f 11 then 8 else 0) +
  (if f 13 then 16 else 0) + (if f 17 then 32 else 0) +
  (if f 19 then 64 else 0) + (if f 23 then 128 else 0)

def tag (q : ℕ) := encode fun p => ((q-1)%p == 0)
def flag (q : ℕ) := encode fun p => (p == q)

def size : ℕ := 262144
def scale : ℕ := 67108864
def radix : ℕ := 281474976710656

def fee (q : ℕ) := if q = 3 then 30000000 else scale/(q-1)-256

def low : ℕ := 223092870
def high : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

theorem low_dvd : low ∣ Nat.factorial 23 := by decide +kernel
theorem high_dvd : high ∣ Nat.factorial 256 := by decide +kernel

def tax (q : ℕ) :=
  if 23 < q then
    if q%2 = 0 then 0 else if q%3 = 0 then 0 else
    if Nat.gcd q (if q ≤ 256 then low else high) = 1 then fee q else 0
  else 0

def leaf (q : ℕ) := if tax q = 0 then 0 else tax q <<< (48 * tag q)

def block : ℕ → ℕ → ℕ
  | 0, j => leaf j
  | i+1, j => block i j + block i (j+2^i)

def slot (H i : ℕ) := (H >>> (48*i)) % radix

def fastSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fastSum f n + f n

def small (m q : ℕ) := if m &&& flag q = 0 then 0 else
  if m &&& tag q = 0 then fee q else 0

def cost (H m : ℕ) := fastSum (small m) 24 +
    fastSum (fun i => if m &&& i = 0 then slot H i else 0) 256 + 36868*257

def Valid (H : ℕ) : Prop := ∀ m : Fin 256, 100*cost H m ≤ 138*scale

end Sun303516.Mask
