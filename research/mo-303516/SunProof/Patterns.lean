import SunProof.Window
import SunProof.SquareFinal
import Mathlib.FieldTheory.Finite.Basic

/-!
Finite local tests. A row is an initial segment of the squarefree parts.
All the discarded states have to fail an actual congruence in a prime field.
-/
namespace Sun303516.Sieve
open Nat

def row (s : ℕ → ℕ) (n : ℕ) := (List.range n).map s

@[simp] theorem row_len (s : ℕ → ℕ) (n : ℕ) : (row s n).length = n := by
  simp [row]

theorem row_step (s : ℕ → ℕ) (n : ℕ) : row s (n+1) = row s n ++ [s n] := by
  simp [row,List.range_succ]

theorem row_get (s : ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    (row s n)[i]?.getD 0 = s i := by
  rw [row,List.getElem?_map,List.getElem?_range hi]; rfl

structure Parts (B w J x y : ℕ) (s : ℕ → ℕ) : Prop where
  chain : Chain B w J x y
  size : J < w
  fact : ∀ i ≤ J, Squarefree (s i) ∧ ∃ z : ℕ, z^2*s i = x+y/2^i

variable {B w J x y p t i j k n : ℕ} {s : ℕ → ℕ}

theorem split (h : Chain B w J x y) (hj : J < w) : ∃ s, Parts B w J x y s := by
  choose s z hz using fun i : ℕ => Nat.sq_mul_squarefree (x+y/2^i)
  exact ⟨s,h,hj,fun i _ => ⟨(hz i).2,z i,(hz i).1⟩⟩

theorem Parts.dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^i ∣ y :=
  dvd_trans (Nat.pow_dvd_pow 2 (le_trans hi h.size.le)) h.chain.high

theorem Parts.val_dvd (h : Parts B w J x y s) (hi : i ≤ J) : 2^(w-i) ∣ y/2^i := by
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2^i by positivity)
  rw [← pow_add, Nat.add_sub_of_le (le_trans hi h.size.le), Nat.mul_div_cancel' (h.dvd hi)]
  exact h.chain.high

theorem Parts.odd (h : Parts B w J x y s) (hi : i ≤ J) : Odd (x+y/2^i) := by
  have hj := h.size
  exact h.chain.odd.add_even (even_iff_two_dvd.mpr ((dvd_pow_self 2
    (by omega : w-i ≠ 0)).trans (h.val_dvd hi)))

theorem Parts.divisor (h : Parts B w J x y s) (hi : i ≤ J) : s i ∣ x+y/2^i := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  rw [← hz]; exact dvd_mul_left _ _

theorem Parts.eqn (h : Parts B w J x y s) (hi : i ≤ J) :
    2^i*(x+y/2^i) = 2^i*x+y := by rw [Nat.mul_add,Nat.mul_div_cancel' (h.dvd hi)]

theorem Parts.residue (h : Parts B w J x y s) (hi : i ≤ J) :
    s i ≡ x [MOD 2^min 3 (w-i)] := by
  obtain ⟨z,hz⟩ := (h.fact i hi).2
  have ho := h.odd hi
  rw [← hz] at ho
  have hodd : Odd z := ho.of_dvd_nat ((dvd_pow_self z (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _))
  have hs : z^2 ≡ 1 [MOD 8] := by
    have h₁ := Nat.odd_iff.mp hodd
    change z^2 % 8 = 1
    rw [pow_two,Nat.mul_mod]
    rcases (show z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 by omega) with e|e|e|e <;> rw [e]
  have ht := (hs.mul_right (s i)).of_dvd
    (show 2^min 3 (w-i) ∣ 8 from Nat.pow_dvd_pow 2 (min_le_left ..))
  rw [one_mul,hz] at ht
  apply ht.symm.trans
  have hd := (Nat.pow_dvd_pow 2 (min_le_right 3 (w-i))).trans (h.val_dvd hi)
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right x (y/2^i))).mpr
    (by rwa [Nat.add_sub_cancel_left]) |>.symm

def phase (p t i : ℕ) : ℕ := if t = p then 1 else (2^i + t) % p

def atPrime (B p t c i a : ℕ) : Bool :=
  let v := phase p t i
  if v = 0 then decide (p ≤ B*2^i)
  else ((2^i*a*v % p)^(p/2))%p == c

def testSign (B p t c : ℕ) (r : List ℕ) : Bool :=
  (List.range r.length).all fun i => atPrime B p t c i (r[i]?.getD 0)

def testParam (B p t : ℕ) (r : List ℕ) : Bool :=
  testSign B p t 1 r || testSign B p t (p-1) r

def forced (B p j : ℕ) (r : List ℕ) : Bool :=
  testParam B p ((p-2^j%p)%p) r

def localOK (B p : ℕ) (r : List ℕ) : Bool :=
  (List.range (p+1)).any (fun t => testParam B p t r)

private theorem digit_good (h : Parts B w J x y s) (hi : i ≤ J) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    atPrime B p t (a^(p/2)).val i (s i) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hk : 2*(p/2) = p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega
  rw [← h.eqn hi,Nat.cast_mul] at he
  unfold atPrime
  dsimp only
  split
  next hz =>
    rw [hz,Nat.cast_zero,zero_mul] at he
    have h2 : (↑((2:ℕ)^i) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hn (((Nat.dvd_prime prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp he).resolve_left h2)
    exact decide_eq_true (h.chain.bounds i hi p hp hd)
  next hv =>
    have hv' : (↑(phase p t i) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      have hl : phase p t i < p := by
        unfold phase
        split
        · exact hp.one_lt
        · exact Nat.mod_lt _ hp.pos
      exact fun hd => hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd)
    obtain ⟨z,hz⟩ := (h.fact i hi).2
    rw [← hz,Nat.cast_mul,Nat.cast_pow z] at he
    have hz' : (z : ZMod p) ≠ 0 := by
      intro heq
      apply mul_ne_zero hv' ha
      rw [← he,heq]; ring
    have key : (↑(2^i*s i*phase p t i % p) : ZMod p) * (↑z)^2 =
        (↑(phase p t i))^2 * a := by
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul]
      calc
        _ = (↑(phase p t i)) * ((↑((2:ℕ)^i)) * ((↑z)^2 * (↑(s i))) : ZMod p) := by ring
        _ = _ := by rw [he]; ring
    have hpow := congrArg (fun u : ZMod p => u^(p/2)) key
    rw [mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hz',mul_one,
      mul_pow,← pow_mul,hk,ZMod.pow_card_sub_one_eq_one hv',one_mul] at hpow
    rw [beq_iff_eq,← ZMod.val_natCast p,Nat.cast_pow, hpow]

private theorem param_good (h : Parts B w J x y s) (hk : k ≤ J+1) (hp : p.Prime)
    (hn : p ≠ 2) (a : ZMod p) (ha : a ≠ 0)
    (he : ∀ i : ℕ, (↑(2^i*x + y) : ZMod p) = (phase p t i : ZMod p) * a) :
    testParam B p t (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have ht : testSign B p t (a^(p/2)).val (row s k) = true := by
    rw [testSign,List.all_eq_true]
    intro i hi
    rw [List.mem_range,row_len] at hi
    rw [row_get s hi]
    exact digit_good h (by omega) hp hn a ha (he i)
  have hs : (a^(p/2))^2 = 1 := by
    rw [← pow_mul,show p/2*2 = p-1 by have := Nat.odd_iff.mp (hp.odd_of_ne_two hn); omega]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hv : (a^(p/2)).val = 1 ∨ (a^(p/2)).val = p-1 := by
    rcases sq_eq_one_iff.mp hs with e|e
    · exact .inl (by rw [e,ZMod.val_one])
    · right
      rw [e]
      cases p with
      | zero => exact False.elim (hp.ne_zero rfl)
      | succ p => exact ZMod.val_neg_one p
  rw [testParam,Bool.or_eq_true]
  rcases hv with hv|hv
  · left; rwa [hv] at ht
  · right; rwa [hv] at ht

theorem Parts.local_test (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) : localOK B p (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  rw [localOK,List.any_eq_true]
  by_cases hx : (x : ZMod p) = 0
  · have hy : (y : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      intro hd
      exact hp.not_dvd_one (h.chain.cop.gcd_eq_one ▸
        Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx) hd)
    refine ⟨p,List.mem_range.mpr (Nat.lt_succ_self _),param_good h hk hp hn y hy ?_⟩
    intro i
    simp [phase,hx]
  · let t := ((y : ZMod p) / x).val
    have ht : t < p := ZMod.val_lt _
    refine ⟨t,List.mem_range.mpr (by omega),param_good h hk hp hn x hx ?_⟩
    intro i
    unfold phase
    rw [if_neg ht.ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
      show (t : ZMod p) = (y : ZMod p)/x from ZMod.natCast_zmod_val _,
      add_mul,div_mul_cancel₀ _ hx]

theorem Parts.forced (h : Parts B w J x y s) (hk : k ≤ J+1)
    (hp : p.Prime) (hn : p ≠ 2) (hj : j ≤ J) (hd : p ∣ x+y/2^j) :
    Sieve.forced B p j (row s k) = true := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have he : (↑((2:ℕ)^j) : ZMod p) * (↑x) + ↑y = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, ← h.eqn hj, ZMod.natCast_eq_zero_iff]
    exact dvd_mul_of_dvd_right hd _
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx'
    rw [hx',mul_zero,zero_add] at he
    have ht := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp hx')
      ((ZMod.natCast_eq_zero_iff _ _).mp he)
    rw [h.chain.cop.gcd_eq_one] at ht
    exact hp.not_dvd_one ht
  apply param_good h hk hp hn x hx
  intro i
  unfold phase
  rw [if_neg (Nat.mod_lt _ hp.pos).ne,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,
      ZMod.natCast_mod,Nat.cast_sub (Nat.mod_lt _ hp.pos).le,ZMod.natCast_self,
      ZMod.natCast_mod,Nat.cast_mul,add_mul]
  have hy : (y : ZMod p) = -((↑((2:ℕ)^j) : ZMod p)* ↑x) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact he)
  rw [hy,zero_sub,neg_mul]

end Sun303516.Sieve
#print axioms Sun303516.Sieve.Parts.local_test
#print axioms Sun303516.Sieve.Parts.forced
