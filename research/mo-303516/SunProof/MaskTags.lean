import SunProof.MaskCore
import SunProof.Tail

/-! Small primes and the condition that no member divides another minus one. -/
namespace Sun303516.Mask
open Finset Analytic

def idx (i : ℕ) := match i with
  | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11
  | 4 => 13 | 5 => 17 | 6 => 19 | _ => 23

def mask (S : Finset ℕ) := encode (fun p => decide (p ∈ S))

theorem enc_bound (f : ℕ → Bool) : encode f < 256 := by
  have h (p a : ℕ) : (if f p then a else 0) ≤ a := by split <;> omega
  unfold encode
  have := h 3 1
  have := h 5 2
  have := h 7 4
  have := h 11 8
  have := h 13 16
  have := h 17 32
  have := h 19 64
  have := h 23 128
  omega

theorem bit_table : ∀ a b c d e f g h : Bool, ∀ i : Fin 8,
  Nat.testBit ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+
    (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0)+
    (if g then 64 else 0)+(if h then 128 else 0)) i.val =
    match i.val with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h := by
  decide +kernel

theorem enc_bit (f : ℕ → Bool) {i : ℕ} (hi : i < 8) :
    (encode f).testBit i = f (idx i) := by
  have h := bit_table (f 3) (f 5) (f 7) (f 11) (f 13) (f 17) (f 19) (f 23) ⟨i,hi⟩
  interval_cases i <;> exact h

theorem small_odd : ∀ p : Fin 24, p.val.Prime → p.val ≠ 2 → ∃ i : Fin 8, idx i = p.val := by
  decide +kernel

variable {S : Finset ℕ} {p q : ℕ}

theorem mark_small (h : CyclicSet S) (hp : p ∈ S) (hp' : p ≤ 23) :
    mask S &&& flag p ≠ 0 := by
  have hp2 : p ≠ 2 := fun he => h.odd (he ▸ hp)
  obtain ⟨i,hi⟩ := small_odd ⟨p,by omega⟩ (h.primes p hp) hp2
  intro he
  have hh := congrArg (fun n => Nat.testBit n i.val) he
  simp only [Nat.testBit_and, mask,flag,enc_bit _ i.isLt,hi,hp,decide_true,beq_self_eq_true,
    Bool.true_and] at hh
  have hz : (0:ℕ).testBit i.val = false := Nat.testBit_lt_two_pow (by positivity)
  simp_all

theorem no_clash (h : CyclicSet S) (hq : q ∈ S) : mask S &&& tag q = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_lt_two_pow (x:=0) (by positivity)]
  by_cases hi : i < 8
  · rw [mask,tag,enc_bit _ hi,enc_bit _ hi]
    by_cases he : idx i ∈ S
    · have hh : (q-1) % idx i ≠ 0 :=
        fun hm => h.avoids _ he q hq (Nat.dvd_of_mod_eq_zero hm)
      simp [he,hh]
    · simp [he]
  · have hl : mask S < 2^i := (enc_bound _).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow hl,Bool.false_and]

theorem tax_prime (hp : p.Prime) (hp' : 23 < p) : tax p = fee p := by
  have h2 : p%2 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
    omega
  have h3 : p%3 ≠ 0 := fun he => by
    have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)
    omega
  have hc : p.Coprime (if p ≤ 256 then low else high) := by
    split_ifs with h
    · exact (hp.coprime_factorial_of_lt hp').of_dvd_right low_dvd
    · exact (hp.coprime_factorial_of_lt (lt_of_not_ge h)).of_dvd_right high_dvd
  rw [tax,if_pos hp',if_neg h2,if_neg h3,if_pos hc.gcd_eq_one]

end Sun303516.Mask
