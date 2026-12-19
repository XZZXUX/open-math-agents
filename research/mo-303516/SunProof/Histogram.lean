import SunProof.MaskCore
import Mathlib.Tactic

/-! No carries occur in the packed sum. Each 48-bit slot is exactly the
sum of the fees in its residue class. -/
namespace Sun303516.Mask
open Finset

theorem block_sum (n j : ℕ) : block n j = ∑ i ∈ range (2^n), leaf (j+i) := by
  induction n generalizing j with
  | zero => simp [block]
  | succ n ih =>
    rw [block,pow_succ,mul_two,sum_range_add,ih,ih]
    simp only [Nat.add_assoc]

theorem leaf_eq (q : ℕ) : leaf q = tax q * radix^(tag q) := by
  rw [leaf,Nat.shiftLeft_eq,pow_mul,show 2^48 = radix by decide]
  split_ifs with h
  · rw [h,zero_mul]
  · rfl

theorem max_tax (q : ℕ) : tax q ≤ scale := by
  have hh := Nat.div_le_self scale (q-1)
  unfold tax fee
  have : 30000000 ≤ scale := by decide
  split_ifs <;> omega

theorem no_carry : ∑ i ∈ range size, tax i < radix := by
  have h := sum_le_sum (s:=range size) (fun i _ => max_tax i)
  rw [sum_const,card_range,smul_eq_mul] at h
  exact h.trans_lt (by decide : size*scale < radix)

theorem pack_term (i j : ℕ) :
    tax i * radix^(tag i) =
    (if tag i < j then tax i * radix^(tag i) else 0) +
    radix^j * ((if tag i = j then tax i else 0) +
      radix * (if j < tag i then tax i * radix^(tag i-j-1) else 0)) := by
  rcases lt_trichotomy (tag i) j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h,Nat.mul_comm]
  · rw [if_neg (not_lt.mpr h.le),if_neg h.ne',if_pos h,zero_add,zero_add]
    have he : j+(1+(tag i-j-1)) = tag i := by omega
    calc
      _ = tax i * radix^(j+(1+(tag i-j-1))) := by rw [he]
      _ = _ := by rw [pow_add,pow_add,pow_one]; ring

theorem lower_slots (j : ℕ) :
    (∑ i ∈ range size, if tag i < j then tax i * radix^(tag i) else 0) < radix^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [pow_succ']
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right no_carry
      (Nat.pow_pos (by decide : 0 < radix)))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    split_ifs with h
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.zero_le _

theorem slot_sum (j : ℕ) :
    slot (block 18 0) j = ∑ i ∈ range size, if tag i = j then tax i else 0 := by
  have hpos : 0 < radix := by decide
  have h0 : block 18 0 = ∑ i ∈ range size, tax i * radix^(tag i) := by
    rw [block_sum,show 2^18=size by decide]
    simp only [zero_add,leaf_eq]
  have he := sum_congr (s₁:=range size) rfl (fun i _ => pack_term i j)
  simp only [sum_add_distrib,← mul_sum] at he
  have hu : (∑ i ∈ range size, if tag i = j then tax i else 0) < radix := by
    apply lt_of_le_of_lt _ no_carry
    refine sum_le_sum fun i _ => ?_
    split_ifs <;> omega
  rw [slot,Nat.shiftRight_eq_div_pow,pow_mul,show 2^48 = radix by decide,h0,he,
    Nat.add_mul_div_left _ _ (Nat.pow_pos hpos),Nat.div_eq_of_lt (lower_slots j),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]

theorem fastSum_eq (f : ℕ → ℕ) (n : ℕ) : fastSum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [fastSum]
  | succ n ih => rw [fastSum,ih,sum_range_succ]

end Sun303516.Mask
