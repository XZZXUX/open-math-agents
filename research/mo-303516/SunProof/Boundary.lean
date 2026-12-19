import SunProof.Result

namespace Sun303516

/-- The bound 6 is sharp. On even inputs, the totient is at most half. -/
theorem even_half (n : ℕ) (he : 2 ∣ n) : 2 * n.totient ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    obtain ⟨t,rfl⟩ := he
    rcases Nat.even_or_odd t with ht | ht
    · rw [Nat.totient_two_mul_of_even ht]
      exact Nat.mul_le_mul_left 2 (ih t (by omega) ht.two_dvd)
    · rw [Nat.totient_two_mul_of_odd ht]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le t)

/-- The only positive inputs without a witness are 1, 2, 4 and 6. -/
theorem classification (m : ℕ) (hm : 0 < m) :
    (∃ n : ℕ, 0 < n ∧ (m+n) ∣ Nat.totient m * Nat.totient n) ↔
      m = 3 ∨ m = 5 ∨ 6 < m := by
  constructor
  · rintro ⟨n, hn, hd⟩
    by_contra h
    have hp := Nat.totient_pos.mpr hn
    have hb := Nat.totient_le n
    by_cases hu : m ≤ 2
    · have hf : m.totient = 1 := by interval_cases m <;> decide
      rw [hf,one_mul] at hd
      have := Nat.le_of_dvd hp hd
      omega
    have h46 : m = 4 ∨ m = 6 := by omega
    have hf : m.totient = 2 := by rcases h46 with rfl|rfl <;> decide
    rw [hf] at hd
    obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < (m+n)*k by omega)
    have hk1 : k = 1 := by
      by_contra hne
      have := Nat.mul_le_mul_left (m+n) (show 2 ≤ k by omega)
      omega
    rw [hk1,mul_one] at hk
    have := even_half n (by omega)
    omega
  · rintro (rfl|rfl|h)
    · exact ⟨5,by decide +kernel⟩
    · exact ⟨3,by decide +kernel⟩
    · exact main m h

end Sun303516
#print axioms Sun303516.classification
