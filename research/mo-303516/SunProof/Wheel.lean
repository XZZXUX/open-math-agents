import SunProof.Tail

/-! An elementary sieve by 2, 3, 5. The eight admissible residues mod 30
have distinct integer parts after multiplication by 4/15. -/
noncomputable section
namespace Sun303516.Height
open Finset Real Analytic

theorem wheel_test : ∀ a b : Fin 30,
    a.val % 2 ≠ 0 → a.val % 3 ≠ 0 → a.val % 5 ≠ 0 →
    b.val % 2 ≠ 0 → b.val % 3 ≠ 0 → b.val % 5 ≠ 0 →
    4*a.val/15 = 4*b.val/15 → a = b := by decide +kernel

theorem residues {p : ℕ} (hp : p.Prime) (h : 5 < p) :
    (p%30)%2 ≠ 0 ∧ (p%30)%3 ≠ 0 ∧ (p%30)%5 ≠ 0 := by
  have hnd (d : ℕ) (hd : 1 < d) (he : d ≤ 5) (hd' : d ∣ 30) : (p%30)%d ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ hd']
    intro hh
    have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hh)
    omega
  exact ⟨hnd 2 (by decide) (by decide) (by decide),
    hnd 3 (by decide) (by decide) (by decide),hnd 5 (by decide) (by decide) (by decide)⟩

def code (p : ℕ) := if p ≤ 5 then p else 6+4*p/15

theorem code_formula (p : ℕ) : 4*p/15 = 4*(p%30)/15 + 8*(p/30) := by
  have he : 4*p = 4*(p%30) + 15*(8*(p/30)) := by omega
  rw [he,Nat.add_mul_div_left _ _ (by decide : 0 < 15)]

theorem code_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : code p = code q) : p = q := by
  unfold code at he
  split_ifs at he with h k k <;> try omega
  obtain ⟨hp2,hp3,hp5⟩ := residues hp (by omega)
  obtain ⟨hq2,hq3,hq5⟩ := residues hq (by omega)
  have hr : 4*(p%30)/15 = 4*(q%30)/15 := by
    have hm := congrArg (fun n : ℕ => n%8) (Nat.add_left_cancel he)
    rw [code_formula p,code_formula q,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : 4*(p%30)/15 < 8),Nat.mod_eq_of_lt (by omega : 4*(q%30)/15 < 8)] at hm
    exact hm
  have hq' := wheel_test ⟨p%30,by omega⟩ ⟨q%30,by omega⟩ hp2 hp3 hp5 hq2 hq3 hq5 hr
  have hr' : p%30 = q%30 := congrArg Fin.val hq'
  omega

theorem primes_bound (N : ℕ) :
    ((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)/15+7 := by
  have h : (Nat.primesLE N).card ≤ (range (7+4*N/15)).card := by
    refine card_le_card_of_injOn code ?_ ?_
    · intro p hp
      have := (Nat.mem_primesLE.mp hp).1
      apply mem_range.mpr
      unfold code
      split_ifs <;> omega
    · intro p hp q hq he
      exact code_inj (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2 he
  rw [card_range] at h
  have he : 15*(Nat.primesLE N).card ≤ 4*N+105 := by omega
  have hr : 15*((Nat.primesLE N).card:ℝ) ≤ 4*(N:ℝ)+105 := by exact_mod_cast he
  linarith

end Sun303516.Height
