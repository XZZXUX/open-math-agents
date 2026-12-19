import SunProof.LowBase

/-! The range 4 ≤ m/φ(m) < 6 with at most seven odd prime divisors. -/
namespace Sun303516
open Nat Finset

theorem Obstruction.five_shift {m p : ℕ} (h : Obstruction m) (lo : m < 8*m.totient)
    (hm : 5 ∣ m) (hf : 5 ∣ m.totient) (hp : p.Prime) (ne : p ≠ 2)
    (hd : p ∣ m+4*m.totient) : p = 5 := by
  by_contra ne5
  have hc : Coprime 5 p := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (by
    intro h5
    rcases (Nat.dvd_prime hp).mp h5 with h|h <;> omega)
  have h5 : (5:ℕ).totient = 4 := by decide
  have lt := h.shifts 5 1 p hm hf (by decide) hp hc (coprime_one_right _)
    (coprime_one_right _) (by simpa [h5] using hd) (one_dvd _)
  simp only [h5,one_mul] at lt
  have := hp.two_le
  have hh := Nat.mul_le_mul_right (4*m.totient) (show 2 ≤ p-1 by omega)
  omega

variable {u v : ℕ}

theorem smoothA (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) {p : ℕ} (hp : p.Prime) (hd : p ∣ u+v) :
    p = 3 ∨ p = 5 := by
  have hh : p ∣ 2*u+(2*u).totient := by rw [hv, ← mul_add]; exact dvd_mul_of_dvd_right hd _
  have b := h.first hp hh
  rw [hv] at b
  have small : p-1 < 6 := by
    by_contra! hge
    have := Nat.mul_le_mul_right (2*v) hge
    omega
  have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  have := hp.two_le
  omega

theorem must_share_three (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (he : 2 ∣ v) (lt : u < 6*v)
    (lo : 4*v ≤ u) (h3 : 3 ∣ u) (few : u.primeFactors.card ≤ 7) : 3 ∣ v := by
  have hm := h.large
  have phi := Nat.totient_two_mul_of_odd ho
  by_contra hf
  obtain ⟨a,ha⟩ : ∃ a : ℕ, u+v = 5^a := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    rcases smoothA h ho hv he lt hp hd with rfl|e
    · omega
    · exact e
  have h5 : ¬5 ∣ u := by
    intro hd
    have hv5 : 5 ∣ v := by
      have : 5 ∣ 5^a := dvd_pow_self _ (by rintro rfl; simp at ha; omega)
      omega
    obtain ⟨b,hb⟩ : ∃ b : ℕ, u+4*v = 5^b := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
      intro p hp dd
      have hh : p ∣ 2*u+4*(2*u).totient := by
        rw [show 2*u+4*(2*u).totient = 2*(u+4*v) by omega]
        exact dvd_mul_of_dvd_right dd _
      have ne2 : p ≠ 2 := by have := ho.not_two_dvd_nat; rintro rfl; omega
      exact h.five_shift (by omega) (by omega) (by omega) hp ne2 hh
    have hlt : a < b := lt_of_not_ge fun he' => (show 5^a < 5^b by omega).not_ge
      (Nat.pow_le_pow_right (by decide) he')
    have hh := Nat.pow_le_pow_right (show 0 < 5 by decide) hlt
    rw [pow_succ] at hh
    omega
  have h3' : ¬3 ∣ u.totient := by omega
  have := ratio_noFiveMod ho (fun q hq => ⟨ext_excl h5 hq, factor_not_one h3' hq⟩) few
  omega

theorem mod_3powers (c : ℕ) : (3:ℕ)^c % 8 = 1 ∨ 3^c % 8 = 3 := by
  induction c with
  | zero => decide
  | succ c ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

theorem mod_5powers (j : ℕ) : ((5:ℕ)^j % 8 = 1 ∧ 5^j % 3 = 1) ∨
    (5^j % 8 = 5 ∧ 5^j % 3 = 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ,Nat.mul_mod _ _ 8,Nat.mul_mod _ _ 3]
    rcases ih with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide

theorem only_seven {b : ℕ} (hb : 0 < b) (h7 : ∀ p : ℕ, p.Prime → p ∣ b → p=7) :
    b%3 = 1 := by
  rw [Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' (fun {p} => h7 p)]
  generalize b.primeFactorsList.length = k
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod, ih]

theorem ac_powers (h : Obstruction (2*u)) (ho : Odd u) (hv : (2*u).totient = 2*v)
    (he : 2 ∣ v) (lt : u < 6*v) (h3 : 3 ∣ u) (hf : 3 ∣ v) :
    ∃ c j : ℕ, 27 ∣ 3^c ∧ u+2*v = 3^c ∧ u+v = 3*5^j ∧ 5 ∣ 5^j ∧ ¬5 ∣ u+2*v := by
  have hm := h.large
  have hu := ho.not_two_dvd_nat
  obtain ⟨c,hc⟩ : ∃ c : ℕ, u+2*v = 3^c := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ 2*u+2*(2*u).totient := by
      rw [show 2*u+2*(2*u).totient = 2*(u+2*v) by omega]
      exact dvd_mul_of_dvd_right dd _
    exact h.prime_of_double (by omega) (by omega) (by omega) hp (by rintro rfl; omega) hh
  have hb : 3 ≤ c := by by_contra! he'; interval_cases c <;> norm_num at hc <;> omega
  have h27 : 27 ∣ 3^c := Nat.pow_dvd_pow 3 hb
  have h9 : ¬9 ∣ u := fun hd => Nat.squarefree_iff_prime_squarefree.mp
    (h.sqfree.squarefree_of_dvd (dvd_mul_left u 2)) 3 prime_three hd
  have hd : 3 ∣ u+v := by omega
  obtain ⟨w,hw⟩ := hd
  obtain ⟨j,hj⟩ : ∃ j : ℕ, w = 5^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp dd
    have hh : p ∣ u+v := by rw [hw]; exact dvd_mul_of_dvd_right dd _
    rcases smoothA h ho hv he lt hp hh with rfl|hh'
    · omega
    · exact hh'
  rw [hj] at hw
  refine ⟨c,j,h27,hc,hw,dvd_pow_self _ ?_,?_⟩
  · rintro rfl; simp at hw; omega
  · rw [hc]; intro hd5
    have := (by decide : Nat.Prime 5).dvd_of_dvd_pow hd5
    omega

theorem residue_five {c j : ℕ} (h : 3^c % 8 = (3*5^j) % 8) : 5^j % 3 = 1 := by
  rw [Nat.mul_mod] at h
  rcases mod_5powers j with ⟨_,r⟩ | ⟨r,_⟩
  · exact r
  rw [r] at h
  have := mod_3powers c
  omega

theorem low_b {c j : ℕ} (hc : u+2*v = 3^c) (hj : u+v = 3*5^j)
    (h27 : 27 ∣ 3^c) (h8 : 8 ∣ v) : ∃ b, u+v/2 = 9*b ∧ b%3=2 := by
  have h : 3^c % 8 = (3*5^j) % 8 := by rw [← hc,← hj]; omega
  have hr := residue_five h
  obtain ⟨l,hl⟩ := h27
  have hs : 5^j = 3*(5^j/3)+1 := by omega
  have hv : 2*(u+v/2) = 9*5^j - 3^c := by omega
  have ht : 9 ∣ u+v/2 := by omega
  obtain ⟨b,hb⟩ := ht
  refine ⟨b,hb,?_⟩
  have h2 : 2*b+3*l = 5^j := by omega
  clear hl hc hj h hs hv hb h8
  omega

theorem check_seven {b : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (hv : (2*u).totient = 2*v) (h4 : 4 ∣ v) (hb : u+v/2 = 9*b)
    (hb3 : b%3 = 2) (h5 : 5 ∣ u+v) (hn : ¬5 ∣ u+2*v)
    (hr : 2*u < 5*(2*u).totient) : False := by
  have hp' (p : ℕ) (hp : p.Prime) (dp : p ∣ b) : p < 11 := by
    have hdiv : p ∣ 2*(2*u)+(2*u).totient := by
      rw [show 2*(2*u)+(2*u).totient = 36*b by omega]
      exact dvd_mul_of_dvd_right dp _
    have hu := h.second hp hdiv
    by_contra! ge
    have := Nat.mul_le_mul_right (2*u).totient (show 10 ≤ p-1 by omega)
    omega
  have h2 := ho.not_two_dvd_nat
  have bn2 : ¬2 ∣ b := by omega
  have bn3 : ¬3 ∣ b := by omega
  have bn5 : ¬5 ∣ b := by omega
  have b7 : ∀ p : ℕ, p.Prime → p ∣ b → p = 7 := by
    intro p hp dp
    have np : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := ⟨fun e => bn2 (e ▸ dp),fun e => bn3 (e ▸ dp),
      fun e => bn5 (e ▸ dp)⟩
    exact (by decide +kernel : ∀ t : Fin 11, t.val.Prime → t.val ≠ 2 ∧ t.val ≠ 3 ∧ t.val ≠ 5 →
      t.val = 7) ⟨p,hp' p hp dp⟩ hp np
  have := only_seven (by omega : 0 < b) b7
  omega

set_option maxHeartbeats 450000 in
theorem obstruction_even_low {u : ℕ} (h : Obstruction (2*u)) (ho : Odd u)
    (few : ¬256 ∣ u.totient) : False := by
  have phi := Nat.totient_two_mul_of_odd ho
  obtain ⟨h3,hlo,hhi,card⟩ := h.has_three ho few
  have hk : 2 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_one ho (by omega)
    omega
  have h4 : 4 ∣ u.totient := two_power ho hk
  obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
  have he : 2 ∣ v := by omega
  have hf := must_share_three h ho hv he (by omega) (by omega) h3 card
  obtain ⟨c,j,h27,hc,hj,hd,h5⟩ := ac_powers h ho hv he (by omega) h3 hf
  have hnu : ¬ 5 ∣ u := by omega
  have hup := ratio_noFive ho (fun _ => ext_excl hnu) card
  have hk4 : 4 ≤ u.primeFactors.card := by
    by_contra! sm
    have := ratio_noFiveThree ho (fun _ => ext_excl hnu) (by omega)
    omega
  have h16 : 16 ∣ u.totient := two_power ho hk4
  have h8 : 8 ∣ v := by omega
  obtain ⟨b,hb,b3⟩ := low_b hc hj h27 h8
  exact check_seven h ho hv (dvd_trans (by decide : 4 ∣ 8) h8) hb b3
    (by rw [hj]; exact dvd_mul_of_dvd_right hd _) h5 (by rwa [phi])

end Sun303516
#print axioms Sun303516.obstruction_even_low
