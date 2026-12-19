import Mathlib.Data.Nat.Totient

/-! The final all-squares obstruction after the finite character sieve. -/
namespace Sun303516

/-- The small primes allowed in Z_0 each have a short exponent where
the first power divides 2^j-1 and the square does not. -/
theorem small_orders (q : ℕ) (hp : q.Prime) (hodd : Odd q) (hlim : q ≤ 8) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 4 ∧ q ∣ 2^i-1 ∧ ¬ q^2 ∣ 2^i-1 := by
  have h : q = 3 ∨ q = 5 ∨ q = 7 := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases h with rfl|rfl|rfl
  · exact ⟨2, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨3, by decide⟩

private theorem square_dvd {q n : ℕ} (hp : q.Prime)
    (hd : q ∣ n) (hs : ∃ t : ℕ, n = t^2) : q^2 ∣ n := by
  obtain ⟨t,rfl⟩ := hs
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) _

theorem all_squares_impossible {x y : ℕ} (hc : x.Coprime y)
    (Z : ℕ → ℕ) (h0 : 1 < Z 0) (ho : Odd (Z 0))
    (hs : ∀ q : ℕ, q.Prime → q ∣ Z 0 → q ≤ 8)
    (he : ∀ i : ℕ, i ≤ 4 → 2^i*Z i = 2^i*x+y)
    (hsq : ∀ i : ℕ, i ≤ 4 → ∃ t : ℕ, Z i = t^2) : False := by
  let q := (Z 0).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ Z 0 := Nat.minFac_dvd _
  have hq : Odd q := Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_left hd (Nat.coprime_two_right.mpr ho))
  have hx : q.Coprime x := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hv
    have hz : Z 0 = x+y := by simpa using he 0 (by decide)
    rw [hz] at hd
    have hy : q ∣ y := (Nat.dvd_add_iff_right hv).mpr hd
    have hd1 := Nat.dvd_gcd hv hy
    rw [hc.gcd_eq_one] at hd1
    exact hp.not_dvd_one hd1
  obtain ⟨i,_,hi,hi1,hi2⟩ := small_orders q hp hq (hs q hp hd)
  have hz : Z 0 = x+y := by simpa using he 0 (by decide)
  have hpow : 1 ≤ 2^i := Nat.one_le_pow i 2 (by decide)
  have hrel : 2^i*Z i = (2^i-1)*x + Z 0 := by
    rw [he i hi, hz, Nat.sub_mul, one_mul]
    have : x ≤ 2^i*x := Nat.le_mul_of_pos_left x hpow
    omega
  have hdi : q ∣ Z i := by
    apply ((Nat.coprime_two_right.mpr hq).pow_right i).dvd_of_dvd_mul_left
    rw [hrel]
    exact Nat.dvd_add (dvd_mul_of_dvd_left hi1 _) hd
  have both := dvd_mul_of_dvd_right (square_dvd hp hdi (hsq i hi)) (2^i)
  rw [hrel] at both
  exact hi2 ((hx.pow_left 2).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (square_dvd hp hd (hsq 0 (by decide)))).mpr both))

end Sun303516
#print axioms Sun303516.all_squares_impossible
