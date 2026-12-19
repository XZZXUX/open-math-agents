import SunProof.Amplify

/-! Reduce the problem to chains with smoothness bounded by 2D+2.
Here D is the product over the cyclic set of primes of the reduced x. -/
noncomputable section
namespace Sun303516
open Finset Nat Analytic

namespace Setup
variable {m g x y B w J p : ℕ} (h : Setup m g x y)
include h

theorem y_le : y ≤ x := by
  obtain ⟨d,hd,hm,hf⟩ := h.rel
  have hh := h.obs.common g h.gm h.gf
  rw [hf,hm] at hh
  exact Nat.le_of_mul_le_mul_left hh hd

theorem bound_ratio :
    (x:ℝ) ≤ 2 * D x.primeFactors * y := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) ≤ (g.totient:ℝ)^2 := by exact_mod_cast odd_totient_sq h.go hs
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  apply le_of_mul_le_mul_right _ hg
  calc
    _ ≤ (x:ℝ) * (g.totient:ℝ)^2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ _ := h.upper.trans (by apply le_of_eq; ring)

theorem exception (hp : p.Prime) (hd : p ∣ g) :
    (p:ℝ) < 2*D x.primeFactors + 2 := by
  have hs := h.obs.sqfree.squarefree_of_dvd h.gm
  have h1 : (g:ℝ) * ((p:ℝ)-1)^2 ≤ p * (g.totient:ℝ)^2 := by
    have hc := common_totient_sq h.go hs hp hd
    have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at hc'
    exact hc'
  have h2 : (y:ℝ) ≤ x := by exact_mod_cast h.y_le
  have hg : 0 < (g:ℝ) := by exact_mod_cast h.go.pos
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.py
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h3 : ((p:ℝ)-1)^2 ≤ 2*D x.primeFactors * p := by
    apply le_of_mul_le_mul_left _ (mul_pos hy hg)
    calc
      _ = (y:ℝ)*(g*((p:ℝ)-1)^2) := mul_assoc _ _ _
      _ ≤ (x:ℝ)*(p*(g.totient:ℝ)^2) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (x:ℝ)*(g.totient:ℝ)^2*p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h.upper hp0.le).trans (by apply le_of_eq; ring)
  apply lt_of_mul_lt_mul_right _ hp0.le
  nlinarith only [h3]

theorem high (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) : 2^w ∣ y := by
  rcases hw with hw|hw
  · exact (Nat.pow_dvd_pow 2 hw).trans h.twelve
  · have hd := (Nat.pow_dvd_pow 2 hw).trans h.many
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    exact hd

theorem to_chain (hb : 2*D x.primeFactors < B)
    (hex : ∀ p : ℕ, p.Prime → (p:ℝ) < 2*D x.primeFactors + 2 → p ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) :
    Chain B w J x y := by
  have hy := h.high hw
  refine ⟨h.py,h.xo,h.cop,hy,?_⟩
  intro i hi q hq hd
  by_cases hqg : q ∣ g
  · exact (hex q hq (h.exception hq hqg)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hiy : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ w)).trans hy
  have hdy := (Nat.pow_dvd_pow 2 (by omega : i ≤ w)).trans hy
  have hodd : Odd q := by
    have he : 2 ∣ y/2^i := by
      obtain ⟨u,hu⟩ := hiy
      rw [hu,pow_succ,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
      exact dvd_mul_right _ _
    exact (h.xo.add_even (even_iff_two_dvd.mpr he)).of_dvd_nat hd
  obtain ⟨d,hd0,hm,hf⟩ := h.rel
  have hv : q ∣ 2^i*m+g.totient*m.totient := by
    have he : 2^i*m+g.totient*m.totient = d*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add d,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have hdd : 2^i ∣ (q-1)*(g.totient*m.totient) := by
    rw [hf]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdy _) _
  have hs := h.obs.shifts g (2^i) q h.gm h.gf (by positivity) hq
    (hq.coprime_iff_not_dvd.mpr hqg).symm (h.go.coprime_two_right.pow_right i)
    (hodd.coprime_two_right.pow_right i) hv hdd
  rw [hf,hm,mul_left_comm (q-1),mul_left_comm (2^i)] at hs
  have hs' := Nat.le_of_mul_le_mul_left hs hd0
  have hv' : x < B*y := by
    have hy' : 0 < (y:ℝ) := by exact_mod_cast h.py
    exact_mod_cast h.bound_ratio.trans_lt (mul_lt_mul_of_pos_right hb hy')
  have hl := hs'.trans_lt (Nat.mul_lt_mul_of_pos_left hv' (by positivity))
  rw [← mul_assoc,mul_comm (2^i)] at hl
  have := Nat.lt_of_mul_lt_mul_right hl
  omega

theorem normal_chain (hb : 2*D x.primeFactors + 2 ≤ B)
    (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) (hj : J < w) : Chain B w J x y :=
  h.to_chain (by linarith) (fun p _ hp => by exact_mod_cast (hp.le.trans hb)) hw hj

theorem four_le : 4 ≤ D x.primeFactors := by
  by_contra! hn
  apply Sieve.B8.exclusion x y
  apply h.to_chain (by norm_num; linarith) _ (.inl (by decide)) (by decide)
  intro p hp he
  have hp9 : p < 10 := by exact_mod_cast (by linarith : (p:ℝ) < 10)
  have : p ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) hp
  omega

end Setup
end Sun303516
