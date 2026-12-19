import SunProof.Triple

/-! From a certified gap between odd smooth numbers, deduce an
absolute upper bound for the size of the cyclic prime set. -/
noncomputable section
namespace Sun303516
open Finset Real Analytic Height

def Boxed (P E x : ℕ) : Prop :=
  Odd x ∧ ∀ p ∈ x.primeFactors, p ≤ P ∧ x.factorization p ≤ 2^E

def Separated (P b E : ℕ) : Prop :=
  ∀ x y : ℕ, Boxed P E x → Boxed P E y → x ≡ y [MOD 2^(b+2)] → x = y

variable {B b P E m g x y C : ℕ} {L : ℝ}

theorem shift_box (h : Chain B 12 2 x y)
    (hc : 0 < C) (hd : x+y ≤ 12*C) (he : Height.bound C < Height.guard L)
    (hle : Height.guard L ≤ E*log 2) {i : ℕ} (hi : i ≤ 1) :
    Boxed (2*B) E (x+y/2^i) := by
  have hhi : 2^(i+1) ∣ y := (Nat.pow_dvd_pow 2 (by omega : i+1 ≤ 12)).trans h.high
  have ho : Odd (x+y/2^i) := by
    obtain ⟨a,ha⟩ := hhi
    rw [ha,pow_succ,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    exact h.odd.add_even (even_iff_two_dvd.mpr (dvd_mul_right _ _))
  refine ⟨ho,?_⟩
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd' := Nat.dvd_of_mem_primeFactors hp
  have hle1 := h.bounds i (by omega) p hp' hd'
  have hl : x+y/2^i ≤ 12*C := by have := Nat.div_le_self y (2^i); omega
  have he' := (exponent_le hp' ho.pos hl)
  rw [← exp_bound hc] at he'
  have he'' := he'.trans (exp_le_exp.mpr (he.le.trans hle))
  rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)] at he''
  refine ⟨hle1.trans ?_,by exact_mod_cast he''⟩
  rw [mul_comm 2]
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi)

theorem gap_contra (h : Setup m g x y) (hs : Separated P b E)
    (hz : Boxed P E (x+y)) (hz' : Boxed P E (x+y/2)) :
    x.primeFactors.card < b+4 := by
  by_contra! hk
  have hd := h.high (w:=b+3) (Or.inr hk)
  have hh := (Nat.pow_dvd_pow 2 (by omega : b+2 ≤ b+3)).trans hd
  have hh' : 2^(b+2) ∣ y/2 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,show b+3=b+2+1 by omega,pow_succ' 2 (b+2),Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have he : x+y ≡ x+y/2 [MOD 2^(b+2)] := Nat.ModEq.add_left x
    ((Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hh').symm)
  have hv := hs _ _ hz hz' he
  have hy := h.py
  omega

theorem Setup.limit (h : Setup m g x y) (est : Estimate)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L)
    (he : Height.guard L ≤ E*log 2) (hs : Separated (2*B) b E) :
    x.primeFactors.card < b+4 := by
  obtain ⟨C,hc,hd,hu⟩ := h.height est hb hl hB hp hn
  have ch := h.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)
  apply gap_contra h hs
  · simpa using shift_box ch hc hd hu he (by decide : 0 ≤ 1)
  · simpa using shift_box ch hc hd hu he (by decide : 1 ≤ 1)

end Sun303516
