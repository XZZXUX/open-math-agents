import SunProof.LowEven

namespace Sun303516
open Nat Finset

/-- A short chain of smooth numbers in a prescribed arithmetic relationship. -/
structure Chain (B w J x y : ℕ) : Prop where
  pos : 0 < y
  odd : Odd x
  cop : x.Coprime y
  high : 2^w ∣ y
  bounds : ∀ i ≤ J, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i

def NoChain (B w J : ℕ) := ∀ x y : ℕ, ¬ Chain B w J x y

/-- Separate the factor 2 if present. If m/φ(m) reaches 7, at least
thirteen odd primes remain, so at least twelve powers of two remain. -/
theorem Obstruction.normalize {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, 0 < δ ∧ Odd u ∧ m = δ*u ∧ m.totient = δ*v ∧
      128 ∣ v ∧ (7*m.totient ≤ m → 4096 ∣ v) := by
  have hm := h.large
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have hu : 256 ∣ u.totient := Classical.byContradiction fun hn => obstruction_even_low h ho hn
    have phi := Nat.totient_two_mul_of_odd ho
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := by omega
    refine ⟨2,u,v,by decide,ho,rfl,hv,by omega,?_⟩
    intro h7
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    have hh : 8192 ∣ u.totient := two_power ho hk
    omega
  · have hk : 7 ≤ m.primeFactors.card := by
      by_contra! hf
      exact h.oddSmall ho (by omega)
    refine ⟨1,m,m.totient,by decide,ho,by simp,by simp,two_power ho hk,?_⟩
    intro h7
    apply two_power (k:=12) ho
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega

theorem Obstruction.scaled {m a w : ℕ} (h : Obstruction m) (ha : 0 < a)
    (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) :
    ∃ g x y : ℕ, 0 < g ∧ m = g*x ∧ a*m.totient = g*y ∧
      0 < y ∧ Odd x ∧ x.Coprime y ∧ 2^w ∣ y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hv,h7,h12⟩ := h.normalize
  obtain ⟨x,y,hc,hx,hy⟩ := Nat.exists_coprime u (a*v)
  have hg := Nat.gcd_pos_of_pos_left (a*v) ho.pos
  have hf : 0 < m.totient := Nat.totient_pos.mpr (lt_trans (by decide : 0 < 42) h.large)
  have hp : 0 < a*v := Nat.mul_pos ha (Nat.pos_of_dvd_of_pos
    (dvd_trans (dvd_mul_left v δ) (dvd_of_eq hv.symm)) hf)
  have hdv : 2^w ∣ v := by
    rcases hw with e | ⟨e,e'⟩
    · exact (Nat.pow_dvd_pow 2 e).trans h7
    · exact (Nat.pow_dvd_pow 2 e').trans (h12 e)
  refine ⟨δ*u.gcd (a*v),x,y,Nat.mul_pos hδ hg,?_,?_,?_,ho.of_dvd_nat ⟨_,hx⟩,hc,?_⟩
  · rw [hm,Nat.mul_assoc, Nat.mul_comm (u.gcd _) x, ← hx]
  · rw [hv,Nat.mul_left_comm, Nat.mul_assoc δ, Nat.mul_comm (u.gcd _) y, ← hy]
  · rw [hy] at hp
    exact Nat.pos_of_mul_pos_right hp
  · have cp := (ho.coprime_two_left.of_dvd_right (Nat.gcd_dvd_left u (a*v))).pow_left w
    exact cp.dvd_of_dvd_mul_right (hy ▸ dvd_mul_of_dvd_right hdv a)

theorem Obstruction.chain {m B w J : ℕ} (h : Obstruction m)
    (lt : m < B*m.totient) (hw : w ≤ 7 ∨ (7*m.totient ≤ m ∧ w ≤ 12)) (hj : J < w) :
    ∃ x y, Chain B w J x y := by
  obtain ⟨g,x,y,hg,hm,hf,hp,ho,hc,hd⟩ := h.scaled (by decide : 0 < 1) hw
  rw [one_mul] at hf
  refine ⟨x,y,hp,ho,hc,hd,?_⟩
  intro i hi q hq hdiv
  have hiw : i ≤ w := by omega
  have hdy := dvd_trans (Nat.pow_dvd_pow 2 hiw) hd
  have hdf : 2^i ∣ m.totient := by rw [hf]; exact dvd_mul_of_dvd_right hdy _
  have hdm : q ∣ 2^i*m+m.totient := by
    have he : 2^i*m+m.totient = g*(2^i*(x+y/2^i)) := by
      rw [Nat.mul_add (2^i) x,Nat.mul_div_cancel' hdy,hf,hm,Nat.mul_add g,Nat.mul_left_comm]
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv _) _
  have hlt := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2^i by positivity)
  rw [← Nat.mul_assoc, Nat.mul_comm (2^i) B] at hlt
  have hb := h.prime_bound (by positivity) hdf hq hdm
  have := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hb hlt)
  omega

theorem Obstruction.eight {m : ℕ} (h : Obstruction m)
    (c₇ : NoChain 7 7 5) (c₈ : NoChain 8 9 6) : 8*m.totient ≤ m := by
  by_contra! lt
  by_cases he : m < 7*m.totient
  · obtain ⟨x,y,c⟩ := h.chain he (Or.inl le_rfl) (by decide : 5 < 7)
    exact c₇ x y c
  · obtain ⟨x,y,c⟩ := h.chain lt (.inr ⟨le_of_not_gt he,by decide⟩) (by decide : 6 < 9)
    exact c₈ x y c

end Sun303516
#print axioms Sun303516.Obstruction.normalize
#print axioms Sun303516.Obstruction.eight
