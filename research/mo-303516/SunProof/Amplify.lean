import SunProof.BelowEight
import SunProof.Count

/-! Use the full odd common divisor as amplifier.
The remaining primes form a cyclic set. The possible exceptional primes
are bounded directly, so they need no separate treatment in the lattice. -/
noncomputable section
namespace Sun303516
open Finset Nat Analytic

theorem ratio_identity {x : ℕ} (_hx : 0 < x) :
    D x.primeFactors * (x.totient:ℝ) = x := by
  have hrel := Nat.totient_mul_prod_primeFactors x
  have hrel' : (x.totient:ℝ) * (∏ p ∈ x.primeFactors, (p:ℝ)) =
      x * ∏ p ∈ x.primeFactors, ((p:ℝ)-1) := by
    have hh := congrArg (fun n : ℕ => (n:ℝ)) hrel
    simp only [Nat.cast_mul,Nat.cast_prod] at hh
    refine hh.trans ?_
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  have hd : 0 < ∏ p ∈ x.primeFactors, ((p:ℝ)-1) :=
    prod_pos (fun p hp => sub_pos.mpr (prime_one (Nat.prime_of_mem_primeFactors hp)))
  rw [D,prod_div_distrib,div_mul_eq_mul_div,div_eq_iff hd.ne',mul_comm _ (x.totient:ℝ)]
  exact hrel'

theorem odd_totient_sq {g : ℕ} (ho : Odd g) (hs : Squarefree g) : g ≤ g.totient^2 := by
  have he : g.totient = ∏ p ∈ g.primeFactors, (p-1) := by
    have := Nat.totient_mul_prod_primeFactors g
    rw [prod_primeFactors_of_squarefree hs,mul_comm g.totient] at this
    exact Nat.eq_of_mul_eq_mul_left ho.pos this
  rw [he,← prod_pow]
  calc
    _ = ∏ p ∈ g.primeFactors, p := (prod_primeFactors_of_squarefree hs).symm
    _ ≤ _ := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro p hp
      obtain ⟨hp',hne⟩ := oddFactor ho hp
      have hh : 2 ≤ p-1 := by have := hp'.two_le; omega
      rw [sq]
      exact le_trans (by omega : p ≤ (p-1)*2) (Nat.mul_le_mul_left _ hh)

theorem common_totient_sq {g p : ℕ} (ho : Odd g) (hs : Squarefree g)
    (hp : p.Prime) (hd : p ∣ g) :
    g*(p-1)^2 ≤ p*g.totient^2 := by
  obtain ⟨a,rfl⟩ := hd
  have h1 := odd_totient_sq (ho.of_dvd_nat (dvd_mul_left a p))
    (hs.squarefree_of_dvd (dvd_mul_left a p))
  rw [Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),Nat.totient_prime hp,mul_pow,
    Nat.mul_assoc,Nat.mul_comm a]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

/-- A reduced pair x,y after amplification. -/
structure Setup (m g x y : ℕ) : Prop where
  obs : Obstruction m
  go : Odd g
  gm : g ∣ m
  gf : g ∣ m.totient
  xo : Odd x
  cyc : CyclicSet x.primeFactors
  rel : ∃ h : ℕ, 0 < h ∧ m = h*x ∧ g.totient*m.totient = h*y
  py : 0 < y
  cop : x.Coprime y
  twelve : 2^12 ∣ y
  many : 2^x.primeFactors.card ∣ 2*y
  upper : (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors

theorem Obstruction.normal_odd {m : ℕ} (h : Obstruction m) :
    ∃ δ u v : ℕ, (δ = 1 ∨ δ = 2) ∧ Odd u ∧ m = δ*u ∧
    m.totient = u.totient ∧ m.totient = δ*v ∧ 2^12 ∣ v := by
  have hm := h.large
  have hr := h.ratio_eight
  rcases Nat.even_or_odd m with he|ho
  · obtain ⟨u,rfl⟩ := he.two_dvd
    have ho := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul h.sqfree)
    have phi := Nat.totient_two_mul_of_odd ho
    have hk : 13 ≤ u.primeFactors.card := by
      by_contra! hf
      have := ratio_twelve ho (by omega)
      omega
    obtain ⟨v,hv⟩ : 2 ∣ (2*u).totient := (Nat.totient_even (by omega)).two_dvd
    have hh : 8192 ∣ u.totient := two_power ho hk
    exact ⟨2,u,v,.inr rfl,ho,rfl,phi,hv,by norm_num; omega⟩
  · refine ⟨1,m,m.totient,.inl rfl,ho,by simp,rfl,by simp,two_power ho ?_⟩
    by_contra! hf
    have := ratio_twelve ho (by omega)
    omega

theorem cyclic_remaining {x : ℕ} (ho : Odd x) (hc : x.Coprime x.totient) :
    CyclicSet x.primeFactors := by
  have hp : Primes x.primeFactors := fun _ he => Nat.prime_of_mem_primeFactors he
  refine ⟨hp,fun e => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors e),?_⟩
  intro p h1 q h2 hd
  rw [← Nat.totient_prime (hp q h2)] at hd
  exact (hp p h1).coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors h1))
    (hd.trans (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h2)))

theorem upper_calc {g x y δ : ℕ} (hδ : δ ≤ 2) (hx : 0 < x)
    (he : g.totient^2*x.totient = δ*g*y) :
    (x:ℝ) * (g.totient:ℝ)^2 ≤ 2*(g:ℝ)*y * D x.primeFactors := by
  have hh : (g.totient:ℝ)^2 * x.totient ≤ 2*(g:ℝ)*y := by
    exact_mod_cast (he.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hδ)))
  have hpos : 0 < D x.primeFactors := D_pos fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    _ = (g.totient:ℝ)^2 * x.totient * D x.primeFactors := by
      rw [mul_assoc,mul_comm (x.totient:ℝ),ratio_identity hx,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh hpos.le


theorem Obstruction.amplify {m : ℕ} (h : Obstruction m) : ∃ g x y, Setup m g x y := by
  obtain ⟨δ,u,v,hδ,ho,hm,hphi,hf,h12⟩ := h.normal_odd
  obtain ⟨x,w,hxw,hux,hvw⟩ := Nat.exists_coprime u v
  let g := u.gcd v
  change u = x*g at hux
  change v = w*g at hvw
  have hδp : 0 < δ := by omega
  have hδc : δ ∣ 2 := by rcases hδ with rfl|rfl <;> simp
  have hg : g ∣ u := Nat.gcd_dvd_left u v
  have hx : x ∣ u := ⟨g,hux⟩
  have go := ho.of_dvd_nat hg
  have xo := ho.of_dvd_nat hx
  have hum : u ∣ m := by rw [hm]; exact dvd_mul_left _ _
  have hgu : g ∣ m.totient := (show g ∣ v from Nat.gcd_dvd_right _ _).trans (by rw [hf]; exact dvd_mul_left _ _)
  have hsq := h.sqfree.squarefree_of_dvd hum
  have hcg : x.Coprime g := Nat.coprime_of_squarefree_mul (hux ▸ hsq)
  have hcf : x.Coprime m.totient := by
    rw [hf,hvw]
    exact (xo.coprime_two_right.of_dvd_right hδc).mul_right (hxw.mul_right hcg)
  have hp := Nat.totient_pos.mpr (show 0 < m by have := h.large; omega)
  have hw : 0 < w := by rw [hf,hvw] at hp; exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hp)
  have hg' := Nat.totient_pos.mpr go.pos
  have hcg' := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hg.trans hum))
  have hcp := hcf.of_dvd_right (Nat.totient_dvd_of_dvd (hx.trans hum))
  have he : g.totient^2 * x.totient = δ*g*(g.totient*w) := by
    have ht : g.totient*x.totient = δ*(w*g) := by
      rw [← Nat.totient_mul hcg.symm,Nat.mul_comm g,← hux,← hphi,hf,hvw]
    rw [sq,mul_assoc,ht]
    ring
  refine ⟨g,x,g.totient*w,h,go,hg.trans hum,hgu,xo,cyclic_remaining xo hcp,
    ⟨δ*g, Nat.mul_pos hδp go.pos,?_,?_⟩,Nat.mul_pos hg' hw,hcg'.mul_right hxw,?_,?_,
    upper_calc (by omega : δ ≤ 2) xo.pos he⟩
  · rw [hm,hux]; ring
  · rw [hf,hvw]; ring
  · have hd : 2^12 ∣ w*g := hvw ▸ h12
    exact dvd_mul_of_dvd_right ((go.coprime_two_left.pow_left 12).dvd_of_dvd_mul_right hd) _
  · have hd := (two_power xo le_rfl).trans (Nat.totient_dvd_of_dvd (hx.trans hum))
    rw [hf,hvw,← mul_assoc] at hd
    have hδw := (go.coprime_two_left.pow_left _).dvd_of_dvd_mul_right hd
    exact hδw.trans (Nat.mul_dvd_mul hδc (dvd_mul_left _ _))

end Sun303516
