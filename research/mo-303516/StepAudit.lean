import SunProof.Result

/-!
Sun's totient problem, MO 303516. Apache-2.0.
Source https://mathoverflow.net/questions/303516

The stronger conclusion here retains the strict quadratic witness bound.
The four steps isolate amplification and local exclusions, a height
estimate for primitive smooth differences, a bound on the size of the
cyclic prime set, and a finite product bound. The proof below includes
the witness constructions, induction, and the primitive-difference bridge.

Acknowledgments include Salvo Tringali, Gerhard Paseman and Stanley Yao
Xiao on MO, RobVanProd and Topgrace for prior reductions and partial
proofs, and the public notes by zhoubobby and brennanmceachran. The
height estimate in our full proof uses the explicit linear-forms result
of Miyamoto-Renya/ABC-RESEARCH. This file uses no unproved result
besides its four explicit hypotheses.
-/
namespace OMA.R_mo_303516_R3
open Nat Finset Real

/-- An obstruction produces coprime shifts and an odd cyclic prime set
whose Euler product is at least four. -/
def H1 : Prop :=
  ∀ m : ℕ, 42 < m → Squarefree m → 2*m.totient ≤ m+2 →
    (m < 4*m.totient → ¬ 4 ∣ (4*m.totient-m).totient) →
    (∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m) →
    (∀ g d q : ℕ, g ∣ m → g ∣ m.totient → 0 < d → q.Prime →
      g.Coprime q → g.Coprime d → q.Coprime d →
      q ∣ d*m+g.totient*m.totient → d ∣ (q-1)*(g.totient*m.totient) →
      (q-1)*(g.totient*m.totient) ≤ d*m) →
    ∃ x y : ℕ, Odd x ∧ 0 < y ∧ x.Coprime y ∧ y ≤ x ∧ 2^12 ∣ y ∧
      2^x.primeFactors.card ∣ 2*y ∧
      (∀ p ∈ x.primeFactors, ∀ q ∈ x.primeFactors, ¬ p ∣ q-1) ∧
      4 ≤ (∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ)) ∧
      ∀ B : ℕ, 2*(∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ))+2 ≤ B →
        ∀ i ≤ 2, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i

/-- A height bound for a primitive difference. -/
def H2 : Prop :=
  ∀ (L : ℝ) (N a b C : ℕ), 28 ≤ L → 5 ≤ N →
    ((Nat.primesLE N).card:ℝ) ≤ L → (N:ℝ) ≤ 12*L →
    0 < a → 0 < b → 0 < C → a-b = C → a.Coprime b → a ≤ 12*C → b ≤ 12*C →
    a.primeFactors ⊆ Nat.primesLE N → b.primeFactors ⊆ Nat.primesLE N →
    (∀ p ∈ C.primeFactors, (p:ℝ) ≤ 12*L) →
    Real.log (2*Real.log (12*(C:ℝ))) < 33*L + L^2/50

/-- Cyclic sieve and separation of smooth integers under a height bound. -/
def H3 : Prop :=
  ∀ x y : ℕ, Odd x → 0 < y → x.Coprime y → y ≤ x → 2^12 ∣ y →
    2^x.primeFactors.card ∣ 2*y →
    (∀ p ∈ x.primeFactors, ∀ q ∈ x.primeFactors, ¬ p ∣ q-1) →
    (∀ B : ℕ, 2*(∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ))+2 ≤ B →
      ∀ i ≤ 2, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i) →
    (∀ (B : ℕ) (L : ℝ), 3 ≤ B → 28 ≤ L →
      2*(∏ p ∈ x.primeFactors, (p:ℝ) / (p-1:ℝ))+2 ≤ B →
      ((Nat.primesLE (2*B)).card:ℝ) ≤ L → (4:ℝ)*B ≤ 12*L →
      ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧
        Real.log (2*Real.log (12*(C:ℝ))) < 33*L + L^2/50) →
    x.primeFactors.card < 36868

/-- The finite cyclic product estimate. There is no restriction on
how large any particular member of the set may be. -/
def H4 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → 2 ∉ S →
    (∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q-1) → S.card < 36868 →
    (∏ p ∈ S, (p:ℝ) / (p-1:ℝ)) < 4

/-- Lift along one extra factor of a prime already present in the input. -/
theorem lift_one {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hm : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient)) :
    (∃ n : ℕ, 0 < n ∧ n < (p*m)*(p*m) ∧ ((p*m)+n) ∣ (p*m).totient * n.totient) := by
  obtain ⟨n, hn, hlt, hd⟩ := hm
  refine ⟨p*n, Nat.mul_pos hp.pos hn, ?_, ?_⟩
  · apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hp.pos)
    rw [← Nat.mul_assoc p m m]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left m hp.pos)
  · rw [← Nat.mul_add, Nat.totient_mul_of_prime_of_dvd hp hpm, Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    exact dvd_trans hd (Nat.mul_dvd_mul_left _
      (Nat.totient_dvd_of_dvd (Nat.dvd_mul_left n p)))

theorem trial {m c : ℕ} (hm : 0 < m) (hpos : m < c)
    (hs : c ≤ m*m) (hd : c ∣ m.totient * (c-m).totient) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  refine ⟨c-m, by omega, by omega, ?_⟩
  rwa [Nat.add_sub_of_le hpos.le]

theorem parity_trial (m : ℕ) (hm : 42 < m) (h : m+2 < 2*m.totient) :
    (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  have hs : 2*m.totient ≤ m*m :=
    Nat.mul_le_mul (by omega) (Nat.totient_le _)
  apply trial (c := 2*m.totient) (by omega) (by omega) hs
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ (Nat.totient_even (by omega)).two_dvd

theorem common_trial {m g : ℕ} (hm : 0 < m)
    (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (h : m < g.totient*m.totient) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  have hg : g.totient ≤ m := le_trans (Nat.totient_le _) (Nat.le_of_dvd hm hgm)
  apply trial hm h (Nat.mul_le_mul hg (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _
    (Nat.totient_dvd_of_dvd (Nat.dvd_sub (dvd_mul_of_dvd_right hgf _) hgm))

theorem four_trial {m : ℕ} (hm : 42 < m)
    (h : m < 4*m.totient) (hd : 4 ∣ (4*m.totient-m).totient) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  apply trial (by omega) h (Nat.mul_le_mul (by omega) (Nat.totient_le _))
  conv_lhs => rw [Nat.mul_comm]
  exact Nat.mul_dvd_mul_left _ hd

/-- The expression d*w = (q-1)*T covers both the unamplified
and the amplified shifts. The exceptional common factor is g. -/
theorem size_shift {m T d g q w : ℕ}
    (hm : 42 < m) (hd : 0 < d) (hg : 0 < g)
    (hT : T ≤ m) (hs : g = 1 → 2*T ≤ m+2)
    (he : d*w = (q-1)*T) (hdiv : g*q ∣ d*m+T) :
    w ≤ m*m := by
  have hql : g*q ≤ d*m+T := Nat.le_of_dvd (by have := Nat.le_mul_of_pos_left m hd; omega) hdiv
  have h : (m+T)*T ≤ g*(m*m) := by
    by_cases heq : g = 1
    · have h5 : 5*T ≤ 3*m := by have := hs heq; omega
      have h8 : 5*(m+T) ≤ 8*m := by omega
      have hq := Nat.mul_le_mul h8 h5
      rw [heq, one_mul]
      nlinarith only [hq, Nat.zero_le (m*m)]
    · have hg2 : 2 ≤ g := by omega
      calc
        _ ≤ (2*m)*m := Nat.mul_le_mul (by omega) hT
        _ = 2*(m*m) := Nat.mul_assoc _ _ _
        _ ≤ _ := Nat.mul_le_mul_right _ hg2
  have hqT : g*(d*w) ≤ d*(g*(m*m)) := by
    rw [he, ← Nat.mul_assoc]
    calc
      _ ≤ (d*(m+T))*T := by
        apply Nat.mul_le_mul_right
        apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le q 1))
        apply le_trans hql
        rw [Nat.mul_add]
        have := Nat.le_mul_of_pos_left T hd
        omega
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h
  rw [Nat.mul_left_comm d g] at hqT
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hqT hg) hd

/-- A prime dividing a shifted argument gives an explicit witness
whenever its size passes the threshold and the quotient is integral. -/
theorem shift_trial {m d g q w : ℕ}
    (hm : 42 < m) (hh : 2*m.totient ≤ m+2)
    (hd : 0 < d) (hg : 0 < g) (hgm : g ∣ m) (hgf : g ∣ m.totient)
    (hsmall : g.totient*m.totient ≤ m)
    (hp : q.Prime) (hc : g.Coprime q) (hgd : g.Coprime d) (hqd : q.Coprime d)
    (hdiv : q ∣ d*m+g.totient*m.totient)
    (he : d*w = (q-1)*(g.totient*m.totient)) (hw : m < w) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  let T := g.totient*m.totient
  have hgt : g ∣ T := dvd_mul_of_dvd_right hgf _
  have hgq : g*q ∣ d*m+T := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_add (dvd_mul_of_dvd_right hgm _) hgt) hdiv
  have hw2 : w ≤ m*m := size_shift hm hd hg hsmall (by
    intro heq; simpa [heq] using hh) he hgq
  apply trial (by omega) hw hw2
  have hgn : g ∣ w-m := by
    apply Nat.dvd_sub _ hgm
    apply hgd.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_of_dvd_right hgt _
  have hqn : q ∣ w-m := by
    apply hqd.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left hdiv).mpr
    have hei : d*(w-m)+(d*m+T) = q*T := by
      rw [← Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hw.le, he]
      change (q-1)*T+T = q*T
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    rw [hei]
    exact Nat.dvd_mul_right _ _
  have hphi := Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hgn hqn)
  rw [Nat.totient_mul hc, Nat.totient_prime hp] at hphi
  apply dvd_trans _ (Nat.mul_dvd_mul_left m.totient hphi)
  have hwdiv : w ∣ d*w := Nat.dvd_mul_left _ _
  rw [he] at hwdiv
  rw [show m.totient * (g.totient * (q - 1)) = (q-1)*(g.totient*m.totient) by ring]
  exact hwdiv

set_option maxHeartbeats 1200000 in
theorem initial_range {m : ℕ} (hm : 6 < m) (h : m ≤ 42) : (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  interval_cases m
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨10, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨16, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨38, by decide +kernel⟩
  · exact ⟨21, by decide +kernel⟩
  · exact ⟨8, by decide +kernel⟩
  · exact ⟨15, by decide +kernel⟩
  · exact ⟨58, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨20, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨32, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨14, by decide +kernel⟩
  · exact ⟨13, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨35, by decide +kernel⟩
  · exact ⟨22, by decide +kernel⟩
  · exact ⟨9, by decide +kernel⟩
  · exact ⟨24, by decide +kernel⟩
  · exact ⟨7, by decide +kernel⟩
  · exact ⟨46, by decide +kernel⟩

/-- Strong induction. For a repeated prime factor p, removing
one copy retains p. If the resulting integer is at most 6, then
the original input was at most 36. -/
theorem reduce_to_squarefree
    (squarecase : ∀ m : ℕ, 42 < m → Squarefree m → (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient)) :
    ∀ m : ℕ, 6 < m → (∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hs : m ≤ 42
    · exact initial_range hm hs
    by_cases hsf : Squarefree m
    · exact squarecase m (by omega) hsf
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, a, ha⟩ := hsf
    let t := p*a
    have hmt : m = p*t := by rw [ha, Nat.mul_assoc]
    have ht : 0 < t := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hmt
      omega
    have hpt : p ∣ t := Nat.dvd_mul_right _ _
    have h6 : 6 < t := by
      by_contra! hz
      have hp6 := le_trans (Nat.le_of_dvd ht hpt) hz
      have h36 := Nat.mul_le_mul hp6 hz
      omega
    have hlt : t < m := by
      rw [hmt]
      have hh := Nat.mul_le_mul_right t hp.two_le
      omega
    rw [hmt]
    exact lift_one hp hpt (ih t hlt h6)

section
variable {B x y : ℕ}

theorem adjacent_coprime (hc : x.Coprime y) (hy : 2 ∣ y) :
    (x+y/2).Coprime (x+y) := by
  have hf : x.Coprime (y/2) := hc.of_dvd_right (Nat.div_dvd_of_dvd hy)
  have ht : y = y/2+y/2 := by omega
  have hu : x+y = y/2+(x+y/2) := by omega
  rw [hu,Nat.coprime_add_self_right,Nat.coprime_add_self_left]
  exact hf

theorem common_adjacent (hc : x.Coprime y) (hy : 2 ∣ y) :
    (3*(x+y/2)).gcd (x+y) ∣ 3 := by
  have hp := (adjacent_coprime hc hy).symm.of_dvd_left (Nat.gcd_dvd_right (3*(x+y/2)) (x+y))
  exact hp.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)

theorem odd_smooth_frame (ho : Odd x) (hc : x.Coprime y)
    (hy0 : 0 < y) (hy2 : 2^12 ∣ y)
    (cb : ∀ i ≤ 2, ∀ q : ℕ, q.Prime → q ∣ x+y/2^i → q ≤ B * 2^i) (hb : 3 ≤ B) (_hv : y ≤ x) :
    ∃ a b C : ℕ, 0 < a ∧ 0 < b ∧ 0 < C ∧ a-b = C ∧ a.Coprime b ∧
      a ≤ 12*C ∧ b ≤ 12*C ∧ x+y ≤ 12*C ∧
      a.primeFactors ⊆ Nat.primesLE (2*B) ∧ b.primeFactors ⊆ Nat.primesLE (2*B) ∧
      ∀ p ∈ C.primeFactors, p ≤ 4*B := by
  have hd : 4 ∣ y := (by decide : 4 ∣ 2^12).trans hy2
  have hy := hy0
  have hx := ho.pos
  let d := (3*(x+y/2)).gcd (x+y)
  have hd3 : d ∣ 3 := common_adjacent hc (by omega)
  have hdp := Nat.pos_of_dvd_of_pos hd3 (by decide : 0 < 3)
  have hdl := Nat.le_of_dvd (by decide : 0 < 3) hd3
  obtain ⟨a,b,hcop,ha,hb'⟩ := Nat.exists_coprime (3*(x+y/2)) (x+y)
  change 3*(x+y/2) = a*d at ha
  change x+y = b*d at hb'
  have hne : b < a := Nat.lt_of_mul_lt_mul_right (show b*d < a*d by omega)
  have hb0 : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*d by omega)
  have ha0 := hb0.trans hne
  let C := a-b
  have hc0 : 0 < C := Nat.sub_pos_of_lt hne
  have he : 2*(x+y/4) = C*d := by
    unfold C
    rw [Nat.sub_mul]
    omega
  have h1 : 2*(x+y/4) ≤ C*3 := he.le.trans (Nat.mul_le_mul_left _ hdl)
  have h2 : a ≤ 3*(x+y/2) := by rw [ha]; exact Nat.le_mul_of_pos_right _ hdp
  have h3 : b ≤ x+y := by rw [hb']; exact Nat.le_mul_of_pos_right _ hdp
  refine ⟨a,b,C,ha0,hb0,hc0,rfl,hcop,by omega,by omega,by omega,?_,?_,?_⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show a ∣ 3*(x+y/2) from ⟨_,ha⟩)
    refine Nat.mem_primesLE.mpr ⟨?_,hp'⟩
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 3) hh).trans (by omega)
    · have ht := cb 1 (by decide) p hp' (by simpa using hh)
      simp only [pow_one] at ht
      omega
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show b ∣ x+y from ⟨_,hb'⟩)
    have ht := cb 0 (by decide) p hp' (by simpa using hp0)
    simp only [pow_zero,mul_one] at ht
    exact Nat.mem_primesLE.mpr ⟨by omega,hp'⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp0 := (Nat.dvd_of_mem_primeFactors hp).trans (show C ∣ 2*(x+y/4) from ⟨_,he⟩)
    rcases hp'.dvd_mul.mp hp0 with hh|hh
    · exact (Nat.le_of_dvd (by decide : 0 < 2) hh).trans (by omega)
    · have ht := cb 2 (by decide) p hp' (by norm_num; exact hh)
      norm_num at ht
      omega

end

theorem strong (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ n < m*m ∧ (m+n) ∣ m.totient * n.totient := by
  apply reduce_to_squarefree
  intro m hm hs
  by_contra bad
  have hh : 2*m.totient ≤ m+2 := le_of_not_gt fun h => bad (parity_trial m hm h)
  have hcommon : ∀ g : ℕ, g ∣ m → g ∣ m.totient → g.totient*m.totient ≤ m :=
    fun _ hgm hgf => le_of_not_gt fun h => bad (common_trial (by omega) hgm hgf h)
  have shifts : ∀ g d q : ℕ, g ∣ m → g ∣ m.totient → 0 < d → q.Prime →
      g.Coprime q → g.Coprime d → q.Coprime d →
      q ∣ d*m+g.totient*m.totient → d ∣ (q-1)*(g.totient*m.totient) →
      (q-1)*(g.totient*m.totient) ≤ d*m := by
    intro g d q hgm hgf hd hp hc hgd hqd hdiv hdvd
    obtain ⟨w, hw⟩ := hdvd
    by_contra! h
    rw [hw] at h
    have hg : 0 < g := Nat.pos_of_dvd_of_pos hgm (by omega)
    exact bad (shift_trial hm hh hd hg hgm hgf (hcommon g hgm hgf) hp hc hgd hqd
      hdiv hw.symm (Nat.lt_of_mul_lt_mul_left h))
  obtain ⟨x,y,hx,hy,hcop,hxy,high,many,cyc,lower,chain⟩ :=
    h1 m hm hs hh (fun h hd => bad (four_trial hm h hd)) hcommon shifts
  have hodd : 2 ∉ x.primeFactors := fun ht =>
    hx.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
  apply (not_lt.mpr lower)
  apply h4 _ (fun p hp => Nat.prime_of_mem_primeFactors hp) hodd cyc
  apply h3 x y hx hy hcop hxy high many cyc chain
  intro B L hb hl hB hp hn
  obtain ⟨a,b,C,ha,hb',hc,he,hco,ha',hb'',hsz,hA,hB',hC⟩ :=
    odd_smooth_frame hx hcop hy high (chain B hB) hb hxy
  refine ⟨C,hc,hsz,h2 L (2*B) a b C hl (by omega) hp
    (by push_cast; linarith) ha hb' hc he hco ha' hb'' hA hB' ?_⟩
  intro p hp'
  exact le_trans (by exact_mod_cast hC p hp' : (p:ℝ) ≤ 4*B) hn

theorem main : H1 → H2 → H3 → H4 → (∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n) := by
  intro h1 h2 h3 h4 m hm
  obtain ⟨n,hn,_,hd⟩ := strong h1 h2 h3 h4 m hm
  exact ⟨n,hn,hd⟩

end OMA.R_mo_303516_R3

/-! Verify all four exact step statements using the modular proof. -/
namespace Sun303516.StepAudit
open Finset Real Analytic Sun303516.Height OMA.R_mo_303516_R3

theorem first : OMA.R_mo_303516_R3.H1 := by
  intro m hm hs hh hf hc ht
  have h : Obstruction m := ⟨hm,hs,hh,hf,hc,ht⟩
  obtain ⟨g,x,y,u⟩ := h.amplify
  refine ⟨x,y,u.xo,u.py,u.cop,u.y_le,u.twelve,u.many,u.cyc.avoids,u.four_le,?_⟩
  intro B hB
  exact (u.normal_chain hB (Or.inl le_rfl) (by decide : 2 < 12)).bounds

theorem second : OMA.R_mo_303516_R3.H2 := by
  intro L N a b C hl hn hl' hn' ha hb hc hxy hq ha' hb' hxs hys hcs
  exact Height.primitive_difference Height.certified hl hn hl' hn' ha hb hc hxy hq ha' hb' hxs hys hcs


structure Frame (x y : ℕ) : Prop where
  xo : Odd x
  py : 0 < y
  cyc : CyclicSet x.primeFactors
  twelve : 2^12 ∣ y
  many : 2^x.primeFactors.card ∣ 2*y
  chain : ∀ {B : ℕ}, 2*D x.primeFactors+2 ≤ B → Chain B 12 2 x y
  height : ∀ {B : ℕ} {L : ℝ}, 3 ≤ B → 28 ≤ L → 2*D x.primeFactors+2 ≤ B →
    ((Nat.primesLE (2*B)).card:ℝ) ≤ L → (4:ℝ)*B ≤ 12*L →
      ∃ C : ℕ, 0 < C ∧ x+y ≤ 12*C ∧ Height.bound C < Height.guard L

variable {x y w b B E P : ℕ} {L : ℝ}
theorem Frame.high (h : Frame x y) (hw : w ≤ 12 ∨ w+1 ≤ x.primeFactors.card) : 2^w ∣ y := by
  rcases hw with hw|hw
  · exact (Nat.pow_dvd_pow 2 hw).trans h.twelve
  · have hd := (Nat.pow_dvd_pow 2 hw).trans h.many
    rw [pow_succ',Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
    exact hd

theorem gap_contra (h : Frame x y) (hs : Separated P b E)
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

theorem Frame.limit (h : Frame x y)
    (hb : 3 ≤ B) (hl : 28 ≤ L) (hB : 2*D x.primeFactors+2 ≤ B)
    (hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L) (hn : (4:ℝ)*B ≤ 12*L)
    (he : Height.guard L ≤ E*log 2) (hs : Separated (2*B) b E) :
    x.primeFactors.card < b+4 := by
  obtain ⟨C,hc,hd,hu⟩ := h.height hb hl hB hp hn
  have ch := h.chain hB
  apply gap_contra h hs
  · simpa using shift_box ch hc hd hu he (by decide : 0 ≤ 1)
  · simpa using shift_box ch hc hd hu he (by decide : 1 ≤ 1)

theorem Frame.product_lt (h : Frame x y) :
    D x.primeFactors < 140 := by
  by_contra! hu
  let r := D x.primeFactors
  change 140 ≤ r at hu
  let B := ⌊2*r⌋₊ + 3
  let L := 8*r/7
  have hl : 28 ≤ L := by unfold L; linarith
  have hb : 3 ≤ B := by unfold B; omega
  have hb' : 2*r+2 ≤ (B:ℝ) := by
    unfold B
    push_cast
    linarith [Nat.lt_floor_add_one (2*r)]
  have hbu : (B:ℝ) ≤ 2*r+3 := by
    unfold B
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*r)]
  have hn : 4*(B:ℝ) ≤ 12*L := by unfold L; linarith
  have hp : ((Nat.primesLE (2*B)).card:ℝ) ≤ L := by
    apply (primes_bound _).trans
    push_cast
    unfold L
    linarith
  obtain ⟨C,hc,hx,he⟩ := h.height hb hl hb' hp hn
  have hgd : Height.guard L ≤ 3*r^2/10-10 := by
    unfold Height.guard L
    nlinarith
  have hfar : exp (3*r^2/10-10) < (x.primeFactors.card:ℝ) := h.cyc.large_tail hu
  exact (not_le.mpr hfar) ((height_card hc h.xo.pos hx).trans (exp_le_exp.mpr (he.le.trans hgd)))

theorem Frame.wide (h : Frame x y) (hs : Separated 564 655360 5240) :
    x.primeFactors.card < 655360+4 := by
  have hr := h.product_lt
  have hp : (Nat.primesLE 564).card ≤ 103 := by decide +kernel
  exact h.limit (B:=282) (by decide) (L:=103) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=5240) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs

theorem Frame.middle (h : Frame x y) (hs : Separated 564 655360 5240)
    (hs' : Separated 96 36864 1365) : x.primeFactors.card < 36864+4 := by
  have hr := CyclicSmall h.cyc (h.wide hs)
  have hp : (Nat.primesLE 96).card ≤ 28 := by decide +kernel
  exact h.limit (B:=48) (by decide) (L:=28) (by norm_num)
    (by push_cast; linarith) (by exact_mod_cast hp) (by norm_num)
    (E:=1365) (by unfold Height.guard; norm_num; linarith [log_two_gt_d9]) hs'


theorem third : OMA.R_mo_303516_R3.H3 := by
  intro x y hx hy hc _hyx hd hm hav hq hb
  have hs : CyclicSet x.primeFactors :=
    ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
      fun h => hx.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h), hav⟩
  have u : Frame x y := ⟨hx,hy,hs,hd,hm,
    fun {B} hB => ⟨hy,hx,hc,hd,hq B hB⟩,fun {B L} => hb B L⟩
  exact u.middle Wide.separation Middle.separation

theorem fourth : OMA.R_mo_303516_R3.H4 := by
  intro S hp h2 ha hk
  exact Mask.finite_product ⟨hp,h2,ha⟩ hk

theorem closed : ∀ m : ℕ, 6 < m → ∃ n : ℕ, 0 < n ∧ (m + n) ∣ Nat.totient m * Nat.totient n :=
  OMA.R_mo_303516_R3.main first second third fourth

end Sun303516.StepAudit

#print axioms Sun303516.StepAudit.first
#print axioms Sun303516.StepAudit.second
#print axioms Sun303516.StepAudit.third
#print axioms Sun303516.StepAudit.fourth
#print axioms Sun303516.StepAudit.closed
