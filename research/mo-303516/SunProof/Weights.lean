import SunProof.Mertens

/-!
The lower bound on the sieve denominator. For each a b ≤ z with b
supported on S, group the weight 1/(ab) by the support of ab. Dividing
out each forced prime once is enough for an upper bound on a group.
-/
noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {N z : ℕ} {P S U Q : Finset ℕ}

theorem reciprocal_smooth (h : Primes S) (N : ℕ) :
    ∑ n ∈ smooth S N, 1/(n:ℝ) ≤ D S := by
  by_cases hn : N = 0
  · simpa [hn,smooth] using (D_pos h).le
  let a := ∑ n ∈ smooth S N, 1/(n:ℝ)
  let b := ∑ n ∈ smooth S N, log n/(n:ℝ)
  have hmain (t : ℝ) (ht : log N ≤ t) : t * (a - D S) ≤ b := by
    have hw := W_ratio (P:=∅) h (empty_subset S) ht
    rw [W_empty (Nat.pos_of_ne_zero hn), show D ∅ = 1 by simp [D],mul_one] at hw
    have hE : W S N t = t*a-b := by
      unfold W a b
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [hE] at hw
    linarith
  change a ≤ D S
  by_contra! he
  have he' := sub_pos.mpr he
  have hh := hmain (max (log N) ((b+1)/(a-D S))) (le_max_left ..)
  have ha := (div_le_iff₀ he').mp (le_max_right (log N) ((b+1)/(a-D S)))
  linarith

theorem log_harmonic (N : ℕ) : log (N+1:ℕ) ≤ ∑ n ∈ Icc 1 N, 1/(n:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hq : 0 < (↑(n+1:ℕ):ℝ) := by positivity
    have hr : 0 < (↑(n+1+1:ℕ):ℝ) := by positivity
    have hd : log (n+1+1:ℕ) - log (n+1:ℕ) ≤ 1 / (↑(n+1:ℕ):ℝ) := by
      rw [← log_div hr.ne' hq.ne']
      apply le_trans (log_le_sub_one_of_pos (div_pos hr hq)) _
      push_cast
      field_simp
      linarith
    exact (sub_le_iff_le_add'.mp hd).trans (add_le_add_left ih _)

abbrev Pair := (_ : ℕ) × ℕ
def pairs (S : Finset ℕ) (z : ℕ) : Finset Pair :=
  (smooth S z).sigma (fun b => Icc 1 (z/b))

theorem mem_pairs {a : Pair} :
    a ∈ pairs S z ↔ 0 < a.1 ∧ 0 < a.2 ∧ a.2*a.1 ≤ z ∧ a.1.primeFactors ⊆ S := by
  rw [pairs,mem_sigma,mem_smooth,mem_Icc]
  constructor
  · rintro ⟨⟨h1,_,h3⟩,h2,h4⟩
    exact ⟨h1,h2,(Nat.le_div_iff_mul_le h1).mp h4,h3⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,(Nat.le_mul_of_pos_left _ h2).trans h3,h4⟩,h2,(Nat.le_div_iff_mul_le h1).mpr h3⟩

def pairWt (a : Pair) : ℝ := 1/(↑a.2*(a.1:ℝ))

theorem W_pairs (S : Finset ℕ) (z : ℕ) :
    W S z (log z) ≤ ∑ a ∈ pairs S z, pairWt a := by
  rw [W,pairs,sum_sigma]
  apply sum_le_sum
  intro b hb
  obtain ⟨h1,h2,_⟩ := mem_smooth.mp hb
  have hbp : (0:ℝ) < b := by positivity
  have hz : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hle : (z:ℝ) / b ≤ ↑(z/b+1:ℕ) := by
    rw [div_le_iff₀ hbp]
    exact_mod_cast (show z ≤ (z/b+1)*b by
      rw [add_mul,one_mul]
      exact (Nat.lt_div_mul_add (a:=z) h1).le)
  have hlog := (log_le_log (div_pos hz hbp) hle).trans (log_harmonic (z/b))
  rw [log_div hz.ne' hbp.ne'] at hlog
  apply le_trans (div_le_div_of_nonneg_right hlog hbp.le)
  rw [Finset.sum_div]
  exact le_of_eq (sum_congr rfl (fun i _ => by simp only [pairWt]; ring))

def base (U : Finset ℕ) := ∏ p ∈ U, p
def supports (z : ℕ) := (Nat.primesLE z).powerset.filter (fun U => base U ≤ z)

theorem Primes.base_pos (h : Primes U) : 0 < base U :=
  Finset.prod_pos fun p hp => (h p hp).pos

theorem support_iff : U ∈ supports z ↔ Primes U ∧ base U ≤ z := by
  rw [supports, mem_filter,mem_powerset]
  exact ⟨fun hh => ⟨(all_prime z).sub hh.1,hh.2⟩,fun ⟨h,hb⟩ =>
    ⟨fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd h.base_pos (Finset.dvd_prod_of_mem (fun t => t) hp)).trans hb,h p hp⟩,hb⟩⟩

def radPair (a : Pair) := (a.2*a.1).primeFactors

theorem pair_support (S : Finset ℕ) (z : ℕ) : ∀ a ∈ pairs S z, radPair a ∈ supports z := by
  intro a ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  rw [support_iff]
  exact ⟨fun _ hp => Nat.prime_of_mem_primeFactors hp,
    (Nat.le_of_dvd (Nat.mul_pos h2 h1) (Nat.prod_primeFactors_dvd _)).trans h3⟩

theorem pair_subsupport (S U : Finset ℕ) (z : ℕ) :
    ∀ a ∈ (pairs S z).filter (fun a => radPair a = U), a.1.primeFactors ∈ (U ∩ S).powerset := by
  intro a ha
  obtain ⟨ha,h⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,_,h3⟩ := mem_pairs.mp ha
  rw [mem_powerset,subset_inter_iff,← h,radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  exact ⟨subset_union_right, h3⟩

def liftPair (U Q : Finset ℕ) (a : Pair) : ℕ × ℕ :=
  (a.2/base (U \ Q), a.1/base Q)

def depairs (S U Q : Finset ℕ) (z : ℕ) :=
  ((pairs S z).filter (fun a => radPair a = U)).filter (fun a => a.1.primeFactors = Q)

theorem quotient_smooth {a b : ℕ} (ha : 0 < a) (hz : a ≤ z) (hd : b ∣ a)
    (hs : a.primeFactors ⊆ S) : a/b ∈ smooth S z := by
  have hb := Nat.pos_of_dvd_of_pos hd ha
  exact mem_smooth.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hb,(Nat.div_le_self _ _).trans hz,
    (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) ha.ne').trans hs⟩

theorem liftPair_spec {a : Pair} (ha : a ∈ depairs S U Q z) :
    liftPair U Q a ∈ smooth U z ×ˢ smooth Q z ∧
    base (U \ Q)*(liftPair U Q a).1 = a.2 ∧ base Q*(liftPair U Q a).2 = a.1 := by
  obtain ⟨ha,hq⟩ := mem_filter.mp ha
  obtain ⟨ha,hu⟩ := mem_filter.mp ha
  obtain ⟨h1,h2,h3,_⟩ := mem_pairs.mp ha
  subst U Q
  rw [radPair,Nat.primeFactors_mul h2.ne' h1.ne']
  have hsub : (a.2.primeFactors ∪ a.1.primeFactors) \ a.1.primeFactors ⊆ a.2.primeFactors := by
    intro t ht
    exact (mem_union.mp (mem_sdiff.mp ht).1).resolve_right (mem_sdiff.mp ht).2
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun i => i) hsub).trans
    (Nat.prod_primeFactors_dvd a.2)
  have he := Nat.prod_primeFactors_dvd a.1
  exact ⟨mem_product.mpr ⟨quotient_smooth h2 ((Nat.le_mul_of_pos_right _ h1).trans h3) hd
    subset_union_left, quotient_smooth h1 ((Nat.le_mul_of_pos_left _ h2).trans h3) he (Subset.refl _)⟩,
    Nat.mul_div_cancel' hd,Nat.mul_div_cancel' he⟩

theorem group_bound (h : Primes U) (hq : Q ⊆ U) (S : Finset ℕ) (z : ℕ) :
    (∑ a ∈ depairs S U Q z, pairWt a) ≤ D U * D Q / (base U:ℝ) := by
  let f : ℕ × ℕ → ℝ := fun v => (1/(v.1:ℝ)) * (1/(v.2:ℝ)) / (base U:ℝ)
  have hv : Set.InjOn (liftPair U Q) (depairs S U Q z) := by
    intro a ha b hb he
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    obtain ⟨_,hb1,hb2⟩ := liftPair_spec hb
    rw [he] at ha1 ha2
    exact Sigma.ext (ha2.symm.trans hb2) (heq_of_eq (ha1.symm.trans hb1))
  have hw (a : Pair) (ha : a ∈ depairs S U Q z) : pairWt a = f (liftPair U Q a) := by
    obtain ⟨_,ha1,ha2⟩ := liftPair_spec ha
    have he : a.2*a.1 = (liftPair U Q a).1 * (liftPair U Q a).2 * base U := by
      calc
        _ = (base (U \ Q)*(liftPair U Q a).1) * (base Q*(liftPair U Q a).2) :=
          congrArg₂ Nat.mul ha1.symm ha2.symm
        _ = _ := by rw [mul_mul_mul_comm,show base (U \ Q) * base Q = base U from prod_sdiff hq,mul_comm]
    rw [pairWt,← Nat.cast_mul,he]
    dsimp only [f]
    push_cast
    ring
  have hsub : (depairs S U Q z).image (liftPair U Q) ⊆ smooth U z ×ˢ smooth Q z := by
    intro x h'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h'
    exact (liftPair_spec ha).1
  calc
    _ = ∑ v ∈ (depairs S U Q z).image (liftPair U Q), f v := by
      rw [sum_image hv]; exact sum_congr rfl hw
    _ ≤ ∑ v ∈ smooth U z ×ˢ smooth Q z, f v := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp only [f]; positivity)
    _ = (∑ i ∈ smooth U z, 1/(i:ℝ)) * (∑ i ∈ smooth Q z, 1/(i:ℝ)) / (base U:ℝ) := by
      rw [sum_product,sum_mul,sum_div]
      exact sum_congr rfl fun i _ => by rw [mul_sum,sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (reciprocal_smooth h z)
        (reciprocal_smooth (h.sub hq) z) (sum_nonneg fun _ _ => by positivity) (D_pos h).le)
        (by positivity)

def factor (S : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ S then 2/((p:ℝ)-2) else 1/((p:ℝ)-1)
def weight (S U : Finset ℕ) := ∏ p ∈ U, factor S p
def G (S : Finset ℕ) (z : ℕ) := ∑ U ∈ supports z, weight S U

theorem factor_pos (h : 2 ∉ S) {p : ℕ} (hp : Nat.Prime p) : 0 < factor S p := by
  unfold factor
  split
  next he =>
    have hgt : (2:ℝ) < p := by
      have := hp.two_le
      exact_mod_cast (show 2 < p from lt_of_le_of_ne this (fun e => h (e.symm ▸ he)))
    exact div_pos (by norm_num) (by linarith)
  next =>
    have := prime_one hp
    exact div_pos (by norm_num) (by linarith)

theorem weight_bound (h : Primes U) (h2 : 2 ∉ S) :
    ∑ Q ∈ (U ∩ S).powerset, D U * D Q / (base U:ℝ) ≤ weight S U := by
  have hsum : (∑ Q ∈ (U ∩ S).powerset, D Q) = ∏ p ∈ U,
        (if p ∈ S then 1+(p:ℝ)/(p-1:ℝ) else 1) := by
    rw [← Finset.prod_filter,show U.filter (· ∈ S) = U ∩ S by ext; simp,Finset.prod_one_add]
    rfl
  rw [← sum_div,← mul_sum,hsum,weight,D,base,Nat.cast_prod,← Finset.prod_mul_distrib,
    ← Finset.prod_div_distrib]
  have hn (p : ℕ) (hp : p ∈ U) : 0 < (p:ℝ)-1 := sub_pos.mpr (prime_one (h p hp))
  apply prod_le_prod
  · intro p hp
    have := hn p hp
    split <;> positivity
  · intro p hp
    have hlo := prime_one (h p hp)
    have hpos : (0:ℝ) < p := by linarith
    have h1 := hn p hp
    unfold factor
    split
    next hs =>
      have hn' : p ≠ 2 := fun he => h2 (he ▸ hs)
      have hg : (2:ℝ) < p := by
        have := (h p hp).two_le
        exact_mod_cast (show 2 < p by omega)
      have h3 : 0 < (p:ℝ)-2 := by linarith
      field_simp
      nlinarith
    · field_simp
      exact le_rfl

theorem W_le_G (h2 : 2 ∉ S) (z : ℕ) : W S z (log z) ≤ G S z := by
  apply le_trans (W_pairs S z)
  rw [G,← sum_fiberwise_of_maps_to (g:=radPair) (pair_support S z)]
  apply sum_le_sum
  intro U hU
  have h := (support_iff.mp hU).1
  rw [← sum_fiberwise_of_maps_to (g:=fun a : Pair => a.1.primeFactors) (pair_subsupport S U z)]
  apply le_trans _ (weight_bound h h2)
  apply sum_le_sum
  intro Q hQ
  exact group_bound h ((mem_powerset.mp hQ).trans inter_subset_left) S z

theorem G_lower (hs : S ⊆ Nat.primesLE N) (h2 : 2 ∉ S) (hz : z ≤ N) (hN : 0 < N) :
    (log z)^2 * D S ≤ 4 * (log N + 5) * G S z := by
  have hp := all_prime N
  have hD := D_pos (hp.sub hs)
  have hD' := D_pos hp
  have h0 := W_all_lower hz
  have h1 := W_ratio (N:=z) hp hs le_rfl
  have hw := W_le_G h2 z
  have h' := (mul_le_mul_of_nonneg_right h0 hD.le).trans (h1.trans
    (mul_le_mul_of_nonneg_right hw hD'.le))
  have hg : 0 ≤ G S z := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) h') hD'
  linarith only [h',mul_le_mul_of_nonneg_left (product_all hN) hg]

end Sun303516.Analytic
#print axioms Sun303516.Analytic.G_lower
