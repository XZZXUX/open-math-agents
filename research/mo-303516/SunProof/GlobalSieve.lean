import SunProof.LocalSieve

/-! Pass from one prime to all squarefree moduli. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {A S U : Finset ℕ} {p d z a b : ℕ}

def reduced (d : ℕ) := (range d).filter (fun a => a.Coprime d)

theorem reduced_iff : a ∈ reduced d ↔ a < d ∧ a.Coprime d := by
  simp [reduced]

theorem reduced_one : reduced 1 = {0} := by
  ext a
  simp [reduced_iff]

def liftFrac (p d : ℕ) (u : ℕ × ℕ) := (u.1*p + u.2*d)%(p*d)

theorem units_iff : b ∈ unitsPrime p ↔ b ≠ 0 ∧ b < p := by
  simp [unitsPrime]

theorem liftFrac_mem (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    {u : ℕ × ℕ} (hu : u ∈ reduced d ×ˢ unitsPrime p) :
    liftFrac p d u ∈ reduced (p*d) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨ha,hca⟩ := reduced_iff.mp ha
  obtain ⟨hb0,hb⟩ := units_iff.mp hb
  have hcb : u.2.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb)).symm
  have h : (u.1*p+u.2*d).Coprime (p*d) := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [add_comm,Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hcb,hpd.symm⟩
    · rw [Nat.coprime_add_mul_right_left,Nat.coprime_mul_iff_left]
      exact ⟨hca,hpd⟩
  rw [← Nat.mod_add_div (u.1*p+u.2*d) (p*d),Nat.coprime_add_mul_left_left] at h
  exact reduced_iff.mpr ⟨Nat.mod_lt _ (Nat.mul_pos hp.pos hd),h⟩

theorem liftFrac_inj (hpd : p.Coprime d) :
    Set.InjOn (liftFrac p d) ↑(reduced d ×ˢ unitsPrime p) := by
  intro u hu v hv he
  have heq : u.1*p + u.2*d ≡ v.1*p + v.2*d [MOD p*d] := he
  have hd := heq.of_dvd (dvd_mul_left d p)
  have hp := heq.of_dvd (dvd_mul_right p d)
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hd
  rw [add_comm (u.1*p),add_comm (v.1*p)] at hp
  simp only [Nat.ModEq,Nat.add_mul_mod_self_right] at hp
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨hc,hf⟩ := mem_product.mp hv
  exact Prod.ext
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.1) (b:=v.1) hpd.symm hd).eq_of_lt_of_lt
      (reduced_iff.mp ha).1 (reduced_iff.mp hc).1)
    ((Nat.ModEq.cancel_right_of_coprime (a:=u.2) (b:=v.2) hpd hp).eq_of_lt_of_lt
      (units_iff.mp hb).2 (units_iff.mp hf).2)

theorem liftFrac_F (hp : 0 < p) (hd : 0 < d) (A : Finset ℕ) (u : ℕ × ℕ) :
    F A ((u.1:ℝ)/d+(u.2:ℝ)/p) = F A ((↑(liftFrac p d u):ℝ)/(↑(p*d):ℝ)) := by
  have he : (u.1:ℝ)/d+(u.2:ℝ)/p = (↑(u.1*p+u.2*d):ℝ)/(↑(p*d):ℝ) := by
    push_cast; field_simp
  rw [he,frac_mod _ _ (Nat.mul_pos hp hd),phase_period_F]
  rfl

def misses (A S : Finset ℕ) (p : ℕ) :=
  (∀ n ∈ A, ¬ p ∣ n) ∧ (p ∈ S → ∀ n ∈ A, 1 ≤ n ∧ ¬ p ∣ n-1)

theorem local_step (hp : Nat.Prime p) (hd : 0 < d) (hpd : p.Coprime d)
    (h2 : 2 ∉ S) (h : misses A S p) :
    factor S p * (∑ a ∈ reduced d, ‖F A ((a:ℝ)/d)‖^2) ≤
    ∑ a ∈ reduced (p*d), ‖F A ((a:ℝ)/(↑(p*d):ℝ))‖^2 := by
  have hsub : ((reduced d ×ˢ unitsPrime p).image (liftFrac p d)) ⊆ reduced (p*d) :=
    image_subset_iff.mpr fun _ hu => liftFrac_mem hp hd hpd hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  rw [sum_image (liftFrac_inj hpd),mul_sum,sum_product]
  refine sum_le_sum fun a ha => ?_
  exact (local_sieve ((a:ℝ)/d) hp h2 h.1 h.2).trans (sum_le_sum fun b hb => by
    rw [← liftFrac_F hp.pos hd])

theorem many_steps (h : Primes U) (h2 : 2 ∉ S) (hm : ∀ p ∈ U, misses A S p) :
    weight S U * (A.card:ℝ)^2 ≤ ∑ a ∈ reduced (base U), ‖F A ((a:ℝ)/(base U:ℝ))‖^2 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [weight,base,reduced_one,F,phase_zero]
  | @insert p U he ih =>
    have hp := h p (mem_insert_self p U)
    have hu : Primes U := h.sub (subset_insert _ _)
    have hpd : p.Coprime (base U) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (hu q hq)).mpr (by rintro rfl; contradiction))
    have hs := ih hu (fun q hq => hm q (mem_insert_of_mem hq))
    rw [show weight S (insert p U) = factor S p * weight S U by rw [weight,prod_insert he,weight],
        show base (insert p U) = p * base U by rw [base,prod_insert he,base],mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (factor_pos h2 hp).le).trans
      (local_step hp hu.base_pos hpd h2 (hm p (mem_insert_self p U)))

abbrev Index := (_ : Finset ℕ) × ℕ
def indices (z : ℕ) : Finset Index := (supports z).sigma fun U => reduced (base U)
def freq (i : Index) : ℝ := (i.2:ℝ) / (base i.1:ℝ)

theorem index_iff {i : Index} :
    i ∈ indices z ↔ (Primes i.1 ∧ base i.1 ≤ z) ∧ i.2 < base i.1 ∧ i.2.Coprime (base i.1) := by
  rw [indices,mem_sigma,support_iff,reduced_iff]

theorem sieve_lower (h2 : 2 ∉ S) (hm : ∀ p ∈ Nat.primesLE z, misses A S p) :
    G S z * (A.card:ℝ)^2 ≤ ∑ i ∈ indices z, ‖F A (freq i)‖^2 := by
  rw [G,sum_mul,indices,sum_sigma]
  refine sum_le_sum fun U hu => many_steps (support_iff.mp hu).1 h2 ?_
  exact fun p hp => hm p (mem_powerset.mp (mem_filter.mp hu).1 hp)

end Sun303516.Analytic
