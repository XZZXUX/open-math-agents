import SunProof.ExpCount
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Partial summation by finite induction. Subtract the simple terminal
term from the product. At a prime it jumps down; between primes the
derivative is controlled by the counting estimate. -/
noncomputable section
namespace Sun303516.Analytic
open Finset Real

variable {S : Finset ℕ} {L T t : ℝ}

def budget (t : ℝ) := 25 + 17 * (log (t-5) - log 15 + 10/15 - 10/(t-5))

def damped (S : Finset ℕ) (t : ℝ) := D S - (S.card:ℝ) * D S * exp (-t)

theorem budget_deriv (ht : 20 ≤ t) : HasDerivAt budget (17*(t+5)/(t-5)^2) t := by
  have ht5 : t-5 ≠ 0 := by linarith
  have hh : HasDerivAt (fun u : ℝ => u-5) 1 t := (hasDerivAt_id' _).sub_const _
  have h1 := (hh.log ht5).sub_const (log 15)
  have h2 := (hasDerivAt_const t (10:ℝ)).div hh ht5
  convert (((h1.add_const (10/15)).sub h2).const_mul (17:ℝ)).const_add (25:ℝ) using 1
  all_goals first | rfl | (field_simp; ring)

theorem damped_deriv (S : Finset ℕ) (t : ℝ) :
    HasDerivAt (damped S) ((S.card:ℝ)*D S*exp (-t)) t := by
  have hh : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' _).neg
  convert ((hh.exp.const_mul ((S.card:ℝ)*D S)).const_sub (D S)) using 1
  all_goals first | rfl | simp | ring

theorem CyclicSet.interpolate (h : CyclicSet S) (hL : 20 ≤ L) (hT : L ≤ T)
    (hs : ∀ p ∈ S, log p ≤ L) (hb : damped S L ≤ budget L) :
    damped S T ≤ budget T := by
  let f := fun u => budget u - damped S u
  let g := fun u => 17*(u+5)/(u-5)^2 - (S.card:ℝ)*D S*exp (-u)
  have hd (u : ℝ) (hu : u ∈ Set.Ici L) : HasDerivAt f (g u) u :=
    (budget_deriv (hL.trans hu)).sub (damped_deriv S u)
  have hm : MonotoneOn f (Set.Ici L) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Ici L)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have hlu : L ≤ u := interior_subset hu
      exact sub_nonneg.mpr (h.count_neg_exp (hL.trans hlu) (fun p hp => (hs p hp).trans hlu))
  have ht := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
  exact sub_nonneg.mp ((sub_nonneg.mpr hb).trans ht)

theorem no_up_jump (h : Primes S) {p : ℕ} (hp : Nat.Prime p) (hn : p ∉ S) :
    damped (insert p S) (log p) ≤ damped S (log p) := by
  have he : D (insert p S) = (p:ℝ)/(p-1:ℝ)*D S := by rw [D,prod_insert hn,D]
  have hpp := prime_one hp
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hd := D_pos h
  rw [damped,damped,he,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,exp_neg,exp_log hp0]
  field_simp
  nlinarith only [show 0 ≤ (S.card:ℝ)*D S by positivity]

theorem CyclicSet.at_twenty (h : CyclicSet S) (hs : ∀ p ∈ S, log p ≤ 20) :
    damped S 20 ≤ budget 20 := by
  have hn : 0 ≤ (20:ℝ) := by norm_num
  have h1 := h.D_le ((bounded_iff h.primes).mpr hs) (cutoff_pos hn)
  have h2 := log_cutoff hn
  have h3 : budget 20 = 25 := by norm_num [budget]
  rw [h3,damped]
  have hd := D_pos h.primes
  exact (sub_le_self _ (by positivity)).trans (by linarith)

theorem CyclicSet.damped_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : damped S t ≤ budget t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    have hu : ∀ p ∈ (∅:Finset ℕ), log p ≤ 20 := by simp
    exact h.interpolate le_rfl ht hu (h.at_twenty hu)
  | insert p S hm ih =>
    have hn : p ∉ S := fun he => lt_irrefl _ (hm p he)
    have h0 := h.primes p (mem_insert_self ..)
    have h1 := h.sub (subset_insert p S)
    have hb : ∀ q ∈ S, log q ≤ log p := by
      intro q hq
      exact log_le_log (by exact_mod_cast (h1.primes q hq).pos) (by exact_mod_cast (hm q hq).le)
    have hmax : ∀ q ∈ insert p S, log q ≤ log p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|he
      · exact le_rfl
      · exact hb q he
    rcases le_total (log p) 20 with hp|hp
    · have hv := fun q hq => (hmax q hq).trans hp
      exact h.interpolate le_rfl ht hv (h.at_twenty hv)
    · exact h.interpolate hp (hs p (mem_insert_self ..)) hmax
        ((no_up_jump h1.primes h0 hn).trans (ih h1 hp hb))

theorem CyclicSet.product_le (h : CyclicSet S) (ht : 20 ≤ t)
    (hs : ∀ p ∈ S, log p ≤ t) : D S ≤ 37 + 17 * log (t/15) := by
  have hn : 0 < t-5 := by linarith
  have hd := h.damped_le ht hs
  have hc := h.count_neg_exp ht hs
  have hlog : log (t-5) ≤ log t := log_le_log hn (by linarith)
  have hr : 17*(t+5)/(t-5)^2 ≤ 17*(10/(t-5)) := by
    field_simp
    linarith
  rw [log_div (by linarith : t ≠ 0) (by norm_num)]
  unfold damped budget at hd
  linarith

end Sun303516.Analytic
#print axioms Sun303516.Analytic.CyclicSet.product_le
