import SunProof.HeightCap
import SunProof.HeightFactors
import AbcResearch.Baker.LinearPadicBaker

/-! The only link to the external explicit theorem. -/
noncomputable section
namespace Sun303516.Height
open AbcResearch

theorem certified : Estimate := by
  intro L u n p B q a b hl hu hn hn' hp hp' hi hq hq' hno hB hB' ha hb he
  have hv := linear_padic_n_log_baker hn hp hi hq hno hB ha hb he
  obtain ⟨h1,h2⟩ := exp_budget hl hn' hq hq'
  exact hv.trans (full_cap hl hu hn' (Nat.cast_nonneg p) hp' (Nat.cast_nonneg B) hB' h1 h2)

end Sun303516.Height
#print axioms Sun303516.Height.certified
