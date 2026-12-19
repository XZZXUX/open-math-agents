import SunProof.ExpCount

/-! Uniform real-variable estimates for the explicit p-adic bound.
L is an upper bound for the number of primes. All primes in the
calculation are at most 12L. Put u = log(2 log(12C)). -/
noncomputable section
namespace Sun303516.Height
open Real Finset Analytic

def guard (L : ℝ) := 33*L + L^2/50
def d (L : ℝ) := 7 + L/150
def α (L : ℝ) := 2 + L/1000
def β (L u : ℝ) := 9 + L/150 + u/L/40
def rate (L u : ℝ) := (54+24*L)*(7/10) + d L + L*α L + (5+L)*β L u

variable {L u y : ℝ}

theorem log_small {x : ℝ} {n : ℕ} (hx : 0 < x) (hn : x ≤ (27/10:ℝ)^n) :
    log x ≤ n := (log_le_iff_le_exp hx).mpr (hn.trans (exp_nat_lower n))

theorem log_slope {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + x/a - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  linarith

theorem log_base (hl : 28 ≤ L) : log L ≤ 5 + L/150 := by
  have h := log_small (x:=150) (n:=6) (by norm_num) (by norm_num)
  norm_num at h
  linarith [log_slope (by linarith : 0 < L) (by norm_num : (0:ℝ)<150)]

theorem log_index (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : log y ≤ d L := by
  have h : 0 < L := by linarith
  have hy' : y ≤ 1950 * (L/150) := by linarith
  have ha := log_small (x:=1950) (n:=8) (by norm_num) (by norm_num)
  norm_num at ha
  refine (log_le_log hy hy').trans ?_
  rw [log_mul (by norm_num) (by positivity)]
  unfold d
  linarith [log_le_sub_one_of_pos (by positivity : 0 < L/150)]

theorem d_exp (hl : 28 ≤ L) : d L ≤ exp (α L) := by
  have h : 0 < d L := by unfold d; linarith
  have ha := log_small (x:=7) (n:=2) (by norm_num) (by norm_num)
  norm_num at ha
  apply (log_le_iff_le_exp h).mp
  have hh := log_slope h (by norm_num : (0:ℝ) < 7)
  unfold α d at *
  linarith

theorem index_exp (hl : 28 ≤ L) (hy : 0 < y) (hq : y ≤ 12*L+2) : y ≤ exp (d L) :=
  (log_le_iff_le_exp hy).mp (log_index hl hy hq)

theorem guard_pos (hl : 28 ≤ L) : 0 < guard L := by
  unfold guard
  nlinarith

theorem log_height (hl : 28 ≤ L) (hu : guard L ≤ u) : log (2*u) ≤ β L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have h0 := log_small (x:=80) (n:=5) (by norm_num) (by norm_num)
  norm_num at h0
  have ha : 2*u = 80 * (u/L/40) * L := by field_simp; ring
  rw [ha,log_mul (by positivity) hp.ne',log_mul (by norm_num) (by positivity)]
  unfold β
  linarith [log_le_sub_one_of_pos (by positivity : 0 < u/L/40),log_base hl]

theorem β_mul (hl : 28 ≤ L) (u : ℝ) :
    L * β L u = 9*L + L^2/150 + u/40 := by
  have hp : 0 < L := by linarith
  unfold β
  field_simp

theorem weight1 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    u + L*α L + 2*d L + 8 ≤ 11/10*u := by
  unfold guard at hu
  unfold α d
  nlinarith

theorem weight2 (hl : 28 ≤ L) (hu : guard L ≤ u) :
    11/10*u + L * (β L u + (5 + L/150)) ≤ 2*u := by
  rw [mul_add L,β_mul hl]
  unfold guard at hu
  nlinarith

theorem weight_star (hl : 28 ≤ L) (hu : guard L ≤ u)
    {m w : ℝ} (hm : 0 ≤ m) (hm' : m ≤ L)
    (hw : 0 ≤ w) (hw' : w ≤ u+L*α L+2*d L+8) :
    w + m * log (m*w+2) ≤ 2*u := by
  have h1 := hw'.trans (weight1 hl hu)
  have hp : 0 < L := by linarith
  have hq : 1 ≤ u := by unfold guard at hu; nlinarith
  have hq' : 0 < u := by linarith
  have hp' : 0 ≤ log (m*w+2) := log_nonneg (by nlinarith)
  have hq'' : m*w+2 ≤ 2*u*L := by
    nlinarith only [mul_le_mul hm' h1 hw hp.le,mul_le_mul hl hq (by norm_num) hp.le]
  have h2 : log (m*w+2) ≤ β L u + (5 + L/150) := by
    apply (log_le_log (by positivity) hq'').trans
    rw [log_mul (by positivity) hp.ne']
    exact add_le_add (log_height hl hu) (log_base hl)
  exact (add_le_add h1 (mul_le_mul hm' h2 hp' hp.le)).trans (weight2 hl hu)

theorem rate_pos (hl : 28 ≤ L) (hu : guard L ≤ u) : 0 ≤ rate L u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  unfold rate d α β
  positivity

theorem rate_close (hl : 28 ≤ L) (hu : guard L ≤ u) :
    4 + d L + α L + rate L u < u := by
  have hp : 0 < L := by linarith
  have hq := (guard_pos hl).trans_le hu
  have he : u/L ≤ u/28 := div_le_div_of_nonneg_left hq.le (by norm_num) hl
  rw [rate,add_mul 5 L,β_mul hl]
  unfold β α d
  unfold guard at hu
  nlinarith

end Sun303516.Height
