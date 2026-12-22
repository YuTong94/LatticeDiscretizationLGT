import KSRefinement.AveragingPairSum

/-!
# The logarithmic cost of summing over output shells

The geometric estimate holds at any exponent between zero and one
half. Choose the exponent after fixing the smoothing and cutoff scales.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {p q : Fin R.J} {C D : ℝ}

variable {r : Fin R.J} {U V H a b η : ℝ}

def shellLog (a U : ℝ) : ℝ := 1 + max 0 (log (a/U))
def logPower (a U : ℝ) : ℝ := (2 * shellLog a U)⁻¹
def logSeriesCost := (1 + 2/log 2) * exp 1

theorem shellLog_ge (a U : ℝ) : 1 ≤ shellLog a U :=
  le_add_of_nonneg_right (le_max_left ..)

theorem shellLog_pos (a U : ℝ) : 0 < shellLog a U := zero_lt_one.trans_le (shellLog_ge ..)

theorem logPower_pos (a U : ℝ) : 0 < logPower a U :=
  inv_pos.mpr (mul_pos zero_lt_two (shellLog_pos ..))

theorem logPower_le (a U : ℝ) : logPower a U ≤ 1/2 := by
  rw [logPower,one_div,inv_le_inv₀ (mul_pos zero_lt_two (shellLog_pos ..)) zero_lt_two]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (shellLog_ge a U) zero_le_two

theorem logSeriesCost_pos : 0 < logSeriesCost :=
  mul_pos (add_pos zero_lt_one (div_pos zero_lt_two (log_pos (by norm_num)))) (exp_pos _)

theorem series_estimate (hη : 0 < η) : series η ≤ 1 + 1 / (log 2 * η) := by
  let x := log 2 * η
  have hx : 0 < x := mul_pos (log_pos (by norm_num)) hη
  have he : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h : series η = 1 + 1 / (exp x - 1) := by
    rw [series,rpow_def_of_pos (by norm_num),mul_neg,exp_neg]
    change (1-(exp x)⁻¹)⁻¹ = _
    have h₁ : 1 - (exp x)⁻¹ = (exp x - 1) / exp x := by
      rw [sub_div,div_self (exp_pos _).ne',one_div]
    rw [h₁,inv_div]
    field_simp
    rw [sub_add_cancel]
  rw [h]
  exact add_le_add le_rfl (one_div_le_one_div_of_le hx
    (show x ≤ exp x - 1 by linarith only [add_one_le_exp x]))

theorem series_logPower (a U : ℝ) :
    series (logPower a U) ≤ (1 + 2/log 2) * shellLog a U := by
  have ht := shellLog_ge a U
  have hx := shellLog_pos a U
  have hb : 0 < log 2 := log_pos (by norm_num)
  refine (series_estimate (logPower_pos a U)).trans ?_
  rw [add_mul,one_mul]
  apply add_le_add ht
  rw [logPower]
  apply le_of_eq
  field_simp

theorem logPower_bound (ha : 0 < a) (hu : 0 < U) :
    a ^ logPower a U / U ^ logPower a U ≤ exp 1 := by
  have hlog := shellLog_ge a U
  rw [← div_rpow ha.le hu.le,rpow_def_of_pos (div_pos ha hu),exp_le_exp,
    logPower,← div_eq_mul_inv,div_le_iff₀ (mul_pos zero_lt_two (shellLog_pos ..))]
  unfold shellLog at *
  linarith only [hlog,le_max_right 0 (log (a/U))]

theorem optimal_series (ha : 0 < a) (hu : 0 < U) :
    series (logPower a U) * (a ^ logPower a U / U ^ logPower a U) ≤
      logSeriesCost * shellLog a U := by
  refine (mul_le_mul (series_logPower a U) (logPower_bound ha hu)
    (by positivity) ((series_pos (logPower_pos a U)).le.trans (series_logPower ..))).trans_eq ?_
  unfold logSeriesCost
  ring

omit [NeZero T] in
theorem pair_series_log (hu : 0 < U) (hl : l ≤ R.J) (j : ℕ) :
    (∑ r ∈ R.band j l, ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J,
      R.spacing r * R.atten U p * R.strength q) ≤
      pairCost * logSeriesCost * shellLog (R.spacing l) U := by
  refine (pair_series hu (logPower_pos (R.spacing l) U) (logPower_le ..) hl j).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (optimal_series (R.spacing_pos l) hu) pairCost_pos.le

end KS.Tile.Route
