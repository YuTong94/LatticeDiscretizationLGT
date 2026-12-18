import KSRefinement.RouteExpansion

/-!
# Powers of the normal cutoff

Write X for the two-hundredth root of the inverse spatial spacing.
This makes the size estimates for the replay all integer powers of X.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
omit [NeZero T] in
theorem limit_pos (R : Route N T n k) (j : ℕ) : 0 < R.limit j :=
  Real.rpow_pos_of_pos (R.spacing_pos j) _

omit [NeZero T] in
theorem limit_side (R : Route N T n k) (j : ℕ) :
    R.limit j = (R.side j)^(1/200:ℝ) := by
  rw [limit,spacing,inv_rpow (R.side_pos _).le,show (-1/200:ℝ) = -(1/200) by ring,
    rpow_neg (R.side_pos _).le,inv_inv]

omit [NeZero T] in
theorem limit_exp (R : Route N T n k) (j : ℕ) :
    R.limit j = exp (level N (R.L j).i / 200) := by
  rw [limit_side,R.exponential,← exp_mul]
  congr 1
  ring

omit [NeZero T] in
theorem one_le_limit (R : Route N T n k) (j : ℕ) : 1 ≤ R.limit j := by
  rw [limit_exp,one_le_exp_iff]
  exact div_nonneg (Trial.nonneg _ _) (by norm_num)

omit [NeZero T] in
theorem limit_power (R : Route N T n k) (j : ℕ) :
    R.limit j ^ 200 = R.side j := by
  rw [limit_side,← rpow_mul_natCast (R.side_pos _).le]
  norm_num

omit [NeZero T] in
theorem initial_power (R : Route N T n k) :
    R.limit R.J ^ 160 = exp (4/5*R.final) := by
  rw [limit_exp,← exp_natCast_mul,final]
  congr 1
  push_cast
  ring

omit [NeZero T] in
theorem limit_mono (hi : i ≤ j) (hj : j ≤ R.J) :
    R.limit j ≤ R.limit i := by
  rw [limit_side,limit_side]
  exact rpow_le_rpow (R.side_pos j).le ((R.L j).side_mono (R.span hi hj).1) (by norm_num)

def shrink : ℝ := 2^(-1/200:ℝ)

theorem shrink_pos : 0 < shrink := by unfold shrink; positivity
theorem shrink_lt : shrink < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

omit [NeZero T] in
theorem limit_step (hj : j < R.J) : R.limit (j+1) ≤ shrink * R.limit j := by
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two (R.spacing_pos j))
    (spacing_step hj) (by norm_num : (-1/200:ℝ) ≤ 0)
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (R.spacing_pos _).le] at h
  exact h

omit [NeZero T] in
theorem sqrt_variance (R : Route N T n k) (hr : 0 < ρ) (j : ℕ) :
    √(R.variance ρ j) = √ρ / R.limit j ^ 100 := by
  rw [variance_eq,sqrt_mul hr.le,sqrt_eq_rpow (R.spacing j),limit,
    ← rpow_mul_natCast (R.spacing_pos _).le]
  rw [show (-1/200:ℝ) * (100:ℕ) = -(1/2) by norm_num,rpow_neg (R.spacing_pos _).le,
    div_inv_eq_mul]

omit [NeZero T] in
theorem variance_power (R : Route N T n k) (hr : 0 < ρ) (j : ℕ) :
    R.variance ρ j ^ (49/100:ℝ) = ρ^(49/100:ℝ) / R.limit j ^ 98 := by
  rw [variance_eq,mul_rpow hr.le (R.spacing_pos _).le,limit,
    ← rpow_mul_natCast (R.spacing_pos _).le]
  rw [show (-1/200:ℝ) * (98:ℕ) = -(49/100) by norm_num,rpow_neg (R.spacing_pos _).le,
    div_inv_eq_mul]

end KS.Tile.Route
