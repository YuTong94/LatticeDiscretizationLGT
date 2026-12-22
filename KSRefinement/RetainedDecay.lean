import KSRefinement.RetainedScale

/-!
# The exponents at the retained mesh

The worst term below the cut has power 1/5 - 101/2000.
Keeping 149/1000 leaves slack relative to the target 9/100.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields} {α : ℝ}
variable {U η B : ℝ}

omit [NeZero T] in
theorem CutLevel.decay (h : R.CutLevel j l) (hU : R.spacing j^(1/20:ℝ) ≤ U)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (he : 149/1000 ≤ 2/5*α - 1/20*β) :
    R.spacing l^α / U^β ≤ ((2:ℝ)^k)^α * R.spacing j^(149/1000:ℝ) := by
  have hb := R.spacing_pos j
  have hp := R.spacing_pos l
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  refine (div_le_div₀ (by positivity) (Real.rpow_le_rpow hp.le h.coarse hα)
    (by positivity) (Real.rpow_le_rpow (by positivity) hU hβ)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hb.le,
    ← Real.rpow_mul hb.le,mul_div_assoc,← Real.rpow_sub hb]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hb (R.spacing_le_one _) he) (by positivity)

omit [NeZero T] in
theorem CutLevel.decay_mul (h : R.CutLevel j l) (hU : R.spacing j^(1/20:ℝ) ≤ U)
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (he : 149/1000 ≤ 2/5*α - 1/20*β) :
    B * R.spacing l^α / U^β ≤ B * ((2:ℝ)^k)^α * R.spacing j^(149/1000:ℝ) := by
  rw [mul_div_assoc,mul_assoc B]
  exact mul_le_mul_of_nonneg_left (h.decay hU hα hβ he) hB

omit [NeZero T] in
theorem CutLevel.decay_retained (h : R.CutLevel j l) :
    R.spacing j * R.spacing l ^ (-(301/200):ℝ) ≤ R.spacing j^(149/1000:ℝ) := by
  have hb := R.spacing_pos j
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (by positivity) h.fine (by norm_num : -(301/200:ℝ) ≤ 0)) hb.le).trans ?_
  rw [← Real.rpow_mul hb.le,mul_comm,← Real.rpow_add_one hb.ne']
  exact Real.rpow_le_rpow_of_exponent_ge hb (R.spacing_le_one _) (by norm_num)

def residueFactor (R : Route N T n k) (S : Block.Schedule) (C : ℝ) :=
  (interpCost S * series (47/100) * C) * R.spacing R.J ^ (-12/5:ℝ)

omit [NeZero T] in
theorem residueFactor_nn (R : Route N T n k) (S : Block.Schedule) (hC : 0 ≤ C) :
    0 ≤ R.residueFactor S C :=
  mul_nonneg (mul_nonneg (mul_nonneg (interpCost_nonneg _) (series_pos (by norm_num)).le) hC)
    (Real.rpow_nonneg (R.spacing_pos _).le _)

def cutFactor (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (C : ℝ) :=
  heatPrice h.cutCost*m * ((2:ℝ)^k)^(1/2:ℝ) +
    heatPrice (h.pairHeatCost (1/2))*m * ((2:ℝ)^k)^(1/2:ℝ) +
    R.residueFactor S C * ((2:ℝ)^k)^(47/100:ℝ)

omit [NeZero T] in
theorem CutLevel.cut_bound (hc : R.CutLevel j l) (h : Kernels hA k ρ)
    (m : ℕ) (hC : 0 ≤ C) (hU : R.spacing j^(1/20:ℝ) ≤ U) :
    R.cutSize h m C l U ≤ R.cutFactor h m C * R.spacing j^(149/1000:ℝ) := by
  rw [cutSize,cutFactor,add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact hc.decay_mul hU (mul_nonneg (heatPrice_pos _).le (Nat.cast_nonneg _))
      (by norm_num) (by norm_num) (by norm_num)
  · exact hc.decay_mul hU (mul_nonneg (heatPrice_pos _).le (Nat.cast_nonneg _))
      (by norm_num) (by norm_num) (by norm_num)
  simpa only [Real.rpow_zero,div_one] using! hc.decay_mul hU
    (R.residueFactor_nn S hC) (α := 47/100) (β := 0) (by norm_num) le_rfl (by norm_num)

end KS.Tile.Route
