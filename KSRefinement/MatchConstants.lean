import KSRefinement.MatchEvent

/-!
# Uniform bounds in terms of the terminal mesh

All constants in this file are independent of the two observation
levels and the number of draws. The factor depending on the terminal
mesh is the power S to minus twelve fifths from the residual estimate.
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

def amplitude (R : Route N T n k) := exp (12/5*R.final)

omit [NeZero N] [NeZero T] in
theorem amplitude_pos (R : Route N T n k) : 0 < R.amplitude := exp_pos _

omit [NeZero T] in
theorem amplitude_one (R : Route N T n k) : 1 ≤ R.amplitude :=
  one_le_exp_iff.mpr (mul_nonneg (by norm_num) (Trial.nonneg _ _))

omit [NeZero T] in
theorem amplitude_eq (R : Route N T n k) :
    R.spacing R.J^(-12/5:ℝ) = R.amplitude := by
  rw [spacing,R.exponential,← exp_neg,← exp_mul,amplitude,final]
  congr 1
  ring

omit [NeZero T] in
theorem order_amplitude (R : Route N T n k) : (R.order:ℝ) ≤ 302*R.amplitude := by
  have hf : 0 ≤ R.final := Trial.nonneg _ _
  exact R.order_bound.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith : R.final/200 ≤ 12/5*R.final)) (by norm_num))

def errorCap (S : Block.Schedule) (C : ℝ) := interpCost S * series (47/100) * C

theorem errorCap_nn (S : Block.Schedule) (hC : 0 ≤ C) : 0 ≤ errorCap S C :=
  mul_nonneg (mul_nonneg (interpCost_nonneg _) (series_pos (by norm_num)).le) hC

def retainedCap (S : Block.Schedule) (D C : ℝ) := interpCost S * D + errorCap S C

theorem retainedCap_nn (S : Block.Schedule) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    0 ≤ retainedCap S D C :=
  add_nonneg (mul_nonneg (interpCost_nonneg _) hD) (errorCap_nn S hC)

omit [NeZero T] in
theorem retainedSize_nn (R : Route N T n k) (S : Block.Schedule) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    0 ≤ R.retainedSize S D C :=
  add_nonneg (mul_nonneg (interpCost_nonneg _) (mul_nonneg hD (exp_pos _).le))
    (mul_nonneg (R.residueFactor_nn S hC) (rpow_nonneg (R.spacing_pos _).le _))

omit [NeZero T] in
theorem retainedSize_bound (R : Route N T n k) (S : Block.Schedule) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    R.retainedSize S D C ≤ retainedCap S D C * R.amplitude := by
  have hf : 0 ≤ R.final := Trial.nonneg _ _
  rw [retainedSize,retainedCap,add_mul,residueSize,R.amplitude_eq]
  refine add_le_add ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : 4/5*R.final ≤ 12/5*R.final))
      (mul_nonneg (interpCost_nonneg _) hD)
  exact mul_le_of_le_one_right (mul_nonneg (errorCap_nn S hC) R.amplitude_pos.le)
    (rpow_le_one (R.spacing_pos _).le (R.spacing_le_one _) (by norm_num))

def Kernels.historyCap (h : Kernels hA k ρ) (D C : ℝ) :=
  retainedCap S D C + h.drawLinear + h.drawPair

omit [NeZero T] in
theorem historySize_bound (R : Route N T n k) (h : Kernels hA k ρ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) : R.historySize h D C ≤ h.historyCap D C * R.amplitude := by
  rw [historySize,Kernels.historyCap,add_mul,add_mul]
  exact add_le_add (add_le_add (R.retainedSize_bound _ hD hC)
    (le_mul_of_one_le_right h.drawLinear_nn R.amplitude_one))
    (le_mul_of_one_le_right h.drawPair_nn R.amplitude_one)

end KS.Tile.Route
