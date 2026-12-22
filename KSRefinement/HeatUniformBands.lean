import KSRefinement.HeatUniform

/-!
# Uniform linear and quadratic reconstruction bounds

All three conclusions hold for an arbitrary spatial readout on the
same normal history. Each failure bound is independent of depth.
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
open Spatial Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}

def heatPrice (c : ℝ) := 1 + |8192*fiveCost*c|

theorem heatPrice_pos (c : ℝ) : 0 < heatPrice c := by unfold heatPrice; positivity

theorem heatPrice_le (c : ℝ) : 8192*fiveCost*c ≤ heatPrice c :=
  (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

theorem gaussian_uniform (h : Kernels hA k ρ) (e : R.Readout j) (hj : j ≤ R.J)
    (hm : 300 ≤ m) : WithFailure R.joint (5*exp (-(m:ℝ))) (fun x =>
      Control (e.pick (R.gaussianField hA ρ j x)) (51/100) (heatPrice h.gaussianCost * m)) := by
  have hm' : 0 < m := by omega
  rw [show (51/100:ℝ) = 1/2+1/100 by norm_num]
  apply Readout.Tests.uniform (gaussian_tests h e hj hm') hm (R.gaussianField hA ρ j).continuous
    (by norm_num) (by norm_num) (mul_pos (heatPrice_pos _) (Nat.cast_pos.mpr hm'))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (heatPrice_le _) (Nat.cast_nonneg _)

theorem cut_uniform (h : Kernels hA k ρ) (e : R.Readout j) (hl : l ≤ R.J)
    (hm : 300 ≤ m) : WithFailure R.joint (5*exp (-(m:ℝ))) (fun x =>
      Control (e.pick (R.linearBand hA ρ j l x)) (101/100)
        (heatPrice h.cutCost * m * R.spacing l^(1/2:ℝ))) := by
  have hm' : 0 < m := by omega
  have hp := Real.rpow_pos_of_pos (R.spacing_pos l) (1/2)
  rw [show (101/100:ℝ) = 1+1/100 by norm_num]
  apply Readout.Tests.uniform (cut_tests h e hl hm') hm (R.linearBand_continuous _ _ _ _)
    zero_le_one le_rfl (mul_pos (mul_pos (heatPrice_pos _) (Nat.cast_pos.mpr hm')) hp)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (heatPrice_le _) (Nat.cast_nonneg _)) hp.le

theorem pair_uniform (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hl : l ≤ R.J) (hη : 0 < η) (he : η ≤ 1/2)
    (hm : 300 ≤ m) : WithFailure R.joint (5*exp (-(m:ℝ))) (fun x =>
      Control (e.pick (R.pairBand hA ρ j l x x)) (η+1/100)
        (heatPrice (h.pairHeatCost η) * m * R.spacing l^η)) := by
  have hm' : 0 < m := by omega
  have hp := Real.rpow_pos_of_pos (R.spacing_pos l) η
  apply Readout.Tests.uniform (pair_tests h hc e hl hη he m) hm (R.pairBand_continuous _ _ _ _)
    hη.le (by linarith) (mul_pos (mul_pos (heatPrice_pos _) (Nat.cast_pos.mpr hm')) hp)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (heatPrice_le _) (Nat.cast_nonneg _)) hp.le

end KS.Tile.Route
