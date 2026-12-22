import KSRefinement.HeatReadout

/-!
# Spatial heat tests on the joint history

The same heat matrix is used for the unrestricted Gaussian field,
a linear band, and a quadratic band with all its input scales.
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

def Kernels.gaussianCost (h : Kernels hA k ρ) := 6 * h.linearNorm * gainCost (1/2)
def Kernels.cutCost (h : Kernels hA k ρ) := 6 * h.linearNorm * series (1/2)
def Kernels.pairHeatCost (h : Kernels hA k ρ) (η : ℝ) :=
  6 * h.pairNorm * pairCost * series η

theorem gaussian_tests (h : Kernels hA k ρ) (e : R.Readout j) (hj : j ≤ R.J) (hm : 0 < m) :
    e.Tests (R.gaussianField hA ρ j) m (1/2) (h.gaussianCost*m) := by
  intro K U H hk z
  apply (gaussian_moment h e hj hk hm z).mono
  rw [Real.rpow_neg hk.scale.le,Kernels.gaussianCost]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ring

theorem cut_tests (h : Kernels hA k ρ) (e : R.Readout j) (hl : l ≤ R.J) (hm : 0 < m) :
    e.Tests (R.linearBand hA ρ j l) m 1 (h.cutCost*m * R.spacing l^(1/2:ℝ)) := by
  intro K U H hk z
  apply (cut_moment h e hl hk hm z).mono
  rw [Real.rpow_one,Kernels.cutCost]
  apply le_of_eq
  ring

theorem pair_tests (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hl : l ≤ R.J) (hη : 0 < η) (he : η ≤ 1/2) (m : ℕ) :
    e.Tests (fun x => R.pairBand hA ρ j l x x) m η (h.pairHeatCost η*m * R.spacing l^η) := by
  intro K U H hk z
  apply (pair_moment h hc e hl hk hη he m z).mono
  rw [Kernels.pairHeatCost]
  apply le_of_eq
  ring

theorem linearBand_continuous (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ) :
    Continuous (R.linearBand hA ρ j l) := by
  unfold linearBand
  exact continuous_finsetSum _ fun i _ => (R.linearPart hA ρ j i).continuous

theorem pairBand_continuous (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ) :
    Continuous (fun x => R.pairBand hA ρ j l x x) := by
  simp only [← pairMap_apply]
  exact (R.pairMap hA ρ j l).continuous.clm_apply continuous_id

end KS.Tile.Route
