import KSRefinement.HeatControl
import KSRefinement.HeatUniformBracket

/-!
# The full physical field minus its Gaussian part

The deterministic estimates hold for every controlled field
on the same event. They use neither independence nor a distribution
for the retained field.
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
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}
variable {w : R.Fields} {C D : ℝ}

theorem Readout.pick_norm (e : R.Readout j) (v : R.Conn j) : ‖e.pick v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => norm_le_pi_norm v (e.get y)

def residueSize (R : Route N T n k) (S : Block.Schedule) (C : ℝ) (l : ℕ) :=
  (interpCost S * series (47/100) * C) * R.spacing R.J ^ (-12/5:ℝ) *
    R.spacing l ^ (47/100:ℝ)

def retainedSize (R : Route N T n k) (S : Block.Schedule) (D C : ℝ) :=
  interpCost S * (D * exp (4/5*R.final)) + R.residueSize S C R.J

def Readout.correction (e : R.Readout j) (hA : A.Regular) (ρ : ℝ)
    (w : R.Fields) (x : R.Inputs) := e.pick (w j) - e.normal hA ρ x

theorem Readout.correction_eq (e : R.Readout j) (hA : A.Regular) (ρ : ℝ)
    (hj : j ≤ R.J) (w : R.Fields) (x : R.Inputs) :
    e.correction hA ρ w x =
      e.pick (R.pairBand hA ρ j R.J x x) +
      e.pick (R.propagate S j R.J (w R.J) + R.residualBand hA ρ j R.J w x) := by
  rw [correction,normal,split_field hA ρ hj le_rfl w x,linear_full hA ρ hj]
  simp only [map_add]
  abel

theorem Controlled.retained (hw : R.Controlled hA ρ D C w x) (hc : 0 ≤ C) (j : ℕ) :
    ‖R.propagate S j R.J (w R.J) + R.residualBand hA ρ j R.J w x‖ ≤ R.retainedSize S D C :=
  (norm_add_le _ _).trans (add_le_add ((propagate_le _ _ _).trans
    (mul_le_mul_of_nonneg_left hw.initial (interpCost_nonneg _))) (hw.residual_le hc le_rfl j))

def correctionSize (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (D C : ℝ) :=
  heatPrice (h.pairHeatCost (1/50))*m * R.spacing R.J^(1/50:ℝ) +
    6*R.retainedSize S D C

theorem correction_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (e : R.Readout j)
    (hj : j ≤ R.J) (hm : 300 ≤ m) (D : ℝ) (hC : 0 ≤ C) :
    WithFailure R.joint (5*exp (-(m:ℝ))) (fun x => ∀ w : R.Fields, R.Controlled hA ρ D C w x →
      Control (e.correction hA ρ w x) (3/100) (R.correctionSize h m D C)) := by
  have hh := pair_uniform h hc e (l := R.J) le_rfl (η := 1/50) (by norm_num)
    (by norm_num) hm
  rw [show (1/50:ℝ)+1/100 = 3/100 by norm_num] at hh
  refine hh.imp ?_
  intro x hx w hw
  rw [e.correction_eq hA ρ hj]
  exact hx.add (control_bounded (by norm_num) (by norm_num)
    ((e.pick_norm _).trans (hw.retained hC j)))

end KS.Tile.Route
