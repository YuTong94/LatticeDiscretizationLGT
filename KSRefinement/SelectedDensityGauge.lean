import KSRefinement.SelectedReadout

/-!
# Pointwise gauge invariance of the normalized sharp density

The auxiliary Gaussian factor, coarea determinant, link Jacobian
and the trial weight are all included in the identity.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Wilson MeasureTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}
  {b c ε t : ℝ}
local notation "Φ" => sourceSpin N T k g

def sharpDensity (Q : ShellChart A k) (m : ℕ) (U : SpaceTime N T) (b t : ℝ) :=
  Q.R.density (readB U) (trialFree N T k S.μ t (A.atRatio m)) b t
    (Q.minimum m U) (Q.R.normalization N T t)

variable (Q) in
theorem sharp_value (hc : 2*c ≤ Q.R.σ^2) (hu : U ∈ Trial.support _ _ c)
    (he : 0 < ε) (hb : 2*b ≤ ε^2) (hs : sharpCost k * ε ≤ Q.R.d/8)
    (hx : x ∈ Q.R.selected (readB U) b) (m : ℕ) (t : ℝ) :
    let z := Q.selectedPoint U x
    Q.sharpDensity m U b t x =
      (ENNReal.ofReal (Real.exp (Q.minimum m U/t-Q.R.normalization N T t)) *
        ENNReal.ofReal (linkScale Q.R.d ^ Fintype.card (Torus.Bond N T))⁻¹) *
      (ENNReal.ofReal (normalFactor (baseMatrix N T k (coarseField (readB U))) t.toNNReal x *
        hardWeight N T k (coarseField (readB U)) z) *
        ENNReal.ofReal (arrayJac Q.R.d z *
          trialFree N T k S.μ t (A.atRatio m) (linksAt (freeReference k (readB U)) z))) := by
  have hz := Q.R.selected_size hc (readB_mem hu) he hb hx
  have hp := Q.R.valid.size.box.pos
  have hi := innerCut_one hp (hz.trans (show sharpCost k * ε ≤ Q.R.d/4 by linarith))
  unfold Radii.selected at hx
  rw [sharpDensity,Radii.density,selectedDensity,Set.indicator_of_mem hx]
  unfold hardSolve hardSection at hi
  simp only [fiberWeight,inputTest,hi,one_mul]
  rfl

namespace GaugePair
variable (h : Q.GaugePair m U W g b c ε)
include h

theorem minimum : Q.minimum m W = Q.minimum m U := by
  rw [ShellChart.minimum,h.left.center_eq,h.left.energy h.left.room]
  rfl

theorem density (x : Source N T k → ℝ) (t : ℝ) :
    Q.sharpDensity m W b t ((Φ).op x) = Q.sharpDensity m U b t x := by
  by_cases hx : x ∈ Q.R.selected (readB U) b
  · have hw := h.selected_iff.mpr hx
    have hy : ‖Q.selectedPoint U x‖ < Q.R.d :=
      ((Q.R.selected_iff h.coarse (readB_mem h.source)).mp hx).1
    have hz : ‖Q.selectedPoint W ((Φ).op x)‖ < Q.R.d :=
      ((Q.R.selected_iff h.coarse (readB_mem h.target)).mp hw).1
    rw [h.point hx] at hz
    have hj : arrayJac Q.R.d ((Φ).op (Q.selectedPoint U x)) =
        arrayJac Q.R.d (Q.selectedPoint U x) := array_spin_jac _ _ _
    rw [Q.sharp_value h.coarse h.target h.pos h.fine h.small hw,
      Q.sharp_value h.coarse h.source h.pos h.fine h.small hx]
    rw [h.minimum,h.trial hx,h.point hx,h.left.hard_weight hy.le hz.le,hj,
      normalFactor,normalFactor,h.left.base.penalty]
  exact (Q.R.density_zero (mt h.selected_iff.mp hx)).trans (Q.R.density_zero hx).symm

end GaugePair
end KS.Tile.ShellChart
