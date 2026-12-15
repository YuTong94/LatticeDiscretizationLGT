import KSRefinement.InputRotation
import KSRefinement.HaarRotation

/-!
# Gauge overlap of the actual shell potentials

The derivative of the constraint, the normal section, both determinants
and the Haar factors respect the transported coordinates. In particular
the weighted potentials used in the contractions agree near zero.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h
local notation "Φ" => sourceSpin N T k g

theorem normal {z : Source N T k → ℝ} (hz : ‖z‖ ≤ Q.R.d) (hw : ‖(Φ).op z‖ ≤ Q.R.d) :
    (Φ).Carries Φ (Radii.normalMap N T k (coarseField (readB U)) z)
      (Radii.normalMap N T k (coarseField (readB W)) ((Φ).op z)) := by
  have he : hard N T k (coarseField (readB W)) ∘ (Φ).op =
      (targetSpin N T g).op ∘ hard N T k (coarseField (readB U)) := by
    rw [h.change]
    exact funext (hard_spin h.periodic _)
  have hh := (Q.R.valid.chart N T _ (Q.field_regular h.left)).chart
  have hh' := (Q.R.valid.chart N T _ (Q.field_regular h.right)).chart
  have hd := Rotation.carries_jacobian (x := z) (Filter.EventuallyEq.of_eq he)
    ((hh.smooth z (hz.trans Q.R.valid.size.outer) 1).differentiableAt (by simp))
    ((hh'.smooth _ (hw.trans Q.R.valid.size.outer) 1).differentiableAt (by simp))
  exact (Rotation.carries_one Φ).add (h.base.section_map.mul (hd.sub h.base))

theorem hard_weight {z : Source N T k → ℝ} (hz : ‖z‖ ≤ Q.R.d) (hw : ‖(Φ).op z‖ ≤ Q.R.d) :
    hardWeight N T k (coarseField (readB W)) ((Φ).op z) =
      hardWeight N T k (coarseField (readB U)) z := by
  have he := (h.normal hz hw).det
  unfold Radii.normalMap at he
  rw [hardWeight,hardWeight,levelWeight,levelWeight,gramWeight,gramWeight,
    (h.base.mul h.base.transpose).det,rectDet,rectDet,he]

theorem jacobian_cost :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ),
      Q.R.jacobianCost (readB W) Q.d (Q.energy m W) (Q.center m W) (Q.input m W ((Φ).op v)) =
      Q.R.jacobianCost (readB U) Q.d (Q.energy m U) (Q.center m U) (Q.input m U v) := by
  filter_upwards [h.inverse,h.free,h.shift_limit.eventually h.jacobian] with v hv hf hj
  simp only [Function.comp_apply] at hv hf
  have hc := Q.P.cap_inside.le.trans (min_le_left ..)
  have hu := (Q.cap_bound h.left m v).trans hc
  have hw := (Q.cap_bound h.right m ((Φ).op v)).trans hc
  rw [hf] at hw
  have hd (V : SpaceTime N T) (w : Source N T k → ℝ) :
      Q.R.jacobianCost (readB V) Q.d (Q.energy m V) (Q.center m V) (Q.input m V w) =
        Real.log (Flat.jacobian (Q.forward m V) (Q.shiftInput m V w)).det -
          Real.log (hardWeight N T k (coarseField (readB V)) (Q.free m V w)) -
          Real.log (arrayJac Q.R.d (Q.free m V w)) := by
    have he : Q.shiftInput m V w = Q.input m V w - Q.center m V := by
      rw [input_shift,add_sub_cancel_left]
    rw [he]
    rfl
  rw [hd,hd,hv,hj.det,hf,h.hard_weight hu hw]
  exact congrArg (fun a => _ - Real.log a) (array_spin_jac _ (fineFrame N T k g) _)

theorem potentials (j : ℕ) :
    Q.tilt m U j =ᶠ[𝓝 0] Q.tilt m W j ∘ (Φ).op := by
  filter_upwards [h.jacobian_cost,h.inputs,h.input_limit.eventually h.nearby] with v hj hv hr
  change Q.R.localTilt (readB U) Q.d (Q.energy m U) (Q.center m U) S.μ (A.atRatio m) j
    (Q.input m U v) = Q.R.localTilt (readB W) Q.d (Q.energy m W) (Q.center m W) S.μ
      (A.atRatio m) j (Q.input m W ((Φ).op v))
  rw [Radii.localTilt,Radii.localTilt,hj]
  simp only [Function.comp_apply] at hv
  rw [hv,Flat.inherited,Flat.inherited,h.field hr]
  simp only [rootedTotal,scaledRoot,(h.color.loop _).gauge]

end FrameComparison
end KS.Tile.ShellChart
