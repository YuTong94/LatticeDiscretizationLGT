import KSRefinement.MorseRotation

/-!
# The inverse coordinates on an overlap of the two charts

The inverse images tend to their respective minima at zero. Uniqueness
of the inverse holds for both charts when the arguments are small,
without an equivariant extension of the coordinate cutoff.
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

theorem input_limit : Tendsto (Q.input m U) (𝓝 0) (𝓝 (Q.center m U)) := by
  simpa only [Q.input_origin h.left] using (Q.input_smooth h.left m 0).continuous.tendsto 0

theorem shift_limit : Tendsto (Q.shiftInput m U) (𝓝 0) (𝓝 0) := by
  have he : Q.shiftInput m U = fun v => Q.input m U v - Q.center m U := by
    funext v
    rw [input_shift,add_sub_cancel_left]
  rw [he]
  simpa only [sub_self] using h.input_limit.sub_const (Q.center m U)

theorem inverse : Q.shiftInput m W ∘ (Φ).op =ᶠ[𝓝 0] (Φ).op ∘ Q.shiftInput m U := by
  letI := fineMetric N T k
  have hb := (Q.center_control h.right m).2.coordinates
  have ht {r : ℝ} (hr : 0 < r) := small_pair (N := N) (T := T) (k := k) (g := g) hr
  filter_upwards [h.shift_limit.eventually h.forward,
    h.shift_limit.eventually (ht Q.d.domain_pos),ht (half_pos Q.P.cutoff)] with v hv he hv'
  simp only [Function.comp_apply] at hv ⊢
  apply hb.injective
  · exact mem_closedBall_zero_iff.mpr (((Q.shift_inside h.right m _).trans
      (Q.inner_lt.trans Q.domain_lt)).le)
  · exact mem_closedBall_zero_iff.mpr he.2.le
  change Q.forward m W _ = Q.forward m W _
  rw [hv,Q.forward_shift h.left,Q.forward_shift h.right,trimBox_inside Q.P.cutoff hv'.1.le,
    trimBox_inside Q.P.cutoff hv'.2.le]

theorem inputs : Q.input m W ∘ (Φ).op =ᶠ[𝓝 0] (Φ).op ∘ Q.input m U := by
  filter_upwards [h.inverse] with v hv
  simp only [Function.comp_apply] at hv ⊢
  rw [input_shift,input_shift,h.center_eq,hv,map_add]

theorem free : Q.free m W ∘ (Φ).op =ᶠ[𝓝 0] (Φ).op ∘ Q.free m U := by
  filter_upwards [h.inputs,h.input_limit.eventually h.nearby] with v hv hr
  change Q.solution W ((Q.input m W ∘ (Φ).op) v) = _
  rw [hv]
  exact h.solution hr

end FrameComparison
end KS.Tile.ShellChart
