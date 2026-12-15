import KSRefinement.RotatedFunctions

/-!
# Rotation of the averaged Hessian and forward Morse coordinates

Differentiating the local energy identity twice is legitimate in an
open neighborhood of the minimum. Short line segments fit inside
that neighborhood, so the identity passes to the integrated Hessian.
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

theorem curvature :
    ∀ᶠ y in 𝓝 (Q.center m U),
      (Φ).Carries Φ (hessian (Q.energy m U) y) (hessian (Q.energy m W) ((Φ).op y)) := by
  have hw := Q.inside_nhds (Q.center_inside m W)
  rw [h.center_eq] at hw
  filter_upwards [h.local_energy.eventuallyEq_nhds,Q.inside_nhds (Q.center_inside m U),
    (Φ).op.continuous.continuousAt.eventually hw] with y hy hu hv
  exact Rotation.second hy
    ((Q.center_control h.left m).1.smooth _ (Q.inside_norm h.left hu) 2)
    ((Q.center_control h.right m).1.smooth _ (Q.inside_norm h.right hv) 2)

theorem short_segments :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      (Φ).Carries Φ (Q.weightedPath m U v t) (Q.weightedPath m W ((Φ).op v) t) := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h.curvature
  filter_upwards [Metric.ball_mem_nhds (0 : Source N T k → ℝ) hr] with v hv t ht
  rw [mem_ball_zero_iff] at hv
  have he := hh (y := Q.center m U + t • v) (by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv)
  rw [map_add,map_smul,← h.center_eq] at he
  exact he.smul (morseWeight t)

omit h in
theorem small_pair {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ), ‖v‖ < r ∧ ‖(Φ).op v‖ < r := by
  have he : ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ), ‖v‖ < r :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simpa using hr))
  have hf : Tendsto (Φ).op (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using ((Φ).op.continuous.tendsto 0)
  exact he.and (hf.eventually he)

theorem average :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ),
      (Φ).Carries Φ (morseMatrix (Q.energy m U) (Q.center m U) v)
        (morseMatrix (Q.energy m W) (Q.center m W) ((Φ).op v)) := by
  have hp : 0 < Q.bufferRadius := ((norm_nonneg _).trans_lt (Q.shift_inside h.left m 0)).trans
    Q.inner_buffer
  filter_upwards [h.short_segments,small_pair (N := N) (T := T) (k := k) (g := g) hp] with v hv hv'
  exact Rotation.integral (F := Q.weightedPath m U v) (G := Q.weightedPath m W ((Φ).op v))
    (Q.weighted_continuous h.left hv'.1 m) (Q.weighted_continuous h.right hv'.2 m) hv

theorem roots :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ), (Φ).Carries Φ (Q.root m U v) (Q.root m W ((Φ).op v)) := by
  letI := fineMetric N T k
  have hu := (Q.center_control h.left m).2
  have hw := (Q.center_control h.right m).2
  filter_upwards [h.average,small_pair (N := N) (T := T) (k := k) (g := g) Q.d.radius] with v hv h'
  exact hv.root (hu.roots v h'.1.le).pos (hu.square v h'.1.le)
    (hw.roots _ h'.2.le).pos (hw.square _ h'.2.le)

theorem forward :
    Q.forward m W ∘ (Φ).op =ᶠ[𝓝 0] (Φ).op ∘ Q.forward m U := by
  filter_upwards [h.roots] with v hv
  exact hv.apply v

theorem jacobian :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ),
    (Φ).Carries Φ (Flat.jacobian (Q.forward m U) v) (Flat.jacobian (Q.forward m W) ((Φ).op v)) := by
  letI := fineMetric N T k
  filter_upwards [h.forward.eventuallyEq_nhds,small_pair (N := N) (T := T) (k := k) (g := g) Q.d.radius] with v hv h'
  exact Rotation.carries_jacobian hv
    (((Q.center_control h.left m).2.forward_smooth h'.1 1).differentiableAt (by simp))
    (((Q.center_control h.right m).2.forward_smooth h'.2 1).differentiableAt (by simp))

theorem remainder :
    ∀ᶠ v in 𝓝 (0 : Source N T k → ℝ),
    (Φ).Carries Φ (1 + morseRemainder (Q.energy m U) (Q.center m U) v)
      (1 + morseRemainder (Q.energy m W) (Q.center m W) ((Φ).op v)) := by
  letI := fineMetric N T k
  filter_upwards [h.jacobian,h.roots,small_pair (N := N) (T := T) (k := k) (g := g) Q.d.radius] with v hv hr h'
  have hc := hv.sub hr
  simp only [ShellChart.forward,ShellChart.root,
    (Q.center_control h.left m).2.jacobian_eq h'.1,
    (Q.center_control h.right m).2.jacobian_eq h'.2,add_sub_cancel_left] at hc
  exact (Rotation.carries_one Φ).add (hr.inverse.mul hc)

end FrameComparison
end KS.Tile.ShellChart
