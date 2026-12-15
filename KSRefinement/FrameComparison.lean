import KSRefinement.RotatedMatrix
import KSRefinement.BoxComparison

/-!
# A fixed periodic gauge change on the two physical charts

Uniform smallness of the stationary point and its free lift gives
room for a rotation measured in supremum norm. The agreement holds
on an open neighborhood of the original stationary point.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}

def sourceSpin (N T k : ℕ) [NeZero N] [NeZero T] (g : Frame) : Rotation (Source N T k) :=
  Rotation.color (fineFrame N T k g)

def targetSpin (N T : ℕ) [NeZero N] [NeZero T] (g : Frame) : Rotation (Target N T) :=
  Rotation.color (coarseFrame N T g)

def Room (Q : ShellChart A k) (U : SpaceTime N T) (x : Source N T k → ℝ) :=
  ‖x‖ < Q.d.a/6 ∧ ‖Q.solution U x‖ < Q.d.r/6

structure FrameComparison (Q : ShellChart A k) (m : ℕ) (U W : SpaceTime N T) (g : Frame) : Prop where
  periodic : Period N T g
  change : coarseField (readB W) = Axial.gauge g (coarseField (readB U))
  color : ColorInvariant S.μ (A.atRatio m)
  left : Q.near U
  right : Q.near W
  room : Q.Room U (Q.center m U)

theorem frame_radius (Q : ShellChart A k) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
    ColorInvariant S.μ (A.atRatio m) → ∀ (U W : SpaceTime N T) (g : Frame),
      Axial.Regular s (lift U) → Period N T g → lift W = Axial.gauge g (lift U) →
      Q.FrameComparison m U W g := by
  obtain ⟨r,hr,h₁⟩ := small_multiple Q.d.L (div_pos Q.d.radius (by norm_num : (0:ℝ) < 6))
  obtain ⟨t,ht,h₂⟩ := small_multiple (2*Q.d.C*(Q.d.L+originCost k))
    (div_pos Q.d.hard (by norm_num : (0:ℝ) < 6))
  let s := min (min r t) (min Q.d.c (Q.P.σ/2))
  have hs : 0 < s := lt_min (lt_min hr ht) (lt_min Q.d.tolerance (half_pos Q.P.small))
  have hv : s ≤ Q.P.σ/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨s,hs,?_⟩
  intro N T _ _ m hc U W g hu hg hw
  have he := Q.center_valid m hs.le ((min_le_right ..).trans (min_le_left ..)) hu
  refine ⟨hg,?_,hc,hu.weaken hv,?_,he.1.minimum.size.trans_lt
    (h₁ s hs.le ((min_le_left ..).trans (min_le_left ..))),
    (he.1.free_size Q.d.bound.le).trans_lt (h₂ s hs.le ((min_le_left ..).trans (min_le_right ..)))⟩
  · simp only [readB,coarseField,(Torus.chart N T).pack_read,hw]
  rw [near,hw]
  exact (hu.gauge g).weaken hv

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h

theorem base :
    (sourceSpin N T k g).Carries (targetSpin N T g)
      (baseMatrix N T k (coarseField (readB U))) (baseMatrix N T k (coarseField (readB W))) := by
  have hl := (Q.R.valid.chart N T _ (Q.field_regular h.left)).chart
  have hr := (Q.R.valid.chart N T _ (Q.field_regular h.right)).chart
  rw [h.change] at hr ⊢
  apply Rotation.carries_of_apply
  exact base_spin h.periodic
    ((hl.smooth 0 (by simpa using hl.radius.le) 1).differentiableAt (by simp))
    ((hr.smooth 0 (by simpa using hr.radius.le) 1).differentiableAt (by simp))

theorem kernel :
    (sourceSpin N T k g).Carries (sourceSpin N T k g)
      (hardKernel N T k (coarseField (readB U))) (hardKernel N T k (coarseField (readB W))) :=
  (Rotation.carries_one _).sub (h.base.section_map.mul h.base)

theorem nearby : ∀ᶠ y in 𝓝 (Q.center m U), Q.Room U y := by
  have hc := (Q.solution_smooth h.left (Q.center_inside m U) 0).continuousAt
  exact (continuousAt_id.norm.eventually (gt_mem_nhds h.room.1)).and
    (hc.norm.eventually (gt_mem_nhds h.room.2))

theorem solution (hx : Q.Room U x) :
    Q.solution W ((sourceSpin N T k g).op x) =
      (sourceSpin N T k g).op (Q.solution U x) := by
  have h₁ := (Q.center_control h.left m).1.solve x (by linarith [hx.1,Q.d.radius])
  have h₂ := (Q.center_control h.right m).1.solve ((sourceSpin N T k g).op x)
    ((spin_bound _ x).trans (by linarith [hx.1,Q.d.radius]))
  symm
  apply h₂.unique
  · exact (spin_bound _ _).trans (by linarith [hx.2])
  · rw [h.change]
    change Binary.raw^[k] (background N T k _ (spin (fineFrame N T k g) _)) = _
    rw [background_spin h.periodic,Binary.raw_iterate,pull_coarse]
    exact congrArg (Axial.gauge g) h₁.exact
  rw [h.kernel.apply,h.kernel.apply]
  exact congrArg (sourceSpin N T k g).op h₁.kernel

theorem field (hx : Q.Room U x) :
    planted k (readB W) Q.d ((sourceSpin N T k g).op x) =
      Axial.gauge (g ∘ Cover.cell (2^k)) (planted k (readB U) Q.d x) := by
  change background N T k _ (Q.solution W _) = _
  rw [h.solution hx,h.change]
  exact background_spin h.periodic _ _

theorem energy (hx : Q.Room U x) :
    Q.energy m W ((sourceSpin N T k g).op x) = Q.energy m U x := by
  change rootedTotal N T k _ _ _ (planted k (readB W) Q.d _) +
    normalEnergy (baseMatrix N T k (coarseField (readB W))) _ = _
  rw [h.field hx,h.base.penalty]
  simp only [rootedTotal,scaledRoot,h.color.gauge]
  rfl

end FrameComparison
end KS.Tile.ShellChart
