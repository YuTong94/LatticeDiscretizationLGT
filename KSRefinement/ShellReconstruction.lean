import KSRefinement.RootChain

/-!
# Uniform reconstruction estimates on a common coarse curvature ball

The chart and its constants are fixed before the periods and the
incoming ratio. A half-radius margin makes the strict support condition
available at every evaluation point.
-/
noncomputable section
namespace KS
open Axial Grid Trial Block Wilson Cube Flat Decay
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

theorem Flat.Radii.positive {k : ℕ} (R : Radii k) : 0 < R.η ∧ 0 < R.C ∧ 0 < R.g := by
  let B := readB (sample 1 1 1)
  have he : coarseField B = 1 := by
    unfold B
    rw [coarseField,readB,(Torus.chart _ _).pack_read]
    exact lift_sample (fun _ _ _ _ => rfl)
  have hu : Axial.Regular R.σ (coarseField B) := by
    rw [he]
    exact identity_flat.weaken R.valid.size.curvature.le
  have hh := R.valid.chart 1 1 B hu
  exact ⟨hh.chart.decay,hh.cost,hh.gap⟩

namespace Tile.ShellChart
variable {S : Schedule} {A : Interaction S} {k N T m : ℕ} [NeZero N] [NeZero T]
  {U : SpaceTime N T} (Q : ShellChart A k)

def near (U : SpaceTime N T) := Axial.Regular (Q.P.σ/2) (lift U)

def input (m : ℕ) (U : SpaceTime N T) :=
  globalInput Q.d Q.P.u (Q.energy m U) (Q.center m U)

def free (m : ℕ) (U : SpaceTime N T) :=
  globalFree k (readB U) Q.d Q.P.u (Q.energy m U) (Q.center m U)

def rate := min Q.R.η Q.d.ρ

theorem rate_pos : 0 < Q.rate := lt_min Q.R.positive.1 Q.d.decay

omit [NeZero N] [NeZero T] in
theorem regular (h : Q.near U) : Axial.Regular Q.P.σ (lift U) :=
  Axial.Regular.weaken h (half_le_self Q.P.small.le)

omit [NeZero N] [NeZero T] in
theorem retained (h : Q.near U) : readB U ∈ retainedOutput N T (Q.P.σ^2/2) := by
  exact readB_mem (strict_of_regular (U := lift U) h (by nlinarith [sq_pos_of_pos Q.P.small]))

theorem center_control (h : Q.near U) (m : ℕ) :
    Q.d.Valid N T k (coarseField (readB U)) Q.P.σ (Q.energy m U) (Q.center m U) :=
  Q.center_valid m Q.P.small.le Q.P.top.tolerance (Q.regular h)

theorem cap_bound (h : Q.near U) (m : ℕ) (w : Source N T k → ℝ) :
    ‖Q.free m U w‖ ≤ Q.P.cap := by
  have hv := Q.center_control h m
  exact Q.P.limit hv le_rfl (Q.P.top.eval_size hv (trimBox_strict Q.P.cutoff w)).le

theorem free_smooth (h : Q.near U) (m n : ℕ) : ContDiff ℝ n (Q.free m U) :=
  Q.P.top.free_smooth (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2) (Q.retained h)
    (Q.center_control h m) n

theorem input_smooth (h : Q.near U) (m n : ℕ) : ContDiff ℝ n (Q.input m U) :=
  Q.P.top.input_smooth (Q.center_control h m) n

theorem uniform_free :
    ∃ C : ℝ, 0 < C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w,
        let p := finePos N T k
        let J := jacobian (Q.free m U) w
        ExpRows p p Q.rate C J ∧ ExpRows p p Q.rate C Jᵀ := by
  obtain ⟨D,hD,h⟩ := trim.lipschitz Q.P.cutoff
  have hp := Q.R.positive.2.1
  have hd := Q.d.inverse_pos
  refine ⟨2*Q.R.C*(2*Q.d.inverse*D),by positivity,?_⟩
  intro N T _ _ m U hu w
  exact Q.P.top.free_rows (by linarith : 2*(Q.P.σ^2/2) ≤ Q.P.σ^2)
    (Q.retained hu) (Q.center_control hu m) h hD w

theorem uniform_input :
    ∃ C : ℝ, 0 < C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Q.near U → ∀ w,
        let p := finePos N T k
        let J := jacobian (Q.input m U) w
        ExpRows p p Q.rate C J ∧ ExpRows p p Q.rate C Jᵀ := by
  obtain ⟨D,hD,h⟩ := trim.lipschitz Q.P.cutoff
  have hd := Q.d.inverse_pos
  refine ⟨2*Q.d.inverse*D,by positivity,?_⟩
  intro N T _ _ m U hu w
  obtain ⟨ha,hb⟩ := Q.P.top.input_rows (Q.center_control hu m) h hD w
  exact ⟨ha.restrict (min_le_right ..),hb.restrict (min_le_right ..)⟩

end Tile.ShellChart
end KS
