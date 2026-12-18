import KSRefinement.GlobalTilt

/-!
# Smoothness of the hard solution throughout the extended tilt

The chart used to prove estimates on the minimum can have a different
radius. On an open neighborhood of each evaluation point its inverse
agrees with the smooth inverse in the Haar chart.
-/
noncomputable section
namespace KS.Flat
open Cube Decay Torus Wilson Metric Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

theorem derivative_of_rectify {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ}
    {R : Matrix X Y ℝ} {f : (X → ℝ) → Y → ℝ} {y z : X → ℝ} {r η : ℝ}
    (h : LevelChart p L R f r η) (hz : ‖z‖ < r)
    (he : rectify L R f z = (1-R*L) *ᵥ y) :
    HasFDerivAt (levelMap L R f r)
      (Matrix.toLin' (levelMatrix L R f z)).toContinuousLinearMap y ∧
    ∀ n : ℕ, ContDiffAt ℝ n (levelMap L R f r) y := by
  have hi := h.smooth_inverse hz
  rw [he] at hi
  let K := (Matrix.toLin' (1-R*L)).toContinuousLinearMap
  refine ⟨?_,fun n => (hi.2 n).comp y K.contDiff.contDiffAt⟩
  have hd := hi.1.comp y K.hasFDerivAt
  rw [levelMatrix,Matrix.toLin'_apply',Matrix.mulVecLin_mul]
  exact hd

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {δ ε ω ℓ u c : ℝ} {B : Bond N T → SU2} {d : MorseParameters} {R : Radii k}
  {f : (Source N T k → ℝ) → ℝ} {x y : Source N T k → ℝ}

namespace TrimBounds
variable (h : TrimBounds R d δ ε ω ℓ u)
    (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
    (hv : d.Valid N T k (coarseField B) δ f x)
include h hv

theorem free_size (hy : ‖y-x‖ ≤ 2*d.inverse*u) :
    ‖hardSolve N T k (coarseField B) d.r y‖ < min R.d (1/3) := by
  refine (SliceBounds.nearby hv (hy.trans h.inner_range)).size.trans_lt
    (lt_of_le_of_lt ?_ h.chart)
  apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two d.bound).le
  linarith [norm_sub_norm_le y x,hv.1.minimum.size]

include hc hB

theorem rectify_solve (hy : ‖y-x‖ ≤ 2*d.inverse*u) :
    rectify (baseMatrix N T k (coarseField B)) (hardSection N T k (coarseField B))
        (hard N T k (coarseField B)) (hardSolve N T k (coarseField B) d.r y) =
      hardKernel N T k (coarseField B) *ᵥ y := by
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  have hz := SliceBounds.nearby hv (hy.trans h.inner_range)
  have hs := ((h.free_size hv hy).le.trans (min_le_left ..)).trans R.valid.size.outer
  exact (rectify_iff _ _ hh.chart.right _ _).mpr ⟨(hh.exact _ hs).mpr hz.exact,hz.kernel⟩

theorem agree (hy : ‖y-x‖ < 2*d.inverse*u) :
    hardSolve N T k (coarseField B) d.r =ᶠ[𝓝 y] hardSolve N T k (coarseField B) R.r := by
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
    (gt_mem_nhds hy)] with z hz
  change ‖z-x‖ < 2*d.inverse*u at hz
  have hs := ((h.free_size hv hz.le).le.trans (min_le_left ..)).trans R.valid.size.outer
  have he := h.rectify_solve hc hB hv hz.le
  unfold hardKernel at he
  symm
  rw [hardSolve,levelMap,← he]
  exact hh.chart.undo hs

theorem derivative (hy : ‖y-x‖ < 2*d.inverse*u) :
    HasFDerivAt (hardSolve N T k (coarseField B) d.r)
      (Matrix.toLin' (solutionMatrix N T k (coarseField B) d.r y)).toContinuousLinearMap y ∧
    ∀ n : ℕ, ContDiffAt ℝ n (hardSolve N T k (coarseField B) d.r) y := by
  have hh := R.valid.localChart (h.toSliceBounds.output hc) hB
  have hs := ((h.free_size hv hy.le).trans_le (min_le_left ..)).trans_le R.valid.size.outer
  have he := h.agree hc hB hv hy
  obtain ⟨hd,hs'⟩ := derivative_of_rectify hh.chart hs (y := y)
    (h.rectify_solve hc hB hv hy.le)
  exact ⟨hd.congr_of_eventuallyEq he,fun n => (hs' n).congr_of_eventuallyEq he⟩

end TrimBounds
end KS.Flat
