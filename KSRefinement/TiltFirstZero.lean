import KSRefinement.TiltRotation
import KSRefinement.TreeSpin
import KSRefinement.ShellPairTail

/-!
# No first fluctuation term at the identity

The determinant and Jacobian terms must be included in the symmetry.
The transported inverse charts give equality near the origin, which is
enough to differentiate despite the coordinatewise global cutoffs.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

def constantSpin (N T k : ℕ) [NeZero N] [NeZero T] (a : SU2) :=
  (sourceSpin N T k (fun _ => a)).op

theorem no_fixed_source (x : Source N T k → ℝ) :
    x + constantSpin N T k (halfSpin 0) x + constantSpin N T k (halfSpin 1) x +
      constantSpin N T k (halfSpin 2) x = 0 := by
  funext i
  exact congrFun (no_fixed_color (fun j => x (i.1,j))) i.2

theorem constant_frame (hc : ColorInvariant S.μ (A.atRatio m)) (hu : lift U = 1) (a : SU2) :
    Q.FrameComparison m U U (fun _ => a) := by
  obtain ⟨s,hs,h⟩ := Q.frame_radius
  refine h N T m hc U U _ ?_ (fun _ _ _ => rfl) ?_
  · rw [hu]
    exact identity_flat.weaken hs.le
  rw [hu]
  funext e
  simp [Axial.gauge]

theorem tilt_first_zero (hc : ColorInvariant S.μ (A.atRatio m)) (hu : lift U = 1) (j : ℕ) :
    fderiv ℝ (Q.tilt m U j) 0 = 0 := by
  let f := Q.tilt m U j
  have h (a : SU2) (v) :
      fderiv ℝ f 0 (constantSpin N T k a v) = fderiv ℝ f 0 v := by
    have he := Q.constant_frame hc hu a
    let L := constantSpin N T k a
    have hf : DifferentiableAt ℝ f (L 0) :=
      (Q.tilt_smooth he.left m j 1).differentiable (by simp) _
    have hg : f =ᶠ[𝓝 0] f ∘ L := he.potentials j
    have eq := hg.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hf L.differentiableAt,map_zero,ContinuousLinearMap.fderiv] at eq
    exact (congrArg (fun p : (Source N T k → ℝ) →L[ℝ] ℝ => p v) eq).symm
  ext x
  have hh := congrArg (fderiv ℝ f 0) (no_fixed_source x)
  rw [map_add,map_add,map_add,h,h,h,map_zero] at hh
  change fderiv ℝ f 0 x = 0
  linarith only [hh]

theorem potential_first_zero (hc : ColorInvariant S.μ (A.atRatio m)) (hu : lift U = 1)
    (t : ℝ≥0) : fderiv ℝ (Shell.potential (Q.tilt m U) 5 t) 0 = 0 := by
  have he : Q.near U := (Q.constant_frame hc hu 1).left
  have h (j : ℕ) : HasFDerivAt (𝕜 := ℝ) (Q.tilt m U j) 0 0 := by
    rw [← Q.tilt_first_zero hc hu j]
    exact ((Q.tilt_smooth he m j 1).differentiable (by simp) _).hasFDerivAt
  have hs := HasFDerivAt.fun_sum (u := Finset.range 5) (fun j _ => (h j).const_mul ((t:ℝ)^j))
  simpa only [Shell.potential,smul_zero,Finset.sum_const_zero] using! hs.fderiv

end KS.Tile.ShellChart
