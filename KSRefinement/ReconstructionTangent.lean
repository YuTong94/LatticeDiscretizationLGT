import KSRefinement.ReconstructionEquivariance
import KSRefinement.TangentMinimum

/-!
# Background part of the first derivative

On each centered comparison cube this is the constrained Gaussian
lift in the axial tree gauge. The input is the actual periodic
coarse field, read relative to the output's parent cell.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

theorem local_stationary {v : Target N T → ℝ} (hv : ‖v‖ < Q.P.σ/2/12) (m i : ℕ)
    (e : Source N T k) :
    Q.localAngles m i (v,0) e =
      Q.cubeMinimum m i (pullCoarse (pairRoot N T k e) v) (centralAxis i e) := by
  have hw : pullNoise (pairRoot N T k e) (0 : Source N T k → ℝ) = 0 :=
    norm_le_zero_iff.mp ((pullNoise_norm _ _).trans_eq norm_zero)
  rw [localAngles_apply]
  dsimp only
  rw [hw,map_zero,readAngles]
  have hu := Q.cube_near i ((pullCoarse_norm (pairRoot N T k e) v).trans hv.le)
  have he : Q.free m (cubeInput i (pullCoarse (pairRoot N T k e) v)) 0 =
      Q.minFree m (cubeInput i (pullCoarse (pairRoot N T k e) v)) := by
    change Q.solution _ (Q.input m _ 0) = _
    rw [Q.input_origin hu]
    rfl
  rw [he]
  rfl

theorem first_background (hA : A.Regular) (ha : Q.R.Adequate)
    (m i : ℕ) (v : Target N T → ℝ) (e : Source N T k) :
    Q.firstAngle N T m i (v,0) e =
      tangentMinimum S.c k m i (pullCoarse (pairRoot N T k e) v) (centralAxis i e) := by
  obtain ⟨s,C,hs,_,h⟩ := Q.local_derivatives hA ha 1
  let z := pairRoot N T k e
  let p : ChartData N T k := (v,0)
  have ht := (hasDerivAt_id' (0:ℝ)).smul_const p
  simp only [zero_smul,one_smul] at ht
  have hd := (h N T m i 0 (by rwa [norm_zero])).smooth.differentiableAt (by simp)
  have hd' : HasFDerivAt (Q.localAngles m i) (Q.firstAngle N T m i) ((0:ℝ) • p) := by
    rw [zero_smul]
    exact hd.hasFDerivAt
  have hx := hasDerivAt_pi.mp (hd'.comp_hasDerivAt 0 ht) e
  have hy := hasDerivAt_pi.mp (Q.minimum_derivative hA m i (pullCoarse z v)) (centralAxis i e)
  refine hx.unique (hy.congr_of_eventuallyEq ?_)
  have hv : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).continuousAt.tendsto
  filter_upwards [hv.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using Q.small_cube))] with t ht'
  change Q.localAngles m i (t • v,t • (0:Source N T k → ℝ)) e = _
  rw [smul_zero,Q.local_stationary ht']
  rfl

end KS.Tile.ShellChart
