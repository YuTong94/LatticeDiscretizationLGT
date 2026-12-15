import KSRefinement.MorseGerm

/-!
# Equality of the Morse input under matching classical data

For a fixed small background the two energies agree on a neighborhood
of their common center. The local inverses are then the same even if
their trimming functions and inversion domains are different.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

open Decay Cube
variable {U : SpaceTime N T} {d : Degree 5}


structure SameSlice (m : ℕ) (U : SpaceTime N T) : Prop where
  left : Q.near U
  right : P.near U
  origin : Q.center m U = P.center m U
  energy : Q.energy m U =ᶠ[𝓝 (Q.center m U)] P.energy m U
  solve : Q.solution U =ᶠ[𝓝 (Q.center m U)] P.solution U

theorem same_slice (hA : A.Regular) (hB : B.Regular) (h : SameClassical A B m) (i : ℕ) :
    ∀ᶠ x in 𝓝 (0:LogField), Q.SameSlice P m (cubeInput i x) := by
  have he := Q.same_energies P h i
  have ht := (Q.center_order hA m i).tendsto
  filter_upwards [near_zero Q.small_cube,near_zero P.small_cube,Q.same_center P hA hB he,
    ht.eventually he.eventuallyEq_nhds,ht.eventually (Q.solve_germ P i).eventuallyEq_nhds]
    with x hx hx' hc hf hs
  have hv : Tendsto (fun z : CubeSlice i k => (x,z)) (𝓝 (Q.cubeCenter m i x))
      (𝓝 (Q.centerPair m i x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨Q.cube_near i hx.le,P.cube_near i hx'.le,congrArg Prod.snd hc,
    hv.eventually hf,hv.eventually hs⟩

theorem input_limit (hu : Q.near U) (m : ℕ) :
    Tendsto (Q.input m U) (𝓝 0) (𝓝 (Q.center m U)) := by
  rw [← Q.input_origin hu m]
  exact (Q.input_smooth hu m 1).continuous.continuousAt

theorem input_minus_center (m : ℕ) (U : SpaceTime N T) (y : Source N T k → ℝ) :
    Q.input m U y - Q.center m U = Q.shiftInput m U y :=
  add_sub_cancel_left _ _

namespace SameSlice
variable {Q : ShellChart A k} {P : ShellChart B k} (h : Q.SameSlice P m U)
include h

theorem forward : Q.forward m U =ᶠ[𝓝 0] P.forward m U := by
  unfold ShellChart.forward
  rw [← h.origin]
  exact map_germ h.energy

theorem inputs : Q.input m U =ᶠ[𝓝 0] P.input m U := by
  letI := fineMetric N T k
  have ht := (Q.input_limit h.left m).sub (tendsto_const_nhds (x := Q.center m U))
  rw [sub_self] at ht
  have he : Tendsto (Q.shiftInput m U) (𝓝 0) (𝓝 0) := by
    simpa only [input_minus_center] using ht
  filter_upwards [he.eventually h.forward,he.eventually (near_zero P.d.domain_pos),
    near_zero (half_pos Q.P.cutoff),near_zero (half_pos P.P.cutoff)] with y hy hy' ha hb
  have hl : ‖Q.input m U y - P.center m U‖ ≤ P.d.domain := by
    rw [← h.origin,input_minus_center]
    exact hy'.le
  have hr := ((P.center_control h.right m).2.coordinates (d := P.d)).recover hl
  rw [centeredMorse,← h.origin,Q.input_minus_center] at hr
  have hh : morseMap (P.energy m U) (Q.center m U) (Q.shiftInput m U y) = y := by
    rw [h.origin]
    exact hy.symm.trans ((Q.forward_shift h.left m y).trans (trimBox_inside Q.P.cutoff ha.le))
  rw [hh] at hr
  change _ = fromMorse P.d (P.energy m U) (P.center m U) (trimBox P.P.u y)
  rw [trimBox_inside P.P.cutoff hb.le,← h.origin,hr]

theorem field : Q.fieldAtMin m U = P.fieldAtMin m U := by
  change background _ _ _ _ (Q.solution U (Q.center m U)) =
    background _ _ _ _ (P.solution U (P.center m U))
  rw [← h.origin,h.solve.eq_of_nhds]

theorem jacobian (z : Point N T) : Q.jacobianRoot m U z = P.jacobianRoot m U z := by
  have he := Q.R.valid.size.box.jac_eq P.R.valid.size.box
  simp only [jacobianRoot,← h.origin,h.solve.eq_of_nhds,log_germ h.energy,he]

end SameSlice
end KS.Tile.ShellChart
