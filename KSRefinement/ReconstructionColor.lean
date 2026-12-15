import KSRefinement.TaylorSymmetry
import KSRefinement.ReconstructionEquivariance
import KSRefinement.Reconstruction

/-!
# Simultaneous color rotations of the single-step Taylor coefficients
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

theorem taylor_spin (hA : A.Regular) (ha : Q.R.Adequate)
    (hc : ColorInvariant S.μ (A.atRatio m)) (a : SU2) (i : ℕ) :
    (∀ p, Q.firstAngle N T m i (dataSpin N T k a p) =
      constantSpin N T k a (Q.firstAngle N T m i p)) ∧
    (∀ p q, Q.secondAngle N T m i (dataSpin N T k a p) (dataSpin N T k a q) =
      constantSpin N T k a (Q.secondAngle N T m i p q)) := by
  obtain ⟨s,C,hs,_,h⟩ := Q.local_derivatives hA ha 2
  have hf : ContDiffAt ℝ 2 (Q.localAngles (N := N) (T := T) m i) 0 := by
    simpa only [Nat.cast_ofNat] using (h N T m i 0 (by rwa [norm_zero])).smooth
  exact (Q.local_spin_germ hc a i).symmetry hf

open Hamiltonian

set_option maxHeartbeats 500000 in
theorem halfSpin_action (d j : Fin 3) (v : Color) :
    transport (halfSpin d) v j = Reconstruction.halfTurn d j (v j) := by
  simp only [Cube.transport,tangentCoord,adj,← unitary.coe_inv]
  change 2 * @inner ℝ (Quaternion ℝ) _ (axisQ j) (axisQ d * embed v * star (axisQ d)) = _
  simp only [embed_apply,Fin.sum_univ_three,gen,
    show axisQ 0 = ⟨0,1,0,0⟩ from rfl,show axisQ 1 = ⟨0,0,1,0⟩ from rfl,
    show axisQ 2 = ⟨0,0,0,1⟩ from rfl]
  fin_cases d <;> fin_cases j <;>
    norm_num [axisQ,Reconstruction.halfTurn,
      Quaternion.inner_def,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,
      Quaternion.mul_imK] <;> ring_nf <;> rfl

theorem halfSpin_source (d : Fin 3) (x : Source N T k → ℝ) :
    constantSpin N T k (halfSpin d) x = Reconstruction.rotate d x :=
  funext fun j => halfSpin_action d j.2 (fun l => x (j.1,l))

theorem halfSpin_data (d : Fin 3) (p : ChartData N T k) :
    dataSpin N T k (halfSpin d) p =
      (Reconstruction.rotate d p.1,Reconstruction.rotate d p.2) :=
  Prod.ext (funext fun j => halfSpin_action d j.2 (fun l => p.1 (j.1,l)))
    (halfSpin_source d p.2)

end KS.Tile.ShellChart
