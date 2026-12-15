import KSRefinement.TrackEquivariance
import KSRefinement.SiteRotation

/-!
# Color frames for derivatives in the ambient space

A generator transforms by the adjoint matrix at the tail. The same
orthogonal matrix expresses the endpoint momentum components, even
before restricting the ambient endpoints to the group.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {p : Data N} {e : Link N} {j : Fin 3} {n : ℕ}
  {F K : Data N → ℝ}
open Hamiltonian

def colorMatrix (u : SU2) : Decay.Rotation (Fin 3) :=
  ⟨Cube.transportCL u, Cube.transport_square u⟩

theorem spin_gen (u v : SU2) (j : Fin 3) (x : Quat) :
    swing u v (Axial.gen j * x) =
      ∑ i, (colorMatrix u).mat i j • (Axial.gen i * swing u v x) := by
  have he : (∑ i, (colorMatrix u).mat i j • Axial.gen i) = swing u u (Axial.gen j) := by
    change (∑ i, Cube.transport u (Flat.unit j) i • Axial.gen i) = _
    rw [← Cube.embed_apply,Cube.embed_transport]
    have hh : Cube.embed (Flat.unit j) = Axial.gen j := by
      simp [Cube.embed_apply,Flat.unit,Pi.single_apply]
    rw [hh,Axial.adj,← unitary.coe_inv]
    rfl
  rw [← swing_mul u u v,← he,sum_mul]
  simp only [smul_mul_assoc]

variable (g : Gauge N)

omit [NeZero N] in
theorem spin_direction (p : Data N) (e : Link N) (j : Fin 3) :
    spinData g (direction (e,j) p) =
      ∑ i, (colorMatrix (g e.1)).mat i j • direction (e,i) (spinData g p) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [spinData_at,direction,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
    map_zero,smul_zero,sum_const_zero,Prod.mk.injEq,true_and,and_true]
  funext l
  by_cases hl : l = e
  · simp only [hl,spinFrame_at,basis,if_true,sum_apply,Pi.smul_apply,spin_gen]
  simp only [spinFrame_at,basis,if_neg hl,sum_apply,Pi.smul_apply,map_zero,smul_zero,sum_const_zero]

theorem Within.spin_component (hp : Within p) (e : Link N) (j : Fin 3) :
    component (e,j) p =
      ∑ i, (colorMatrix (g e.1)).mat i j * component (e,i) (spinData g p) := by
  simp only [component,drive,← left_coord,momentum,hp.spin_run]
  simp only [spinData_at,
    at_time,spinFrame_at,spinMotion_at]
  rw [← (swing (g e.1) (g (e.1 + axis e.2))).inner_map_map _ (Axial.gen j * p.2.1 e),
    spin_gen,inner_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right,mul_left_comm]

theorem color_contract (u : SU2) (f : Fin 3 → Fin 3 → ℝ) :
    (∑ j, ∑ i, (colorMatrix u).mat i j * ∑ l, (colorMatrix u).mat l j * f i l) =
      ∑ i, f i i := by
  have hp : (colorMatrix u).Preserves (fun _ => 1) := fun _ _ h => False.elim (h rfl)
  simpa only [one_mul] using (colorMatrix u).contract hp f

end KS.Microscopic.Path
