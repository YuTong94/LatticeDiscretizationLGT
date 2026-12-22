import KSRefinement.PenaltyControl
import KSRefinement.AssignedGauge

/-!
# Frame rotations on the finite fine and coarse color spaces
-/
noncomputable section
namespace KS
open Axial Wilson Cube Grid Decay Hamiltonian
open scoped Matrix Classical RealInnerProductSpace

theorem Cube.color_square (a : Color) : ∑ i, (a i)^2 = 4*‖embed a‖^2 := by
  rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
  simp [embed_apply,Fin.sum_univ_three,gen,axisQ]
  ring

theorem Cube.transport_square (g : SU2) (a : Color) :
    ∑ i, (transport g a i)^2 = ∑ i, (a i)^2 := by
  rw [color_square,color_square,embed_transport,adj_norm]

namespace Flat
open Cover (cell)
open Torus (Bond)

variable {I : Type} [Fintype I]

def spin (g : I → SU2) : (Colored I → ℝ) →L[ℝ] (Colored I → ℝ) :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun x e => Cube.transport (g e.1) (fun j => x (e.1,j)) e.2, by
        intro x y
        funext e
        exact congrFun ((transport_linear (g e.1)).map_add
          (fun i => x (e.1,i)) (fun i => y (e.1,i))) e.2⟩,by
        intro t x
        funext e
        exact congrFun ((transport_linear (g e.1)).map_smul t (fun i => x (e.1,i))) e.2⟩ :
      (Colored I → ℝ) →ₗ[ℝ] (Colored I → ℝ))

theorem spin_apply (g : I → SU2) (x : Colored I → ℝ) (e : Colored I) :
    spin g x e = Cube.transport (g e.1) (fun j => x (e.1,j)) e.2 := rfl

theorem spin_right (g : I → SU2) (x : Colored I → ℝ) :
    spin g (spin g⁻¹ x) = x := by
  funext e
  simp only [spin_apply,Pi.inv_apply]
  exact congrFun (transport_right (g e.1) (fun i => x (e.1,i))) e.2

theorem spin_mass (g : I → SU2) (x : Colored I → ℝ) :
    mass (spin g x) = mass x := by
  rw [mass,mass,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => transport_square (g e) (fun i => x (e,i))

variable {N T k : ℕ} [NeZero N] [NeZero T] {g : Frame}

def fineFrame (N T k : ℕ) (g : Frame) (e : Fine N T k) := g (cell (2^k) (site e.val.1))
def coarseFrame (N T : ℕ) (g : Frame) (e : Bond N T) := g (site e.1)

theorem array_spin (hg : Period N T g) (x : Source N T k → ℝ) :
    array (spin (fineFrame N T k g) x) = action (g ∘ cell (2^k)) (array x) := by
  funext e
  simp only [array,inflate,action,Function.comp_apply]
  split
  · exact (map_zero (transportL _)).symm
  funext i
  rw [spin_apply,fineFrame]
  simp only
  rw [hg _ _ (Cube.split (by positivity : 0 < (2:ℕ)^k) (project_site _)).1]

theorem background_spin (hg : Period N T g) (B : Links) (x : Source N T k → ℝ) :
    background N T k (Axial.gauge g B) (spin (fineFrame N T k g) x) =
      Axial.gauge (g ∘ cell (2^k)) (background N T k B x) := by
  rw [background,array_spin hg,realize_action (by positivity)]
  rfl

theorem hard_spin (hg : Period N T g) (B : Links) (x : Source N T k → ℝ) :
    hard N T k (Axial.gauge g B) (spin (fineFrame N T k g) x) =
      spin (coarseFrame N T g) (hard N T k B x) := by
  funext e
  rw [hard,array_spin hg,constraint_action]
  rfl

end Flat
end KS
