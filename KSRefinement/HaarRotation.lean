import KSRefinement.RotatedMatrix

/-!
# Invariance of the Haar Jacobian in color coordinates

The derivative of the right displacement map transforms by the
adjoint action on both sides. Its determinant is unchanged.
-/
noncomputable section
namespace KS.Cube
open Wilson Flat Decay Filter Topology
open scoped Classical

def colorSpin (g : SU2) : Rotation (Fin 3) := ⟨transportCL g,transport_square g⟩

theorem move_transport (g : SU2) (x y : Color) :
    move (rotate (transport g x))⁻¹ (transport g y) = transport g (move (rotate x)⁻¹ y) := by
  rw [move,move,transport_angle,rotate_transport,rotate_transport]
  group

theorem linkJac_eq (x : Color) : linkJac x = (jacobian (move (rotate x)⁻¹) x).det := by
  rw [← Matrix.det_mulVecLin,← Matrix.toLin'_apply']
  have he : Matrix.toLin' (jacobian (move (rotate x)⁻¹) x) =
      (fderiv ℝ (move (rotate x)⁻¹) x).toLinearMap :=
    LinearMap.ext (jacobian_apply _ _)
  rw [he]
  rfl

theorem linkJac_transport (g : SU2) (x : Color) : linkJac (transport g x) = linkJac x := by
  have he : move (rotate (transport g x))⁻¹ ∘ (colorSpin g).op =
      (colorSpin g).op ∘ move (rotate x)⁻¹ := funext (move_transport g x)
  rw [linkJac_eq,linkJac_eq]
  exact (Rotation.carries_jacobian (x := x) (Filter.EventuallyEq.of_eq he)
    (move_deriv _ _) (move_deriv _ _)).det

theorem haar_spin {I : Type} [Fintype I] (d : ℝ) (g : I → SU2) (x : Colored I → ℝ) (i : I) :
    haarJac d (colors (Flat.spin g x) i) = haarJac d (colors x i) := by
  change haarJac d (transport (g i) (colors x i)) = _
  rw [haarJac,haarJac,linkJac_transport]

theorem array_spin_jac {I : Type} [Fintype I] (d : ℝ) (g : I → SU2) (x : Colored I → ℝ) :
    arrayJac d (Flat.spin g x) = arrayJac d x := by
  simp only [arrayJac,haar_spin]

end KS.Cube
