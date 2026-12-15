import KSRefinement.MinimumEquations
import KSRefinement.TrialSymmetry
import KSRefinement.RepeatEnergy

/-!
# Testing the multiplier equation by a scalar first variation
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Decay Trial Finset Grid
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

variable {I J : Type} [Fintype I] [Fintype J]

theorem map_pair (D : (I → ℝ) →L[ℝ] (J → ℝ)) (c : ℝ)
    (h : ∀ x, mass (D x) = c*mass x) (x y : I → ℝ) :
    (D x) ⬝ᵥ (D y) = c * (x ⬝ᵥ y) := by
  have ha (v : I → ℝ) : D v ⬝ᵥ D v = c * (v ⬝ᵥ v) := by
    simpa only [mass,dotProduct,sq] using h v
  have hh := ha (x+y)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,ha x,ha y,
    dotProduct_comm (D y) (D x),add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm y x] at hh
  linarith

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
  {m : ℕ} {B : Links} {z : Source N T k → ℝ} {p : Target N T → ℝ}

def lagrange (A : Interaction S) (m : ℕ) (B : Links) (p : Target N T → ℝ) :=
  freeEnergy (N := N) (T := T) (k := k) A m 0 B - (pairing p ∘ hard N T k B)

theorem lagrange_deriv (hA : A.Regular) (hz : ‖z‖ < 1/3)
    (hd : DifferentiableAt ℝ (hard N T k B) z) (p : Target N T → ℝ) (m : ℕ) :
    HasFDerivAt (lagrange (k := k) A m B p)
      (fderiv ℝ (freeEnergy A m 0 B) z - (pairing p).comp (fderiv ℝ (hard N T k B) z)) z := by
  have hf := (freeEnergy_smooth A hA m 1 (by norm_num : |(0:ℝ)| ≤ 1) B hz).differentiableAt
    (by simp)
  exact hf.hasFDerivAt.sub (((pairing p).hasFDerivAt (x := hard N T k B z)).comp z hd.hasFDerivAt)

theorem stationary_iff (hA : A.Regular) (hz : ‖z‖ < 1/3)
    (hd : DifferentiableAt ℝ (hard N T k B) z) :
    MultiplierEquation A m B z p ↔ HasFDerivAt (lagrange (k := k) A m B p) (0 : (Source N T k → ℝ) →L[ℝ] ℝ) z := by
  have hh := lagrange_deriv hA hz hd p m
  have he (v : Source N T k → ℝ) :
      (fderiv ℝ (freeEnergy A m 0 B) z - (pairing p).comp (fderiv ℝ (hard N T k B) z)) v =
      v ⬝ᵥ gradVec (freeEnergy A m 0 B) z - v ⬝ᵥ ((hardMatrix N T k B z)ᵀ *ᵥ p) := by
    rw [ContinuousLinearMap.sub_apply,fderiv_grad,ContinuousLinearMap.comp_apply,
      Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,hardMatrix,jacobian_apply,pairing_apply]
  constructor
  · intro h
    convert hh using 1
    ext v
    rw [he,show gradVec (freeEnergy A m 0 B) z = _ from h,sub_self]
    rfl
  intro h
  funext i
  have hv := he (unit i)
  rw [hh.unique h,ContinuousLinearMap.zero_apply,eq_comm,sub_eq_zero] at hv
  simpa [unit,dotProduct,Pi.single_apply] using hv

end KS.Flat
