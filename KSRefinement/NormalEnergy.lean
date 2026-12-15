import KSRefinement.HessianPullback
import KSRefinement.LevelCoarea

/-!
# The auxiliary quadratic energy on the normal space
-/
noncomputable section
namespace KS.Flat
open Decay Finset
open scoped Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def normalPair (P : Matrix J I ℝ) : (I → ℝ) →L[ℝ] (I → ℝ) →L[ℝ] ℝ :=
  ∑ j, let f : (I → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (Matrix.toLin' P).toContinuousLinearMap
    f.smulRight f

theorem normalPair_apply (P : Matrix J I ℝ) (x y : I → ℝ) :
    normalPair P x y = (P *ᵥ x) ⬝ᵥ (P *ᵥ y) := by
  simp only [normalPair,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

variable [DecidableEq J]

theorem normalEnergy_pair (P : Matrix J I ℝ) :
    normalEnergy P = fun y => (1/2 : ℝ) • normalPair (flatProjection P) y y := by
  ext y
  rw [normalEnergy,normalPair_apply,smul_eq_mul]
  simp only [mass,dotProduct,pow_two]
  ring

theorem normalEnergy_smooth (P : Matrix J I ℝ) (n : ℕ) :
    ContDiff ℝ n (normalEnergy P) := by
  rw [normalEnergy_pair]
  exact contDiff_const.smul ((normalPair (flatProjection P)).contDiff.clm_apply contDiff_id)

theorem normalEnergy_gradient (P : Matrix J I ℝ) :
    fderiv ℝ (normalEnergy P) = normalPair (flatProjection P) := by
  funext x
  rw [normalEnergy_pair]
  have he := ((normalPair (flatProjection P)).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).const_smul
    (1/2 : ℝ)
  simp only [id_eq] at he
  rw [he.fderiv]
  ext y
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,
    id_eq,normalPair_apply,smul_eq_mul]
  rw [dotProduct_comm (flatProjection P *ᵥ y)]
  ring

theorem normalEnergy_hessian (P : Matrix J I ℝ) (x : I → ℝ) :
    hessian (normalEnergy P) x = (flatProjection P)ᵀ * flatProjection P := by
  ext i j
  rw [hessian,normalEnergy_gradient,(normalPair (flatProjection P)).hasFDerivAt.fderiv,normalPair_apply]
  simp only [unit,Matrix.mulVec_single,Matrix.mul_apply,Matrix.transpose_apply,dotProduct,
    MulOpposite.op_one,one_smul]

end KS.Flat
