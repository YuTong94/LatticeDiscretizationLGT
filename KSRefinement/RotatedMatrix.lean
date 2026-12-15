import KSRefinement.SiteRotation

/-!
# Transporting rectangular and square matrices by two rotations

The normal section and the two orthogonal projections commute with
transport. The inverse identity also covers a singular matrix using
the nonsingular inverse convention.
-/
noncomputable section
namespace KS.Decay
open Flat Finset Filter Topology
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Rotation
variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
  {R : Rotation I} {S : Rotation J} {T : Rotation K}
  {A A' : Matrix J I ℝ} {B B' : Matrix K J ℝ} {M M' : Matrix I I ℝ}

def Carries (R : Rotation I) (S : Rotation J) (A A' : Matrix J I ℝ) :=
  A' * R.mat = S.mat * A

theorem carries_iff : R.Carries S A A' ↔ A' = S.mat * A * R.matᵀ := by
  constructor
  · intro h
    rw [← show A' * R.mat = S.mat * A from h,Matrix.mul_assoc,R.right,Matrix.mul_one]
  intro h
  rw [Carries,h,Matrix.mul_assoc,R.left,Matrix.mul_one]

theorem carries_one (R : Rotation I) : R.Carries R 1 1 := by
  rw [Carries,Matrix.one_mul,Matrix.mul_one]

theorem carries_of_apply (h : ∀ x, A' *ᵥ R.op x = S.op (A *ᵥ x)) : R.Carries S A A' := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,mulVec,mulVec,h]

theorem carries_jacobian {f g : (I → ℝ) → J → ℝ} {x : I → ℝ}
    (he : g ∘ R.op =ᶠ[𝓝 x] S.op ∘ f)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (R.op x)) :
    R.Carries S (jacobian f x) (jacobian g (R.op x)) := by
  apply carries_of_apply
  intro v
  rw [jacobian_apply,jacobian_apply]
  have h := congrArg (fun l => l v) (he.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_comp x hg R.op.differentiableAt,
    fderiv_comp x S.op.differentiableAt hf,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply] using h

namespace Carries

theorem apply (h : R.Carries S A A') (x : I → ℝ) :
    A' *ᵥ R.op x = S.op (A *ᵥ x) := by
  rw [← R.mulVec,← S.mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h]

theorem mul (h : S.Carries T B B') (g : R.Carries S A A') :
    R.Carries T (B*A) (B'*A') := by
  rw [Carries,Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem transpose (h : R.Carries S A A') : S.Carries R Aᵀ A'ᵀ := by
  rw [carries_iff,carries_iff.mp h,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.mul_assoc]

theorem add (h : R.Carries S A A') {D D' : Matrix J I ℝ} (g : R.Carries S D D') :
    R.Carries S (A+D) (A'+D') := by
  rw [Carries,Matrix.add_mul,Matrix.mul_add,h,g]

theorem sub (h : R.Carries S A A') {D D' : Matrix J I ℝ} (g : R.Carries S D D') :
    R.Carries S (A-D) (A'-D') := by
  rw [Carries,Matrix.sub_mul,Matrix.mul_sub,h,g]

theorem smul (h : R.Carries S A A') (t : ℝ) : R.Carries S (t • A) (t • A') := by
  rw [Carries,Matrix.smul_mul,Matrix.mul_smul,h]

theorem inverse (h : R.Carries R M M') : R.Carries R M⁻¹ M'⁻¹ := by
  rw [carries_iff,carries_iff.mp h,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv R.left,Matrix.inv_eq_left_inv R.right,Matrix.mul_assoc]

theorem det (h : R.Carries R M M') : M'.det = M.det := by
  rw [carries_iff.mp h,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
    ← Matrix.det_mul,R.right,Matrix.det_one,one_mul]

theorem section_map (h : R.Carries S A A') : S.Carries R (normal A) (normal A') :=
  h.transpose.mul (h.mul h.transpose).inverse

theorem projection (h : R.Carries S A A') :
    R.Carries R (flatProjection A) (flatProjection A') := by
  rw [← normal_projection,← normal_projection]
  exact h.section_map.mul h

theorem penalty (h : R.Carries S A A') (x : I → ℝ) :
    normalEnergy A' (R.op x) = normalEnergy A x := by
  rw [normalEnergy,normalEnergy,h.projection.apply,R.mass_eq]

end Carries
end Rotation
end KS.Decay
