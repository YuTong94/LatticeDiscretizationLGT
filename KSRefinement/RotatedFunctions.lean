import KSRefinement.StationaryRotation

/-!
# Functional calculus under orthogonal coordinate changes

Entrywise integrals commute with the fixed change of basis. This
covers the averaged Hessian and the logarithm on a nonsymmetric
invertible pencil. The square root uses uniqueness in the positive
semidefinite cone.
-/
noncomputable section
namespace KS.Decay
open Flat Filter Topology
open scoped Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

namespace Rotation
open Set
variable {R : Rotation J} {A B : Matrix J J ℝ}

theorem integral {F G : ℝ → Matrix J J ℝ}
    (hf : ∀ i j, ContinuousOn (fun t => F t i j) (Icc 0 1))
    (hg : ∀ i j, ContinuousOn (fun t => G t i j) (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, R.Carries R (F t) (G t)) :
    R.Carries R (Matrix.of fun i j => ∫ t in (0:ℝ)..1, F t i j)
      (Matrix.of fun i j => ∫ t in (0:ℝ)..1, G t i j) := by
  ext i j
  have ha (k : J) (_ : k ∈ Finset.univ) :
      ContinuousOn (fun t => G t i k * R.mat k j) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hg i k).mul continuousOn_const
  have hb (k : J) (_ : k ∈ Finset.univ) :
      ContinuousOn (fun t => R.mat i k * F t k j) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hf k j)
  have he : (∫ t in (0:ℝ)..1, (G t * R.mat) i j) =
      ∫ t in (0:ℝ)..1, (R.mat * F t) i j := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [h t ht]
  simp only [Matrix.mul_apply] at he
  rw [intervalIntegral.integral_finsetSum (fun k hk => (ha k hk).intervalIntegrable),
    intervalIntegral.integral_finsetSum (fun k hk => (hb k hk).intervalIntegrable)] at he
  simpa only [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
    Matrix.mul_apply,Matrix.of_apply] using he

theorem Carries.log (h : R.Carries R A B) (ha : PencilRegular A) :
    R.Carries R (matrixLog A) (matrixLog B) := by
  have he (t : ℝ) : R.Carries R (unitPencil A t) (unitPencil B t) :=
    (carries_one R).add ((h.sub (carries_one R)).smul t)
  have hb : PencilRegular B := fun t ht => ((he t).det.trans_ne (ha t ht))
  exact integral ha.continuous hb.continuous fun t _ =>
    (h.sub (carries_one R)).mul (he t).inverse

open scoped MatrixOrder in
theorem Carries.root (h : R.Carries R A B) (ha : (positiveRoot A).PosDef)
    (hs : positiveRoot A * positiveRoot A = A) (hb : (positiveRoot B).PosDef)
    (ht : positiveRoot B * positiveRoot B = B) :
    R.Carries R (positiveRoot A) (positiveRoot B) := by
  have he := ha.posSemidef.mul_mul_conjTranspose_same R.mat
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at he
  have hp := Matrix.posSemidef_conjTranspose_mul_self (positiveRoot B)
  rw [hb.isHermitian.eq,ht] at hp
  rw [carries_iff,positiveRoot,ite_eq_left hp,CFC.sqrt_eq_iff _ _ hp.nonneg he.nonneg]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (R.mat * positiveRoot A) R.matᵀ R.mat,
    R.left,Matrix.mul_one,Matrix.mul_assoc R.mat (positiveRoot A),hs,carries_iff.mp h]

end Rotation
end KS.Decay
