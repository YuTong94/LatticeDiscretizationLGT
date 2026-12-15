import KSRefinement.PatchEquations

/-!
# Recovering the error from the two Euler residuals

Split the displacement with the orthogonal section. On the kernel
the multiplier drops out of the force. The normal displacement is
given directly by the residual of the blocking equation.
-/
noncomputable section
namespace KS.Decay
open scoped Matrix Classical

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {L : Matrix J I ℝ} {H : Matrix I I ℝ} {a t : J → ℝ} {y : I → ℝ}

def forceInverse (L : Matrix J I ℝ) (H : Matrix I I ℝ) :=
  (flatHessian L H)⁻¹ * (1-flatProjection L)ᵀ

def blockInverse (L : Matrix J I ℝ) (H : Matrix I I ℝ) :=
  (flatHessian L H)⁻¹ * ((flatProjection L)ᵀ - (1-flatProjection L)ᵀ*H) * normal L

theorem euler_error (hr : L * normal L = 1)
    (hi : (flatHessian L H)⁻¹ * flatHessian L H = 1) (hy : L *ᵥ y = a)
    (he : H *ᵥ y = Lᵀ *ᵥ t) (x : I → ℝ) (p : J → ℝ) :
    x-y = forceInverse L H *ᵥ (H *ᵥ x - Lᵀ *ᵥ p) +
      blockInverse L H *ᵥ (L *ᵥ x - a) := by
  let P := flatProjection L
  let K := (1 : Matrix I I ℝ) - P
  have hk : L * K = 0 := by
    rw [show K = 1 - flatProjection L by rfl,Matrix.mul_sub,Matrix.mul_one,← normal_projection,
      ← Matrix.mul_assoc,hr,Matrix.one_mul,sub_self]
  have hn (v : J → ℝ) : Kᵀ *ᵥ (Lᵀ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hk,Matrix.transpose_zero,Matrix.zero_mulVec]
  have hp : P *ᵥ (x-y) = normal L *ᵥ (L *ᵥ x - a) := by
    rw [← hy,← Matrix.mulVec_sub,Matrix.mulVec_mulVec,normal_projection]
  have hd : flatHessian L H *ᵥ (x-y) =
      Kᵀ *ᵥ (H *ᵥ x - Lᵀ *ᵥ p) + (Pᵀ-Kᵀ*H) *ᵥ (normal L *ᵥ (L *ᵥ x - a)) := by
    change (Kᵀ*H*K + Pᵀ*P) *ᵥ (x-y) = _
    have hv : K *ᵥ (x-y) = (x-y) - P *ᵥ (x-y) := by
      rw [show K = 1-P by rfl,Matrix.sub_mulVec,Matrix.one_mulVec]
    rw [← hp,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hv,
      ← Matrix.mulVec_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      Matrix.mulVec_sub]
    simp only [Matrix.mulVec_sub,he,hn]
    abel
  calc
    x-y = (flatHessian L H)⁻¹ *ᵥ (flatHessian L H *ᵥ (x-y)) := by
      rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]
    _ = _ := by
      rw [hd,Matrix.mulVec_add,forceInverse,blockInverse]
      simp only [← Matrix.mulVec_mulVec]
      rfl

variable [PseudoMetricSpace Z] {f : I → Z} {c : J → Z} {η C D : ℝ}

theorem euler_rows (hη : 0 ≤ η) (hc : 0 ≤ C)
    (hh : ExpRows f f η C H) (hp : ExpRows f f η C (flatProjection L))
    (hk : ExpRows f f η C (1-flatProjection L)) (hr : ExpRows f c η C (normal L))
    (hi : ExpRows f f η D (flatHessian L H)⁻¹) :
    ExpRows f f η (D*C) (forceInverse L H) ∧
      ExpRows f c η (D*(C+C*C)*C) (blockInverse L H) := by
  have ht : ExpRows f f η C (1-flatProjection L)ᵀ := by
    rw [Matrix.transpose_sub,Matrix.transpose_one,projection_symm]
    exact hk
  refine ⟨hi.mul ht hη hc,?_⟩
  rw [blockInverse,projection_symm]
  exact (hi.mul (hp.sub (ht.mul hh hη hc)) hη (by positivity)).mul hr hη hc

end KS.Decay
