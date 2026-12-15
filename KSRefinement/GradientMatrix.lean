import KSRefinement.DecayRows

/-!
# Coordinate gradients, pullbacks and the auxiliary normal term
-/
noncomputable section
namespace KS.Flat
open Decay Finset
open scoped Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {f : (I → ℝ) → ℝ} {g : (J → ℝ) → I → ℝ} {x : I → ℝ} {y : J → ℝ}

theorem fderiv_grad (f : (I → ℝ) → ℝ) (x u : I → ℝ) :
    fderiv ℝ f x u = u ⬝ᵥ gradVec f x := by
  have he := congrArg (fderiv ℝ f x) (expand_units u).symm
  simpa only [map_sum,map_smul,smul_eq_mul] using he

theorem hessian_symm (hf : ContDiffAt ℝ 2 f x) : (hessian f x)ᵀ = hessian f x := by
  ext i j
  exact hf.isSymmSndFDerivAt (by norm_num) _ _

theorem gradVec_derivative (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (gradVec f) (Matrix.toLin' (hessian f x)).toContinuousLinearMap x := by
  let A := fderiv ℝ (fderiv ℝ f) x
  let B (i : I) := (ContinuousLinearMap.apply ℝ ℝ (unit i)).comp A
  have he : HasFDerivAt (gradVec f) (ContinuousLinearMap.pi B) x := by
    apply hasFDerivAt_pi.mpr
    exact fun i => (ContinuousLinearMap.apply ℝ ℝ (unit i)).hasFDerivAt.comp x
      (twice hf).hasFDerivAt
  convert he using 1
  ext u i
  change (hessian f x *ᵥ u) i = A u (unit i)
  have hh := congrArg (fun v => A v (unit i)) (expand_units u).symm
  rw [← hessian_symm hf,Matrix.mulVec,dotProduct]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul] at hh
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans hh.symm

theorem gradVec_comp (hf : DifferentiableAt ℝ f (g y))
    {D : Matrix I J ℝ} (hg : HasFDerivAt g (Matrix.toLin' D).toContinuousLinearMap y) :
    gradVec (f ∘ g) y = Dᵀ *ᵥ gradVec f (g y) := by
  ext j
  rw [gradVec,fderiv_comp y hf hg.differentiableAt,hg.fderiv,ContinuousLinearMap.comp_apply,
    fderiv_grad]
  change (D *ᵥ unit j) ⬝ᵥ gradVec f (g y) = _
  simp [unit,Matrix.mulVec_single,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem gradVec_add {h : (I → ℝ) → ℝ} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    gradVec (fun v => f v + h v) x = gradVec f x + gradVec h x := by
  ext i
  rw [gradVec,fderiv_add hf hh]
  rfl

omit [DecidableEq I] in
theorem projection_square {L : Matrix J I ℝ} (hr : L * normal L = 1) :
    flatProjection L * flatProjection L = flatProjection L := by
  rw [← normal_projection,Matrix.mul_assoc,← Matrix.mul_assoc L,hr,Matrix.one_mul]

theorem gradVec_normal {L : Matrix J I ℝ} (hr : L * normal L = 1) (x : I → ℝ) :
    gradVec (normalEnergy L) x = flatProjection L *ᵥ x := by
  ext i
  rw [gradVec,normalEnergy_gradient,normalPair_apply,dotProduct_comm,← projection_symm L,
    Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,projection_symm,Matrix.mulVec_mulVec,
    projection_square hr]
  simp [unit,dotProduct,Pi.single_apply]

end KS.Flat
