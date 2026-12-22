import KSRefinement.SelectedGauge

/-!
# Orthogonal changes of the auxiliary Lebesgue variables
-/
noncomputable section
namespace KS.Decay.Rotation
open Set MeasureTheory
open scoped Matrix Classical ENNReal

theorem lintegral_op {I : Type} [Fintype I] (R : Rotation I) (F : (I → ℝ) → ℝ≥0∞) :
    (∫⁻ x, F x) = ∫⁻ x, F (R.op x) := by
  have hd : |R.mat.det| = 1 := by
    have he := congrArg Matrix.det R.left
    rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at he
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,sq,he,one_pow]
  have hi : Function.Injective (Matrix.toLin' R.mat) :=
    Matrix.mulVec_injective_iff_isUnit.mpr (R.mat.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr (by intro hz; simp [hz] at hd)))
  have hs : Function.Surjective R.mat.mulVec := LinearMap.injective_iff_surjective.mp hi
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := R.mat.mulVec)
    (f' := fun _ => (Matrix.toLin' R.mat).toContinuousLinearMap) volume MeasurableSet.univ
    (fun _ _ => (Matrix.toLin' R.mat).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    (Function.Injective.injOn hi) F
  have ha : |(Matrix.toLin' R.mat).toContinuousLinearMap.det| = 1 := by
    change |LinearMap.det (Matrix.toLin' R.mat)| = _
    rw [Matrix.toLin'_apply',Matrix.det_mulVecLin,hd]
  rw [image_univ_of_surjective hs] at he
  simpa only [Measure.restrict_univ,ha,ENNReal.ofReal_one,
    one_mul,R.mulVec] using he

end KS.Decay.Rotation
