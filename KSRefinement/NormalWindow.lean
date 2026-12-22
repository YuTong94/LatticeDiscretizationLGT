import KSRefinement.NormalGaussian

/-!
# Retaining an arbitrary measurable Gaussian window

The probability refers to independent variables indexed by the
coarse constraints. No estimate depending on the number of fine
variables is needed in this identity.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set
open scoped Matrix NNReal ENNReal

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
  {L : Matrix Y X ℝ} {D : Matrix Y Y ℝ} {t : ℝ≥0} {b : Set (Y → ℝ)}

def windowWeight (L : Matrix Y X ℝ) (D : Matrix Y Y ℝ) (t : ℝ≥0) (b : Set (Y → ℝ)) :=
  (D.mulVec ⁻¹' b).indicator (fun v => ENNReal.ofReal (normalDensity L t v))

theorem mulVec_continuous (D : Matrix Y Y ℝ) : Continuous D.mulVec :=
  (Matrix.toLin' D).continuous_of_finiteDimensional

theorem matrix_change (hd : 0 < D.det) (F : (Y → ℝ) → ℝ≥0∞) :
    (∫⁻ v, F v) = ∫⁻ w, ENNReal.ofReal D.det * F (D *ᵥ w) := by
  have hi : Function.Injective (Matrix.toLin' D) :=
    Matrix.mulVec_injective_iff_isUnit.mpr (D.isUnit_iff_isUnit_det.mpr hd.ne'.isUnit)
  have hs : Function.Surjective D.mulVec := LinearMap.injective_iff_surjective.mp hi
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := D.mulVec)
    (f' := fun _ => (Matrix.toLin' D).toContinuousLinearMap) volume MeasurableSet.univ
    (fun _ _ => (Matrix.toLin' D).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    (Function.Injective.injOn hi) F
  have ha : |(Matrix.toLin' D).toContinuousLinearMap.det| = D.det := by
    change |LinearMap.det (Matrix.toLin' D)| = _
    rw [Matrix.toLin'_apply',Matrix.det_mulVecLin,abs_of_pos hd]
  rwa [image_univ_of_surjective hs,Measure.restrict_univ,ha] at he

namespace NormalCoords
variable (h : NormalCoords L D)
include h

theorem window_measurable (t : ℝ≥0) (hb : MeasurableSet b) :
    Measurable (windowWeight L D t b) :=
  (h.measurable t).ennreal_ofReal.indicator ((mulVec_continuous D).measurable hb)

theorem window_integral (ht : t ≠ 0) (hb : MeasurableSet b) :
    (∫⁻ v, windowWeight L D t b v) = Shell.law Y t b := by
  rw [Shell.law_density ht,withDensity_apply _ hb,← lintegral_indicator hb]
  conv_rhs => rw [matrix_change h.positive]
  apply lintegral_congr
  intro v
  dsimp only [windowWeight]
  by_cases hv : D *ᵥ v ∈ b
  · rw [indicator_of_mem (show v ∈ D.mulVec ⁻¹' b from hv),indicator_of_mem hv,
      h.density,ENNReal.ofReal_mul h.positive.le]
  rw [indicator_of_notMem (show v ∉ D.mulVec ⁻¹' b from hv),indicator_of_notMem hv,mul_zero]

theorem integrate [DecidableEq X] (right : L * normal L = 1)
    (ht : t ≠ 0) (hb : MeasurableSet b) {U : (X → ℝ) → ℝ≥0∞} (hu : Measurable U) :
    Shell.law Y t b * (∫⁻ x, U x) = ∫⁻ a, ∫⁻ y,
      windowWeight L D t b (L *ᵥ y) * U ((1-flatProjection L) *ᵥ y + normal L *ᵥ a) := by
  have hh := exchange_weighted right (h.window_measurable t hb) hu
  rwa [h.window_integral ht hb,normal_projection] at hh

end NormalCoords
end KS.Decay
