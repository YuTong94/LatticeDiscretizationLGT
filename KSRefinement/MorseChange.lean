import KSRefinement.ClassicalCoordinates
import KSRefinement.RectifiedIntegral
import KSRefinement.SliceGaussian

/-!
# Lebesgue and Gaussian substitution on measurable parts of the Morse ball

The input of the translated map is the full coordinate before subtracting the minimum.
We allow a nonnegative test on the image, including a sharp indicator.
-/
noncomputable section
namespace KS.Flat
open Decay Metric MeasureTheory Real Set
open scoped Matrix ENNReal NNReal

variable {I : Type} [Fintype I] [DecidableEq I] {d : MorseParameters}
  {x y : I → ℝ} {f : (I → ℝ) → ℝ} {s : Set (I → ℝ)} {t : ℝ≥0}

def centeredMorse (f : (I → ℝ) → ℝ) (x y : I → ℝ) := morseMap f x (y-x)

def morseLinear (f : (I → ℝ) → ℝ) (x y : I → ℝ) :=
  (Matrix.toLin' (jacobian (morseMap f x) (y-x))).toContinuousLinearMap

def fromMorse (d : MorseParameters) (f : (I → ℝ) → ℝ) (x w : I → ℝ) :=
  x + inverseMorse f x d.domain w

def morseDensity (f : (I → ℝ) → ℝ) (x : I → ℝ) (t : ℝ≥0) (y : I → ℝ) :=
  gaussianPrefactor I t * exp (-(f y - f x)/t) * morseDet f x (y-x)

variable [PseudoMetricSpace I]
namespace MorseCoordinates
variable (h : MorseCoordinates d f x) (hs : ∀ y ∈ s, ‖y-x‖ ≤ d.domain)
include h

theorem recover (hy : ‖y-x‖ ≤ d.domain) : fromMorse d f x (centeredMorse f x y) = y := by
  rw [fromMorse,centeredMorse,h.undo _ hy,add_sub_cancel]

theorem derivative (hy : ‖y-x‖ ≤ d.domain) :
    HasFDerivAt (centeredMorse f x) (morseLinear f x y) y := by
  have ha := ((h.smooth _ hy 1).differentiableAt (by simp)).hasFDerivAt
  have he : fderiv ℝ (morseMap f x) (y-x) = morseLinear f x y :=
    ContinuousLinearMap.ext (fun u => (jacobian_apply _ _ u).symm)
  rw [he] at ha
  exact ha.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x)

theorem density (t : ℝ≥0) (hy : ‖y-x‖ ≤ d.domain) :
    |(morseLinear f x y).det| * Shell.density t (centeredMorse f x y) = morseDensity f x t y := by
  have hd : |(morseLinear f x y).det| = morseDet f x (y-x) := by
    change |LinearMap.det (Matrix.toLin' (jacobian (morseMap f x) (y-x)))| = _
    rw [LinearMap.det_toLin']
    exact abs_of_pos (h.determinant _ hy)
  have he := h.energy _ hy
  rw [add_sub_cancel] at he
  rw [hd,Shell.density_eq,centeredMorse,morseDensity,he,mul_comm (morseDet _ _ _)]
  congr 3
  change -(2*(t:ℝ))⁻¹*mass (morseMap f x (y-x)) = _
  ring

include hs

theorem within : (∀ y ∈ s, HasFDerivWithinAt (centeredMorse f x) (morseLinear f x y) s y) ∧
    InjOn (centeredMorse f x) s := by
  refine ⟨fun y hy => (h.derivative (hs y hy)).hasFDerivWithinAt,?_⟩
  intro y hy z hz he
  rw [← h.recover (hs y hy),he,h.recover (hs z hz)]

theorem measurable_image (hm : MeasurableSet s) : MeasurableSet (centeredMorse f x '' s) :=
  measurable_image_of_fderivWithin hm (h.within hs).1 (h.within hs).2

theorem gaussian (hm : MeasurableSet s) (ht : t ≠ 0) {W : (I → ℝ) → ℝ≥0∞}
    (hW : Measurable W) :
    (∫⁻ w in centeredMorse f x '' s, W w ∂Shell.law I t) =
      ∫⁻ y in s, ENNReal.ofReal (morseDensity f x t y) * W (centeredMorse f x y) := by
  have hc : Continuous (Shell.density (J := I) t) :=
    continuous_iff_continuousAt.mpr fun w => (Shell.density_deriv t w).continuousAt
  rw [Shell.law_density ht,setLIntegral_withDensity_eq_setLIntegral_mul _
    hc.measurable.ennreal_ofReal hW (h.measurable_image hs hm),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm (h.within hs).1 (h.within hs).2]
  refine setLIntegral_congr_fun hm (Filter.Eventually.of_forall fun y hy => ?_)
  rw [Pi.mul_apply,← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),h.density t (hs y hy)]

end MorseCoordinates
end KS.Flat
