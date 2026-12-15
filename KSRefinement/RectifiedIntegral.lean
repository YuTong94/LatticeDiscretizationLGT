import KSRefinement.LevelDeterminant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables for the full constraint chart

On any measurable part of the box the linear observable after the
substitution is exactly the nonlinear constraint before substitution.
The nonnegative formula needs no integrability assumption.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Metric Set
open scoped Matrix ENNReal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {r η : ℝ} {s : Set (X → ℝ)}

def rectLinear (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (z : X → ℝ) := (Matrix.toLin' (1 + liftMatrix L R f z)).toContinuousLinearMap

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem on_set (hs : ∀ z ∈ s, ‖z‖ ≤ r) :
    (∀ z ∈ s, HasFDerivWithinAt (rectify L R f) (rectLinear L R f z) s z) ∧
      InjOn (rectify L R f) s :=
  ⟨fun z hz => (rectify_derivative L R (h.diff (hs z hz))).hasFDerivWithinAt,
   fun _ hx _ hz => h.injective (hs _ hx) (hs _ hz)⟩

theorem image_measurable (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r) :
    MeasurableSet (rectify L R f '' s) :=
  measurable_image_of_fderivWithin hm (h.on_set hs).1 (h.on_set hs).2

theorem inverse_continuous (hs : ∀ z ∈ s, ‖z‖ ≤ r) :
    ContinuousOn (unrectify L R f r) (rectify L R f '' s) := by
  apply LipschitzOnWith.continuousOn (K := 2)
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
  rw [h.undo (hs _ hx),h.undo (hs _ hz),dist_eq_norm,dist_eq_norm]
  simpa using h.lower (hs _ hx) (hs _ hz)

theorem abs_det {z : X → ℝ} (hz : ‖z‖ ≤ r) :
    |(rectLinear L R f z).det| = rectDet L R f z := by
  change |LinearMap.det (Matrix.toLin' (1 + liftMatrix L R f z))| = _
  rw [LinearMap.det_toLin']
  exact abs_of_pos (h.rect_pos hz)

theorem rectified_lintegral (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞) :
    (∫⁻ z in s, U (f z) z) = ∫⁻ u in rectify L R f '' s,
      let z := unrectify L R f r u
      ENNReal.ofReal (rectDet L R f z)⁻¹ * U (L *ᵥ u) z := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (h.on_set hs).1 (h.on_set hs).2]
  refine setLIntegral_congr_fun hm (Filter.Eventually.of_forall fun z hz => ?_)
  dsimp only
  have hr := hs z hz
  have hp := h.rect_pos hr
  rw [h.abs_det hr,h.undo hr,rectify_constraint _ _ h.right,ENNReal.ofReal_inv_of_pos hp,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top]

theorem rectified_integral (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (U : (Y → ℝ) → (X → ℝ) → ℝ) :
    (∫ z in s, U (f z) z) = ∫ u in rectify L R f '' s,
      let z := unrectify L R f r u
      (rectDet L R f z)⁻¹ * U (L *ᵥ u) z := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (h.on_set hs).1 (h.on_set hs).2]
  refine setIntegral_congr_fun hm fun z hz => ?_
  dsimp only
  have hr := hs z hz
  rw [h.abs_det hr,h.undo hr,rectify_constraint _ _ h.right,smul_eq_mul,
    mul_inv_cancel_left₀ (h.rect_pos hr).ne']

end LevelChart
end KS.Decay
