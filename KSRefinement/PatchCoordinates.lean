import KSRefinement.LinkArrayChart
import KSRefinement.MovingDensity

/-!
# From logarithmic output densities to Haar densities

The coarse coordinate map is the inverse chart around the prescribed
field. Its density at the center has a field-independent denominator.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric
open scoped ENNReal

variable {I : Type} [Fintype I] {B U : I → SU2} {d : ℝ}

def linkLog (B U : I → SU2) (i : I × Fin 3) := angle (U i.1 * (B i.1)⁻¹) i.2

omit [Fintype I] in
theorem linkLog_continuous (B : I → SU2) : Continuous (linkLog B) :=
  continuous_pi fun i => (continuous_apply i.2).comp
    (continuous_angle.comp ((continuous_apply i.1).mul continuous_const))

omit [Fintype I] in
@[simp] theorem linkLog_self (B : I → SU2) : linkLog B B = 0 := by
  funext i
  simp [linkLog]

omit [Fintype I] in
theorem linksAt_log (h : U ∈ arrayPatch d B) : linksAt B (linkLog B U) = U := by
  funext i
  have he : U i * (B i)⁻¹ ∈ patch d := h i (mem_univ i)
  change rotate (angle (U i * (B i)⁻¹)) * B i = U i
  rw [rotate_angle he.1,inv_mul_cancel_right]

namespace LinkBox
variable (h : LinkBox d)
include h

omit [Fintype I] in
theorem self_mem (B : I → SU2) : B ∈ arrayPatch d B := by
  intro i _
  change B i * (B i)⁻¹ ∈ patch d
  rw [mul_inv_cancel]
  exact h.one_mem

theorem log_lt (hu : U ∈ arrayPatch d B) : ‖linkLog B U‖ < d :=
  (colors_norm_lt h.pos).mpr fun i => (show U i * (B i)⁻¹ ∈ patch d from hu i (mem_univ _)).2

theorem log_linksAt (B : I → SU2) {x : I × Fin 3 → ℝ} (hx : ‖x‖ < d) :
    linkLog B (linksAt B x) = x := by
  funext i
  rw [linkLog,linksAt,mul_inv_cancel_right,h.inverse _ ((colors_norm_lt h.pos).mp hx i.1)]
  rfl

end LinkBox

def ratioDensity (d : ℝ) (B : I → SU2) (v : (I × Fin 3 → ℝ) → ℝ) (U : I → SU2) :=
  ENNReal.ofReal (v (linkLog B U) / arrayJac d (linkLog B U))

theorem ratioDensity_self (d : ℝ) (B : I → SU2) (v : (I × Fin 3 → ℝ) → ℝ) :
    ratioDensity d B v B = ENNReal.ofReal (v 0 / linkScale d ^ Fintype.card I) := by
  rw [ratioDensity,linkLog_self,arrayJac_zero]

theorem LinkBox.transfer (h : LinkBox d) {μ : Measure (I → SU2)}
    {s : Set (I → SU2)} (ho : IsOpen s) (hs : s ⊆ arrayPatch d B)
    {v : (I × Fin 3 → ℝ) → ℝ} (hc : Continuous v)
    (he : ∀ e, MeasurableSet e → e ⊆ s → μ e =
      ∫⁻ a in ball 0 d, ENNReal.ofReal (v a) * e.indicator (fun _ => 1) (linksAt B a)) :
    PatchDensity μ (RP.Cut.law I) s (ratioDensity d B v) := by
  have hv := linkLog_continuous B
  have hj := (arrayJac_smooth (I := I) d 0).continuous
  refine ⟨ho,ENNReal.continuous_ofReal.comp_continuousOn ((hc.comp hv).continuousOn.div (hj.comp hv).continuousOn
    (fun _ hu => (h.array_pos (h.log_lt (hs hu))).ne')),?_⟩
  intro e hm hin
  have hr : Measurable (ratioDensity d B v) :=
    ((hc.comp hv).measurable.div (hj.comp hv).measurable).ennreal_ofReal
  have hw := h.array_integral B (hr.indicator hm)
  rw [setLIntegral_indicator hm,inter_eq_self_of_subset_left (hin.trans hs)] at hw
  rw [he e hm hin,hw]
  refine setLIntegral_congr_fun measurableSet_ball (Filter.Eventually.of_forall fun a ha => ?_)
  have hx := mem_ball_zero_iff.mp ha
  by_cases hu : linksAt B a ∈ e
  · rw [indicator_of_mem hu,indicator_of_mem hu,mul_one,ratioDensity,h.log_linksAt B hx,
      ← ENNReal.ofReal_mul (h.array_pos hx).le,mul_div_cancel₀ _ (h.array_pos hx).ne']
  rw [indicator_of_not_mem hu,indicator_of_not_mem hu,mul_zero,mul_zero]

end KS.Cube
