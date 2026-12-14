import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

/-!
# Scalar inverse square-root integral

The full-line parameter t corresponds to the resolvent shift u = t².
Evenness absorbs the factor two from the change of variables.
-/

noncomputable section
open MeasureTheory Real
namespace KS.Decay

/-- Scaling the integrable Cauchy kernel gives the normalization π/√a. -/
theorem scalar_integral {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (a + t^2)⁻¹) ∧
      (∫ t : ℝ, (a + t^2)⁻¹) = Real.pi * (Real.sqrt a)⁻¹ := by
  have hs : 0 < sqrt a := sqrt_pos.mpr ha
  have hrepr : (fun t : ℝ => (a + t^2)⁻¹) =
      (fun t : ℝ => a⁻¹ * (1 + (t / sqrt a)^2)⁻¹) := by
    funext t
    rw [div_pow, sq_sqrt ha.le, ← mul_inv, mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  rw [hrepr]
  constructor
  · exact (integrable_inv_one_add_sq.comp_div hs.ne').const_mul _
  · rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x^2)⁻¹),
      integral_univ_inv_one_add_sq, abs_of_pos hs, smul_eq_mul]
    field_simp
    rw [mul_comm (sqrt a), mul_assoc, ← sq, sq_sqrt ha.le]

end KS.Decay
