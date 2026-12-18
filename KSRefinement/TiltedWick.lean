import KSRefinement.YMWick
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Pairing with a root insertion in the tilted law

The new term fixes one coordinate of the potential derivative. Its
integrability follows from the slope bound already used for (9).
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset
open scoped NNReal

variable {I J : Type} [Fintype J] [DecidableEq J] {t : ℝ≥0} {D : ℝ} {V : Row J → ℝ}

theorem Slope.direction (h : Slope V D) (w x : Row J) :
    |fderiv ℝ V x w| ≤ (∑ i, |w i|) * D := by
  rw [basis_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h x i) (abs_nonneg _)

theorem Slope.mul_deriv (h : Slope V D) {f : Row J → ℝ}
    {μ : Measure (Row J)} (hf : Integrable f μ) (w : Row J) :
    Integrable (fun x => f x * fderiv ℝ V x w) μ := by
  have hb : ∃ b, ∀ x, ‖fderiv ℝ V x w‖ ≤ b :=
    ⟨_,fun x => by rw [Real.norm_eq_abs]; exact h.direction w x⟩
  obtain ⟨b,hb⟩ := hb
  simpa only [mul_comm (fderiv ℝ V _ _)] using
    hf.bdd_mul (c := b) (measurable_fderiv_apply_const ℝ V w).aestronglyMeasurable (ae_of_all _ hb)

namespace Wick
theorem tilted_recursion [DecidableEq I] (q : I → Row J) (s : Finset I)
    (ht : t ≠ 0) (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (u : ℝ) (w : Row J) :
    (∫ x, pair w x * product q s x ∂tilt (law J t) V u) =
    (t : ℝ) * (∑ i ∈ s, (∫ x, product q (s.erase i) x ∂tilt (law J t) V u) * pair (q i) w)
      - (t : ℝ) * u * ∫ x, product q s x * fderiv ℝ V x w ∂tilt (law J t) V u := by
  rw [tilted_stein ht hm hv u w (fun x => (deriv q s x).differentiableAt)
    (moments q s t).integrable ((moments_pair t w).mul (moments q s t)).integrable
    (deriv_integrable q s t w) (hs.mul_deriv (moments q s t).integrable w),
    deriv_mean q s w (fun r => hm.integrable_tilt _ (moments q r t).integrable)]

end Wick
end KS.Shell
