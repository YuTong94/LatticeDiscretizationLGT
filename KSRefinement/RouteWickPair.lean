import KSRefinement.QuadraticWick
import KSRefinement.RouteCovariance

/-!
# Centering and quadratic covariance under the full draw law
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Finset
variable {p q : Fin R.J} {C D : ℝ}


open Shell Shell.Chaos
variable {I : Type} [Fintype I]
  {B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)}

theorem integral_flatten {f : Row R.Index → ℝ} (h : Integrable f (Shell.law R.Index 1)) :
    (∫ w, f (R.flatten w) ∂R.joint) = ∫ z, f z ∂Shell.law R.Index 1 := by
  have he : Shell.law R.Index 1 = R.joint.map R.flatten := R.flatten_preserves.map_eq.symm
  rw [he] at h ⊢
  exact (integral_map R.flatten_preserves.measurable.aemeasurable h.aestronglyMeasurable).symm

/-- A coefficient and the one with the two input coordinates exchanged. -/
def bothOrders (R : Route N T n k)
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)) (z : R.Index × R.Index) :=
  B (R.impulse z.1) (R.impulse z.2) + B (R.impulse z.2) (R.impulse z.1)

theorem quadratic_covariance_twice
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)) (e f : I × Fin 3) :
    2 * R.jointCovariance (fun ξ => B ξ ξ e) (fun ξ => B ξ ξ f) =
      ∑ z, R.bothOrders B z e * R.bothOrders B z f := by
  have he := form_moments (R.coeff B e)
  have hf := form_moments (R.coeff B f)
  unfold jointCovariance
  simp_rw [coeff_eval B]
  rw [integral_flatten (he.mul hf).integrable,integral_flatten he.integrable,
    integral_flatten hf.integrable]
  exact form_covariance_twice (R.coeff B e) (R.coeff B f)

omit [Fintype I] in
theorem bothOrders_row
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ))
    (h : ∀ e, ∑ z : R.Index × R.Index, |B (R.impulse z.1) (R.impulse z.2) e| ≤ C)
    (e : I × Fin 3) : ∑ z, |R.bothOrders B z e| ≤ 2 * C := by
  rw [two_mul]
  have hs : ∑ z : R.Index × R.Index, |B (R.impulse z.2) (R.impulse z.1) e| ≤ C := by
    rw [Fintype.sum_prod_type,sum_comm]
    simpa only [Fintype.sum_prod_type] using h e
  refine le_trans ?_ (add_le_add (h e) hs)
  rw [← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_add_le _ _

end KS.Tile.Route
