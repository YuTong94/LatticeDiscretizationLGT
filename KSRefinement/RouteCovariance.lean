import KSRefinement.RouteFormTail
import KSRefinement.YMWick

/-!
# Covariance of linear tests under the unrestricted draw law

We use the adapted Wick recursion with zero and one remaining factors.
The spatial observables on the same draw need not be independent.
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

open Shell
open scoped NNReal

def jointCovariance (R : Route N T n k) (F G : R.Inputs → ℝ) :=
  (∫ x, F x * G x ∂R.joint) - (∫ x, F x ∂R.joint) * (∫ x, G x ∂R.joint)

theorem linear_centered (F : R.Inputs →L[ℝ] ℝ) : (∫ x, F x ∂R.joint) = 0 := by
  have hf : Shell.law R.Index 1 = R.joint.map R.flatten := R.flatten_preserves.map_eq.symm
  let w := R.row F
  have hw : (∫ x, pair w x ∂Shell.law R.Index 1) = 0 := by
    simpa [Wick.product] using
      (Wick.recursion (fun _ : Unit => w) ∅ (one_ne_zero : (1:ℝ≥0) ≠ 0) w)
  rw [hf] at hw
  have hi := (moments_pair 1 w).integrable
  rw [hf] at hi
  rw [integral_map R.flatten_preserves.measurable.aemeasurable hi.aestronglyMeasurable] at hw
  simp_rw [row_eval F]
  exact hw

theorem linear_covariance (F G : R.Inputs →L[ℝ] ℝ) :
    R.jointCovariance F G = ∑ a, F (R.impulse a) * G (R.impulse a) := by
  have hf : Shell.law R.Index 1 = R.joint.map R.flatten := R.flatten_preserves.map_eq.symm
  let w := R.row F
  let v := R.row G
  have hw : (∫ x, pair v x * pair w x ∂Shell.law R.Index 1) = pair w v := by
    simpa [Wick.product] using
      (Wick.recursion (fun _ : Unit => w) {()} (one_ne_zero : (1:ℝ≥0) ≠ 0) v)
  have hi := ((moments_pair 1 v).mul (moments_pair 1 w)).integrable
  rw [hf] at hi hw
  rw [integral_map R.flatten_preserves.measurable.aemeasurable hi.aestronglyMeasurable] at hw
  rw [jointCovariance,linear_centered F,zero_mul,sub_zero]
  rw [show (fun x => F x * G x) = (fun x => pair v (R.flatten x) * pair w (R.flatten x))
    from funext fun x => by rw [mul_comm,row_eval F,row_eval G]]
  exact hw

end KS.Tile.Route
