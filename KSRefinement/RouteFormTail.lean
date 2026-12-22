import KSRefinement.RouteDiagonal
import KSRefinement.GaussianFormTail

/-!
# Probability estimates on the actual product of fresh draws

These apply to any linear functional of the normal history and any
bilinear map commuting with half-turns, including smoothed fields.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
variable {I : Type} [Fintype I]
  {B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)}
open Shell Shell.Chaos

def row (R : Route N T n k) (F : R.Inputs →L[ℝ] ℝ) (a : R.Index) : ℝ := F (R.impulse a)

theorem row_eval (F : R.Inputs →L[ℝ] ℝ) (x : R.Inputs) :
    F x = pair (R.row F) (R.flatten x) := by
  conv_lhs => rw [input_expansion x]
  rw [map_sum,pair]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl

theorem coeff_eval (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ))
    (e : I × Fin 3) (x : R.Inputs) :
    B x x e = form (R.coeff B e) (R.flatten x) := by
  rw [coeff_sum,form]
  simp only [pair,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem joint_tail {g : R.Inputs → ℝ} {f : Row R.Index → ℝ} {b a : ℝ}
    (hg : Measurable g) (he : ∀ x, g x = f (R.flatten x))
    (hh : (Shell.law R.Index 1).real {x | a ≤ |f x|} ≤ b) :
    R.joint.real {x | a ≤ |g x|} ≤ b := by
  have hm : MeasurableSet {x | a ≤ |g x|} := measurableSet_le measurable_const (continuous_abs.measurable.comp hg)
  rw [← R.assemble_preserves.measureReal_preimage hm.nullMeasurableSet]
  have heq : R.assemble ⁻¹' {x | a ≤ |g x|} = {x | a ≤ |f x|} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,he,flatten_assemble]
  rw [heq]
  exact hh

theorem linear_tail (F : R.Inputs →L[ℝ] ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hv : 8*(m:ℝ) * squares (R.row F) ≤ a^2) :
    R.joint.real {x | a ≤ |F x|} ≤ exp (-(m:ℝ)) :=
  joint_tail F.continuous.measurable (row_eval F) (Chaos.linear_tail _ m ha hv)

theorem ColorForm.tail (h : R.ColorForm B) (e : I × Fin 3) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (hv : 128*(m:ℝ)^2 * mass (R.coeff B e) ≤ a^2) :
    R.joint.real {x | a ≤ |B x x e|} ≤ exp (-(m:ℝ)) := by
  have hm : Measurable (fun x => B x x e) :=
    (measurable_pi_apply e).comp (B.continuous.clm_apply continuous_id).measurable
  exact joint_tail hm (coeff_eval B e) (Chaos.quadratic_tail _ (h.diagonal e) m ha hv)

end KS.Tile.Route
