import KSRefinement.InverseConsequences
import KSRefinement.CauchyIntegral

/-!
# Integrating the resolvent without losing the exponent

Integrate the entire weighted row before bounding it. Applying a bound
pointwise and then summing would introduce an unnecessary volume factor.
-/
noncomputable section
namespace KS.Decay
open Real Finset MeasureTheory
variable {X : Type} [Fintype X]

theorem spectral_integral (d w : X → ℝ) (hd : ∀ k, 0 < d k) :
    Integrable (fun t : ℝ => ∑ k, w k * (d k + t^2)⁻¹) ∧
    (∫ t : ℝ, ∑ k, w k * (d k + t^2)⁻¹) = π * ∑ k, w k * (sqrt (d k))⁻¹ := by
  let f := fun k (t : ℝ) => w k * (d k + t^2)⁻¹
  have hi : ∀ k ∈ univ, Integrable (f k) :=
    fun k _ => (scalar_integral (hd k)).1.const_mul _
  refine ⟨integrable_finset_sum univ hi, ?_⟩
  rw [integral_finset_sum univ hi, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold f
  rw [integral_const_mul, (scalar_integral (hd k)).2]
  ring

variable [PseudoMetricSpace X] [DecidableEq X] {η V g : ℝ}
  {H T U : Matrix X X ℝ} {d : X → ℝ}

theorem Controlled.integrate (h : Controlled η V g H) (hg : 0 < g)
    (hd : ∀ k, 0 < d k)
    (ht : ∀ i j, T i j = ∑ k, (U i k * U j k) * (sqrt (d k))⁻¹)
    (hr : ∀ (t : ℝ) (i j : X), (shift H (t^2))⁻¹ i j =
      ∑ k, (U i k * U j k) * (d k + t^2)⁻¹) :
    Rows η (V / sqrt (g/2)) T := by
  intro i
  let f := fun j (t : ℝ) => (shift H (t^2))⁻¹ i j
  let w := fun j => exp (η * dist i j)
  have he (j : X) : Integrable (f j) ∧ (∫ t, f j t) = π * T i j := by
    have e : f j = fun t : ℝ => ∑ k, (U i k * U j k) * (d k + t^2)⁻¹ :=
      funext fun t => hr t i j
    rw [e, ht]
    exact spectral_integral d (fun k => U i k * U j k) hd
  have hi : ∀ j ∈ univ, Integrable (fun t => w j * |f j t|) :=
    fun j _ => (he j).1.abs.const_mul _
  obtain ⟨hI, hπ⟩ := scalar_integral (show 0 < g/2 by positivity)
  apply le_of_mul_le_mul_left _ pi_pos
  calc
    _ ≤ ∑ j, ∫ t, w j * |f j t| := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [integral_const_mul]
      change π * (w j * |T i j|) ≤ _
      rw [mul_left_comm, ← abs_of_pos pi_pos, ← abs_mul, ← (he j).2]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (exp_pos _).le
    _ = ∫ t, ∑ j, w j * |f j t| := (integral_finset_sum univ hi).symm
    _ ≤ ∫ t : ℝ, V * (g/2 + t^2)⁻¹ := by
      apply integral_mono (integrable_finset_sum univ hi) (hI.const_mul _)
      intro t
      exact ((h (t^2) (sq_nonneg t)).2.2 i).trans_eq (div_eq_mul_inv _ _)
    _ = _ := by rw [integral_const_mul, hπ, div_eq_mul_inv]; ring

end KS.Decay
