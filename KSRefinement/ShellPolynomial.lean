import KSRefinement.RadialSeries

/-!
# Polynomial perturbations of the Gaussian shell in §4.4

The bound on the full potential may grow with the volume. For each fixed
first derivative, the bound on its higher derivative rows is independent
of the volume. Only the latter bound enters the moment recursion.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J]
  {v : ℕ → Row J → ℝ} {L r : ℕ} {C D : ℝ}

def potential (v : ℕ → Row J → ℝ) (L : ℕ) : Family J :=
  fun t x => ∑ j ∈ range L, (t:ℝ)^j * v j x

structure Perturbation (v : ℕ → Row J → ℝ) (L r : ℕ) (C D : ℝ) : Prop where
  size : 0 ≤ C
  row : 0 ≤ D
  bound : ∀ j ∈ range L, ∀ x, |v j x| ≤ C
  diff : ∀ j ∈ range L, Differentiable ℝ (v j)
  deriv : ∀ j ∈ range L, ∀ i, Rows r (partialD i (v j)) D

namespace Perturbation
variable (h : Perturbation v L r C D)
include h

theorem terms (j : ℕ) (hj : j ∈ range L) :
    Rows (r+1) (v j) (C + Fintype.card J * D) := by
  refine ⟨h.diff j hj,fun x => (h.bound j hj x).trans
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.row)),
    fun _ => D,?_,h.deriv j hj⟩
  simpa using (le_add_of_nonneg_left h.size : (Fintype.card J:ℝ) * D ≤ _)

theorem has_deriv (t : ℝ≥0) (x : Row J) :
    HasFDerivAt (potential v L t)
      (∑ j ∈ range L, (t:ℝ)^j • fderiv ℝ (v j) x) x := by
  exact HasFDerivAt.sum (fun j hj => ((h.diff j hj x).hasFDerivAt.const_mul _))

theorem partial_eq (t : ℝ≥0) (i : J) :
    partialD i (potential v L t) = potential (fun j => partialD i (v j)) L t := by
  funext x
  rw [partialD,(h.has_deriv t x).fderiv,ContinuousLinearMap.sum_apply]
  simp only [potential,partialD,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem bounded (t : ℝ≥0) : Bounded (potential v L t) := by
  have hd : Differentiable ℝ (potential v L t) := fun x => (h.has_deriv t x).differentiableAt
  refine ⟨hd.continuous.measurable,
    ∑ j ∈ range L, (t:ℝ)^j*C,fun x => ?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_of_nonneg (pow_nonneg t.coe_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.bound j hj x) (by positivity)

theorem admissible : Admissible (potential v L) (L*D) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) h.row,fun t _ ht =>
    ⟨h.bounded t,fun x => (h.has_deriv t x).differentiableAt,fun x i => ?_⟩⟩
  change |partialD i (potential v L t) x| ≤ _
  rw [h.partial_eq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => D) ?_).trans_eq ?_)
  · intro j hj
    rw [abs_mul,abs_of_nonneg (pow_nonneg t.coe_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ t.coe_nonneg ht)).trans
      ((h.deriv j hj i).bound x)
  · simp

end Perturbation
end KS.Shell
