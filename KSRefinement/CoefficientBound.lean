import KSRefinement.GaussianFormTail

/-!
# Euclidean coefficient bounds for sums of tests

Ordered pairs of indices give the same norm as the Frobenius
norm of the coefficient matrix. Triangle inequalities allow
arbitrary correlations, including reuse of an earlier draw.
-/
noncomputable section
namespace KS.Shell
open Finset Real
open scoped Classical
variable {I J : Type} [Fintype I] {u v : Row I} {C D : ℝ}

structure CoefficientBound (u : Row I) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : squares u ≤ C^2

namespace CoefficientBound

theorem zero : CoefficientBound (0 : Row I) 0 :=
  ⟨le_rfl,by simp [squares]⟩

theorem mono (h : CoefficientBound u C) (hc : C ≤ D) : CoefficientBound u D :=
  ⟨h.nonneg.trans hc,h.bound.trans (pow_le_pow_left₀ h.nonneg hc 2)⟩

theorem inner (h : CoefficientBound u C) (g : CoefficientBound v D) :
    |pair u v| ≤ C*D := by
  apply le_of_sq_le_sq _ (mul_nonneg h.nonneg g.nonneg)
  rw [sq_abs,mul_pow]
  exact (csq u v).trans (mul_le_mul h.bound g.bound (squares_nn _) (sq_nonneg _))

theorem add (h : CoefficientBound u C) (g : CoefficientBound v D) :
    CoefficientBound (u+v) (C+D) := by
  have he : squares (u+v) = squares u + 2*pair u v + squares v := by
    simp only [squares,pair,Pi.add_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  exact ⟨add_nonneg h.nonneg g.nonneg,by
    rw [he]; linarith only [h.bound,g.bound,(le_abs_self _).trans (h.inner g)]⟩

theorem scale (h : CoefficientBound u C) (a : ℝ) :
    CoefficientBound (fun i => a*u i) (|a| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,?_⟩
  rw [mul_pow,sq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.bound (sq_nonneg _))
  exact le_of_eq (by simp only [squares,mul_sum,mul_pow])

theorem sum {s : Finset J} {F : J → Row I} {c : J → ℝ}
    (h : ∀ j ∈ s, CoefficientBound (F j) (c j)) :
    CoefficientBound (fun i => ∑ j ∈ s, F j i) (∑ j ∈ s, c j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using! (zero (I := I))
  | @insert j s hj ih =>
    rw [sum_insert hj]
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mass {A : I → Row I} (h : CoefficientBound (fun z : I × I => A z.1 z.2) C) :
    Chaos.mass A ≤ C^2 := by
  have hh := h.bound
  rw [squares,Fintype.sum_prod_type] at hh
  exact hh

end CoefficientBound
end KS.Shell
