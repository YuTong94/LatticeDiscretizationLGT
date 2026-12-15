import KSRefinement.HeatExponential

/-!
# Exponential row and column estimates under composition
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


def WeightedRows (F : Op N) (U C : ℝ) : Prop :=
  ∀ x, ∑ y, |matrix F x y| * exp (separation x y / (2*U)) ≤ C

theorem matrix_product (F G : Op N) (x y : Vertex N) :
    matrix (F * G) x y = ∑ z, matrix F x z * matrix G z y :=
  (matrix_apply F (G (Pi.single y 1)) x).symm

theorem WeightedRows.mono (h : WeightedRows F U C) (hu : 0 < U) (hv : U ≤ V) :
    WeightedRows F V C := by
  intro x
  refine le_trans ?_ (h x)
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (abs_nonneg _)
  exact div_le_div_of_nonneg_left (separation_nonneg ..) (by positivity) (by linarith)

theorem WeightedRows.mul (hf : WeightedRows F U C) (hg : WeightedRows G U D)
    (hu : 0 < U) (hd : 0 ≤ D) : WeightedRows (F * G) U (C * D) := by
  intro x
  apply le_trans (b := ∑ y, ∑ z, (|matrix F x z| * exp (separation x z / (2*U))) *
    (|matrix G z y| * exp (separation z y / (2*U))))
  · refine sum_le_sum fun y _ => ?_
    rw [matrix_product]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (exp_pos _).le).trans
    rw [sum_mul]
    refine sum_le_sum fun z _ => ?_
    rw [abs_mul,mul_mul_mul_comm |matrix F x z| (exp _),← exp_add,← add_div]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (separation_triangle ..) (by positivity))) (by positivity)
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf x) hd)
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hg z) (by positivity)

theorem WeightedRows.column (h : WeightedRows F U C) (hi : invariant F) (y : Vertex N) :
    ∑ x, |matrix F x y| * exp (separation x y / (2*U)) ≤ C := by
  refine le_trans (le_of_eq (Fintype.sum_equiv (Equiv.subLeft y) _ _ ?_)) (h 0)
  intro x
  change _ = |matrix F 0 (y-x)| * exp (separation 0 (y-x) / (2*U))
  rw [hi.translate x y,separation,separation,← cells_translate 0 (y-x) x,zero_add,sub_add_cancel]

end KS.SpatialHeat
