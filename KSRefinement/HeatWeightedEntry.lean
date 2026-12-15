import KSRefinement.HeatWeightedWord

/-!
# A pointwise exponential bound for a product of two matrices

Use the full weight on the longer of the two displacements and
the uniform entry bound on the other matrix.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}


theorem exp_dist_split (hu : 0 < U) (x z y : Vertex N) :
    exp (separation x y / (4*U)) ≤
      exp (separation x z / (2*U)) + exp (separation z y / (2*U)) := by
  have h := separation_triangle x z y
  rcases le_total (separation x z) (separation z y) with he|he
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hu.le,mul_le_mul_of_nonneg_right he hu.le]
  refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hu.le,mul_le_mul_of_nonneg_right he hu.le]

theorem WeightedRows.entry {A B : ℝ} (hf : WeightedRows F U C) (hg : WeightedRows G U D)
    (hi : invariant G) (hu : 0 < U) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ z, |matrix F x z| ≤ A) (hk : ∀ z, |matrix G z y| ≤ B) :
    |matrix (F * G) x y| * exp (separation x y / (4*U)) ≤ C * B + A * D := by
  rw [matrix_product]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (exp_pos _).le).trans
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (hf x) hb)
    (mul_le_mul_of_nonneg_left (hg.column hi y) ha))
  rw [sum_mul,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (exp_dist_split hu x z y) (by positivity)).trans
  rw [mul_add,mul_right_comm |matrix F x z| |matrix G z y|,mul_assoc |matrix F x z| |matrix G z y|]
  exact add_le_add (mul_le_mul_of_nonneg_left (hk z) (by positivity))
    (mul_le_mul_of_nonneg_right (he z) (by positivity))

end KS.SpatialHeat
