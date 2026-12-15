import KSRefinement.SpatialStride

/-!
# The centered triangular average of the second differences

Pair the two ordered shifts of each pair of indices before
estimating the error. This saves two powers of distance.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Finset
variable {m : ℕ} {a : Vertex N}

def triangle (m : ℕ) (a : Vertex N) := stride m a * stride m (-a)

def spread (i j : ℕ) (a : Vertex N) :=
  (stride i a - stride j a) * (stride i (-a) - stride j (-a))

theorem triangle_norm (m : ℕ) (a : Vertex N) : ‖triangle m a‖ ≤ (m:ℝ)^2 := by
  rw [triangle,sq]
  exact (norm_mul_le ..).trans (mul_le_mul (stride_norm _ _) (stride_norm _ _)
    (norm_nonneg _) (Nat.cast_nonneg _))

theorem spread_norm {i j : ℕ} (hi : i ∈ range m) (hj : j ∈ range m) (a : Vertex N) :
    ‖spread i j a‖ ≤ 4*(m:ℝ)^2 := by
  have h (b : Vertex N) : ‖stride i b - stride j b‖ ≤ 2*(m:ℝ) := by
    have h₁ : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
    have h₂ : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    exact (norm_sub_le _ _).trans ((add_le_add (stride_norm i b) (stride_norm j b)).trans
      (by linarith))
  unfold spread
  exact (norm_mul_le ..).trans ((mul_le_mul (h _) (h _) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

theorem triangle_sum (m : ℕ) (a : Vertex N) :
    ∑ i ∈ range m, ∑ j ∈ range m, move (i • a - j • a) = triangle m a := by
  rw [triangle,stride,stride,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← move_add,smul_neg,sub_eq_add_neg]

theorem triangle_center (m : ℕ) (a : Vertex N) (f : SpatialHeat.Field N) :
    ∑ i ∈ range m, ∑ j ∈ range m, spread i j a (line a f) =
      (2:ℝ) • (triangle m a f - ((m:ℝ)^2) • f) := by
  have he (i j : ℕ) : spread i j a (line a f) =
      move (i • a - j • a) f + move (j • a - i • a) f - (f + f) := by
    have hh := congrArg (fun F : Op N => F f) (two_stride i j a).symm
    exact hh
  have hh : (∑ i ∈ range m, ∑ j ∈ range m, move (i • a - j • a) f) = triangle m a f := by
    rw [← triangle_sum]
    simp only [ContinuousLinearMap.sum_apply]
  simp_rw [he,sum_sub_distrib,sum_add_distrib]
  rw [hh,sum_comm (f := fun i j => move (j • a - i • a) f),hh,
    sum_const,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,← sq,two_smul]
  abel

theorem triangle_error (m : ℕ) (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖triangle m a f - ((m:ℝ)^2) • f‖ ≤ 2*m^4*‖line a f‖ := by
  have hi (i) (hi : i ∈ range m) (j) (hj : j ∈ range m) :
      ‖spread i j a (line a f)‖ ≤ 4*(m:ℝ)^2 * ‖line a f‖ :=
    ((spread i j a).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (spread_norm hi hj a) (norm_nonneg _))
  have ht : ‖∑ i ∈ range m, ∑ j ∈ range m, spread i j a (line a f)‖ ≤
      ∑ _i ∈ range m, ∑ _j ∈ range m, 4*(m:ℝ)^2 * ‖line a f‖ :=
    (norm_sum_le ..).trans (sum_le_sum fun i h =>
      (norm_sum_le ..).trans (sum_le_sum (hi i h)))
  rw [triangle_center,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at ht
  linarith only [ht]

theorem triangle_crude (m : ℕ) (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖triangle m a f - ((m:ℝ)^2) • f‖ ≤ 2*m^2*‖f‖ := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  have he := ((triangle m a).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (triangle_norm _ _) (norm_nonneg _))
  linarith only [he]

end KS.SpatialHeat
