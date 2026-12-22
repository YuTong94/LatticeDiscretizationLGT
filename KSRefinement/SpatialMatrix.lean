import KSRefinement.SpatialWord
import KSRefinement.SpatialAverage
import KSRefinement.AveragingProfile

/-!
# The convolution matrix in physical space

The operator norm controls absolute row sums. Translation
invariance transfers the estimate to every column, including
the columns of any iterated spatial difference.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Finset Reconstruction.Averaging

def matrix (F : Op N) (x y : Vertex N) : ℝ := F (Pi.single y 1) x

theorem matrix_apply (F : Op N) (f : Field N) (x : Vertex N) :
    ∑ y, matrix F x y * f y = F f x := by
  have he : (∑ y, f y • (Pi.single y 1 : Field N)) = f := by
    ext z
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← he,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem matrix_rows (F : Op N) : Rows (matrix F) ‖F‖ := by
  intro x
  let f : Field N := fun y => if 0 ≤ matrix F x y then 1 else -1
  have hn : ‖f‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y => ?_
    dsimp [f]
    split <;> simp
  have he (y : Vertex N) : |matrix F x y| = matrix F x y * f y := by
    dsimp [f]
    split
    · rw [mul_one,abs_of_nonneg (by assumption)]
    rw [mul_neg_one,abs_of_neg (by linarith)]
  simp_rw [he]
  rw [matrix_apply]
  exact (le_abs_self _).trans ((norm_le_pi_norm (F f) x).trans
    ((F.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg _) hn)))

theorem invariant.translate {F : Op N} (hF : invariant F) (x y : Vertex N) :
    matrix F x y = matrix F 0 (y-x) := by
  have he : move x (Pi.single y 1) = Pi.single (y-x) 1 := by
    ext z
    simp only [move_apply,Pi.single_apply,eq_sub_iff_add_eq]
  rw [matrix, matrix,← he]
  change F (Pi.single y 1) x = (F * move x) (Pi.single y 1) 0
  rw [← (hF x).eq]
  exact congrArg (F (Pi.single y 1)) (zero_add x).symm

theorem invariant.matrix_cols {F : Op N} (hF : invariant F) : Cols (matrix F) ‖F‖ := by
  intro y
  calc
    _ = ∑ z, |matrix F 0 z| := Fintype.sum_equiv (Equiv.subLeft y) _ _
      fun x => congrArg abs (hF.translate x y)
    _ ≤ _ := matrix_rows F 0

theorem diff_abs (a : Vertex N) (f : Field N) (x : Vertex N) :
    diff a (fun z => |f z|) x ≤ |diff a f x| := by
  rw [diff_apply,diff_apply,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  exact mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub ..) (Nat.cast_nonneg _)

theorem torus_abs (f : Field N) (x : Vertex N) :
    (N:ℝ)^2 * |f x| ≤ ∑ i, (|f i| + |diff (axis 0) f i| +
      (|diff (axis 1) f i| + |diff (axis 1) (diff (axis 0) f) i|)) := by
  refine torus_est (f := fun z => |f z|) (g := fun z => |diff (axis 0) f z|)
    (k := fun z => |diff (axis 1) f z| + |diff (axis 1) (diff (axis 0) f) z|)
    (fun _ => abs_nonneg _) (fun _ => by positivity) (diff_abs _ _) ?_ x
  intro i
  rw [map_add,Pi.add_apply]
  exact add_le_add (diff_abs _ _ _) (diff_abs _ _ _)

theorem invariant.entry {F : Op N} (hF : invariant F) (x y : Vertex N) :
    (N:ℝ)^2 * |matrix F x y| ≤ ‖F‖ + ‖diff (axis 0) * F‖ +
      (‖diff (axis 1) * F‖ + ‖diff (axis 1) * (diff (axis 0) * F)‖) := by
  refine (torus_abs (F (Pi.single y 1)) x).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add (hF.matrix_cols y) (((diff_inv _).mul hF).matrix_cols y))
    (add_le_add (((diff_inv _).mul hF).matrix_cols y)
      (((diff_inv _).mul ((diff_inv _).mul hF)).matrix_cols y))

end KS.SpatialHeat
