import KSRefinement.SpatialTime

/-!
# First differences along an integer multiple of a spatial edge

The stride operator is a sum of translations on the fine torus.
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

def stride (m : ℕ) (a : Vertex N) := ∑ i ∈ range m, move (i • a)

theorem stride_inv (m : ℕ) (a : Vertex N) : invariant (stride m a) := by
  intro b
  rw [Commute,SemiconjBy,stride,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => (move_commute ..).eq

theorem stride_norm (m : ℕ) (a : Vertex N) : ‖stride m a‖ ≤ (m:ℝ) := by
  unfold stride
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => move_norm (i • a)).trans_eq
    (by simp))

theorem stride_increment (m : ℕ) (a : Vertex N) :
    stride m a * increment a = increment (m • a) := by
  rw [stride,sum_mul]
  have h (i : ℕ) : move (i • a) * increment a = move ((i+1) • a) - move (i • a) := by
    rw [increment,mul_sub,mul_one,← move_add,add_smul,one_smul]
  simp_rw [h]
  rw [sum_range_sub (fun i => move (i • a)),zero_smul,move_zero,increment]

theorem stride_diff (m : ℕ) (a : Vertex N) :
    stride m a * diff a = diff (m • a) := by
  rw [diff,mul_smul_comm,stride_increment,diff]

theorem increment_stride_bound (m : ℕ) (a : Vertex N) (f : SpatialHeat.Field N) :
    ‖increment (m • a) f‖ ≤ m * ‖increment a f‖ := by
  rw [← stride_increment]
  exact ((stride m a).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (stride_norm m a) (norm_nonneg _))

private theorem op_mul_neg (F G : Op N) : F * (-G) = -(F*G) := mul_neg F G

theorem stride_line (m : ℕ) (a : Vertex N) :
    line (m • a) = (stride m a * stride m (-a)) * line a := by
  rw [line_eq,line_eq,← smul_neg,← stride_increment,← stride_increment,op_mul_neg]
  have h : Commute (increment a) (stride m (-a)) :=
    ((stride_inv m (-a)) a).sub_left (Commute.one_left _)
  rw [mul_assoc,← mul_assoc (increment a),h.eq,mul_assoc (stride m (-a)),mul_assoc]

theorem two_step (a b : Vertex N) :
    move (a-b) + move (b-a) - (1+1) =
      -((move a - move b) * (move (-a) - move (-b))) := by
  rw [sub_mul,mul_sub,mul_sub,← move_add,← move_add,← move_add,← move_add,
    add_neg_cancel,add_neg_cancel,move_zero,sub_eq_add_neg a b,sub_eq_add_neg b a]
  abel

theorem stride_span (m n : ℕ) (a : Vertex N) :
    move (m • a) - move (n • a) = (stride m a - stride n a) * increment a := by
  rw [sub_mul,stride_increment,stride_increment,increment,increment]
  abel

theorem two_stride (m n : ℕ) (a : Vertex N) :
    move (m • a - n • a) + move (n • a - m • a) - (1+1) =
      ((stride m a - stride n a) * (stride m (-a) - stride n (-a))) * line a := by
  rw [two_step,← smul_neg,← smul_neg,stride_span,stride_span,line_eq,op_mul_neg]
  have h : Commute (increment a) (stride m (-a) - stride n (-a)) :=
    (((stride_inv m (-a)) a).sub_right ((stride_inv n (-a)) a)).sub_left (Commute.one_left _)
  rw [mul_assoc,← mul_assoc (increment a),h.eq,mul_assoc (stride m (-a) - _),mul_assoc]

end KS.SpatialHeat
