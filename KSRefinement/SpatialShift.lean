import KSRefinement.WalkAverage
import KSRefinement.Wilson

/-!
# The periodic square grid and the spatial heat generator

All operators use the supremum norm on real scalar fields. The
same matrix acts on each oriented component and color separately.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
variable {N : ℕ} [NeZero N] {u v t : ℝ}

abbrev Field (N : ℕ) := Vertex N → ℝ
abbrev Op (N : ℕ) [NeZero N] := Field N →L[ℝ] Field N

def move (a : Vertex N) : Op N :=
  ContinuousLinearMap.pi fun z => ContinuousLinearMap.proj (z+a)

theorem move_apply (a : Vertex N) (f : Field N) (x : Vertex N) : move a f x = f (x+a) := rfl

theorem move_norm (a : Vertex N) : ‖move a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun z => norm_le_pi_norm f (z+a)

theorem move_zero : move (0 : Vertex N) = 1 := by
  ext f x
  exact congrArg f (add_zero x)

theorem move_add (a b : Vertex N) : move (a+b) = move a * move b := by
  ext f x
  exact congrArg f (add_assoc x a b).symm

theorem move_commute (a b : Vertex N) : Commute (move a) (move b) := by
  rw [Commute,SemiconjBy,← move_add,← move_add,add_comm]

def increment (a : Vertex N) := move a - 1

def line (a : Vertex N) := increment a + increment (-a)

def generator (N : ℕ) [NeZero N] : Op N := line (axis 0) + line (axis 1)

def laplace (N : ℕ) [NeZero N] : Op N := ((N:ℝ)^2) • generator N

def heat (N : ℕ) [NeZero N] (u : ℝ) := exp ℝ (u • laplace N)

theorem inc_move (a b : Vertex N) : Commute (increment a) (move b) :=
  (move_commute a b).sub_left (Commute.one_left _)

theorem inc_commute (a b : Vertex N) : Commute (increment a) (increment b) :=
  (inc_move a b).sub_right (Commute.one_right _)

theorem line_commute (a b : Vertex N) : Commute (line a) (line b) :=
  ((inc_commute a b).add_right (inc_commute a (-b))).add_left
    ((inc_commute (-a) b).add_right (inc_commute (-a) (-b)))

theorem move_laplace (a : Vertex N) : Commute (move a) (laplace N) := by
  have h (b : Vertex N) := ((inc_move b a).add_left (inc_move (-b) a)).symm
  exact ((h (axis 0)).add_right (h (axis 1))).smul_right _

theorem move_heat (a : Vertex N) (u : ℝ) : Commute (move a) (heat N u) :=
  ((move_laplace a).smul_right u).exp_right ℝ

theorem inc_norm (a : Vertex N) : ‖increment a‖ ≤ 2 :=
  (norm_sub_le _ _).trans ((add_le_add (move_norm a) (le_of_eq norm_one)).trans_eq
    (by norm_num))

end KS.SpatialHeat
