import KSRefinement.WilsonFlux

/-!
# Covariant nearest-neighbor shifts on quaternion sections
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (U : Config N) (i j : Fin 2) (X Y : Section N) (x : Vertex N)
  {A B C K L J W : ℝ}

abbrev Operator (N : ℕ) [NeZero N] := Section N →L[ℝ] Section N

def up : Operator N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F x => fwd U x i F
      map_add' := fun _ _ => funext fun _ => carry_add ..
      map_smul' := fun _ _ => funext fun _ => carry_smul .. }

def down : Operator N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun F x => bwd U x i F
      map_add' := fun _ _ => funext fun _ => carry_add ..
      map_smul' := fun _ _ => funext fun _ => carry_smul .. }

theorem up_apply : up U i X x = carry (U x i) (X (x + axis i)) := rfl

theorem down_apply :
    down U i X x = carry (U (x - axis i) i)⁻¹ (X (x-axis i)) := rfl

theorem up_down : up U i (down U i X) = X := by
  funext y
  rw [up_apply,down_apply,show y+axis i-axis i=y by abel,carry_cancel]

theorem down_up : down U i (up U i X) = X := by
  funext y
  rw [down_apply,up_apply,sub_add_cancel,← carry_comp,inv_mul_cancel,carry_one]

theorem up_bound : ‖up U i X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => ?_
  rw [up_apply,carry_norm]
  exact norm_le_pi_norm _ _

theorem down_bound : ‖down U i X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun y => ?_
  rw [down_apply,carry_norm]
  exact norm_le_pi_norm _ _

theorem up_norm : ‖up U i X‖ = ‖X‖ :=
  (up_bound U i X).antisymm (by simpa only [down_up] using down_bound U i (up U i X))

theorem down_norm : ‖down U i X‖ = ‖X‖ := by
  simpa only [up_down] using (up_norm U i (down U i X)).symm

theorem up_mul : up U i (X*Y) = up U i X * up U i Y := funext fun _ => carry_mul ..

theorem down_mul : down U i (X*Y) = down U i X * down U i Y := funext fun _ => carry_mul ..

theorem up_star : up U i (star X) = star (up U i X) := funext fun _ => (carry_star ..).symm

theorem down_star : down U i (star X) = star (down U i X) := funext fun _ => (carry_star ..).symm

theorem up_one : up U i 1 = 1 := by
  funext y
  rw [up_apply]
  change (U y i : Quat)*1*star (U y i : Quat) = 1
  rw [mul_one,Unitary.mul_star_self_of_mem (U y i).property]

theorem down_one : down U i 1 = 1 := by
  simpa only [up_one] using down_up U i 1


def plus : Operator N := (N:ℝ) • (up U i - 1)

def minus : Operator N := (N:ℝ) • (down U i - 1)

def line : Operator N := (up U i - 1) + (down U i - 1)

def lap : Operator N := (N:ℝ)^2 • (line U 0 + line U 1)

theorem plus_eq : plus U i X = (N:ℝ) • (up U i X - X) := rfl

theorem minus_eq : minus U i X = (N:ℝ) • (down U i X - X) := rfl

theorem line_eq : line U i X = (up U i X - X) + (down U i X - X) := rfl

theorem lap_eq : lap U X = (N:ℝ)^2 • (line U 0 X + line U 1 X) := rfl

theorem minus_plus : minus U i X = -down U i (plus U i X) := by
  rw [minus_eq,plus_eq,map_smul,map_sub,down_up,← smul_neg,neg_sub]

theorem minus_norm : ‖minus U i X‖ = ‖plus U i X‖ := by
  rw [minus_plus,norm_neg,down_norm]

theorem plus_mul :
    plus U i (X*Y) = plus U i X * up U i Y + X * plus U i Y := by
  rw [plus_eq,up_mul,plus_eq,plus_eq,smul_mul_assoc,mul_smul_comm,← smul_add,
    sub_mul,mul_sub,sub_add_sub_cancel]

theorem plus_star : plus U i (star X) = star (plus U i X) := by
  rw [plus_eq,up_star,plus_eq]
  funext y
  change (N:ℝ) • (star (up U i X y) - star (X y)) = star ((N:ℝ) • (up U i X y - X y))
  rw [Quaternion.star_smul,star_sub]

theorem plus_one : plus U i 1 = 0 := by rw [plus_eq,up_one,sub_self,smul_zero]

theorem norm_plus : ‖plus U i X‖ ≤ 2*N*‖X‖ := by
  rw [plus_eq,norm_smul,Real.norm_eq_abs,Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (Nat.cast_nonneg _)).trans_eq ?_
  rw [up_norm]
  ring

end KS.WilsonHeat
