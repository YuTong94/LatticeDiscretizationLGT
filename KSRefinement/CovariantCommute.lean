import KSRefinement.CovariantShift

/-!
# The normalized curvature gives the commutator of forward differences
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (U : Config N) (i j : Fin 2) (X Y : Section N) (x : Vertex N)
  {A B C K L J W : ℝ}

def curv : Section N := (N:ℝ)^2 • (square U - 1)

omit [NeZero N] in
theorem curv_apply : curv U x = (N:ℝ)^2 • (square U x - 1) := rfl

theorem corner :
    up U 0 (up U 1 X) x * square U x = square U x * up U 1 (up U 0 X) x := by
  let p := U x 0 * U (x+axis 0) 1
  let q := U x 1 * U (x+axis 1) 0
  rw [up_apply,up_apply,up_apply,up_apply,← carry_comp,← carry_comp,add_right_comm x]
  let z := X (x+axis 1+axis 0)
  change carry p z * ((p : Quat)*star (q : Quat)) = (p : Quat)*star (q : Quat)*carry q z
  rw [← mul_assoc,carry_apply,carry]
  simp only [mul_assoc,← mul_assoc (star (q:Quat)) (q:Quat),
    Unitary.star_mul_self_of_mem q.property,one_mul]

def curvatureAction (X : Section N) :=
  curv U * up U 1 (up U 0 X) - up U 0 (up U 1 X) * curv U

theorem braid :
    (N:ℝ)^2 • (up U 0 (up U 1 X) - up U 1 (up U 0 X)) = curvatureAction U X := by
  have hh : up U 0 (up U 1 X) * square U = square U * up U 1 (up U 0 X) :=
    funext fun _ => corner ..
  rw [curvatureAction,curv,smul_mul_assoc,mul_smul_comm,← smul_sub,sub_mul,mul_sub,
    one_mul,mul_one,hh]
  congr 1
  abel

def cross (X : Section N) :=
  (N:ℝ)^2 • (up U i (up U j X) - up U j (up U i X))

theorem cross_xy : cross U 0 1 X = curvatureAction U X := braid ..

theorem cross_yx : cross U 1 0 X = -curvatureAction U X := by
  rw [← braid,cross,← smul_neg,neg_sub]

theorem cross_diag : cross U i i X = 0 := by rw [cross,sub_self,smul_zero]

theorem cross_sub : cross U i j (X-Y) = cross U i j X - cross U i j Y := by
  simp only [cross,map_sub,smul_sub]
  abel

theorem cross_smul (c : ℝ) : cross U i j (c • X) = c • cross U i j X := by
  simp only [cross,map_smul,← smul_sub]
  rw [smul_comm]

theorem plus_up :
    plus U i (up U j X) = up U j (plus U i X) + (N:ℝ)⁻¹ • cross U i j X := by
  rw [plus_eq,plus_eq,cross,map_smul,map_sub,smul_smul,sq,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℝ) ≠ 0),← smul_add]
  congr 1
  abel

theorem plus_down :
    plus U i (down U j X) =
      down U j (plus U i X) - (N:ℝ)⁻¹ • down U j (cross U i j (down U j X)) := by
  have hh := congrArg (down U j) (plus_up U i j (down U j X))
  rw [up_down,map_add,map_smul,down_up] at hh
  exact eq_sub_of_add_eq hh.symm

end KS.WilsonHeat
