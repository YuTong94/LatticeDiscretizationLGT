import KSRefinement.CovariantLaplacian
import KSRefinement.WilsonPlaquette

/-!
# The normalized curvature solves a covariant heat equation with quadratic forcing

Unitarity gives an exact formula for the real part. Applying the
Laplacian to this part cancels its two powers of the mesh.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
variable (U : Config N) (i j : Fin 2) (X Y : Section N) (x : Vertex N)
  {A B C K L J W : ℝ}

def skew (X : Section N) : Section N := (1/2:ℝ) • (X - star X)

def fluxL (Z : Section N) := (down U 1 Z - Z) + (up U 0 Z - Z)

def fluxR (Z : Section N) := (down U 0 Z - Z) + (up U 1 Z - Z)

def realSource (X : Section N) :=
  (1/2:ℝ) • (line U 0 (X*star X) + line U 1 (X*star X))

def source (X : Section N) :=
  realSource U X + fluxL U (skew X) * X + X * fluxR U (skew X)

omit [NeZero N] in
theorem skew_smul (c : ℝ) : skew (c • X) = c • skew X := by
  have hs : star (c • X) = c • star X := funext fun _ => by
    simp only [Pi.star_apply,Pi.smul_apply,Quaternion.star_smul]
  rw [skew,skew,hs,← smul_sub,smul_comm]

theorem im_half (q : Quat) : (1/2:ℝ) • (q - star q) = q.im := by
  conv_lhs => rw [← Quaternion.re_add_im q]
  rw [star_add,Quaternion.im_star,Quaternion.star_coe,
    add_sub_add_left_eq_sub,sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

omit [NeZero N] in
theorem skew_curv : skew (curv U) = (N:ℝ)^2 • flux U := by
  rw [curv,skew_smul]
  congr 1
  funext y
  change (1/2:ℝ) • (square U y - 1 - star (square U y - 1)) = (square U y).im
  rw [star_sub,star_one,sub_sub_sub_cancel_right,im_half]

theorem im_unit (q : Quat) (hq : q ∈ unitary Quat) :
    q.im = (q-1) + (1/2:ℝ) • ((q-1)*star (q-1)) := by
  rw [← im_half,star_sub,star_one,sub_mul,mul_sub,unitary.mul_star_self_of_mem hq,
    mul_one,one_mul]
  module

omit [NeZero N] in
theorem flux_curv :
    (N:ℝ)^2 • skew (curv U) =
      (N:ℝ)^2 • curv U + (1/2:ℝ) • (curv U * star (curv U)) := by
  rw [skew_curv]
  funext y
  change (N:ℝ)^2 • ((N:ℝ)^2 • (square U y).im) =
    (N:ℝ)^2 • curv U y + (1/2:ℝ) • (curv U y * star (curv U y))
  rw [curv_apply,im_unit _ (square_unit U y),Quaternion.star_smul,
    smul_mul_assoc,mul_smul_comm,smul_add,smul_add,smul_comm (1/2:ℝ),
    smul_comm (1/2:ℝ)]

theorem lap_skew : lap U (skew (curv U)) = lap U (curv U) + realSource U (curv U) := by
  rw [lap_eq,← ContinuousLinearMap.add_apply,← map_smul,flux_curv,map_add,map_smul,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,lap_eq,realSource]

theorem lap_split :
    lap U X = (N:ℝ)^2 • (fluxL U X + fluxR U X) := by
  rw [lap_eq,line_eq,line_eq,fluxL,fluxR]
  congr 1
  abel

theorem fluxL_eq : fluxL U (skew (curv U)) = (N:ℝ)^2 • leftFlux U := by
  rw [skew_curv,fluxL,map_smul,map_smul,← smul_sub,← smul_sub,← smul_add]
  rfl

theorem fluxR_eq : fluxR U (skew (curv U)) = (N:ℝ)^2 • rightFlux U := by
  rw [skew_curv,fluxR,map_smul,map_smul,← smul_sub,← smul_sub,← smul_add]
  rfl

end KS.WilsonHeat
