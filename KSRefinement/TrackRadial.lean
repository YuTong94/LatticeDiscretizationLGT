import KSRefinement.TrackSolve

/-!
# The radial equation of the quaternion boundary problem
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

theorem project (q z : Quat) :
    projection q z = ‖q‖^2 • z - ⟪z,q⟫ • q := by
  have hs : q * star z = ((2*⟪z,q⟫:ℝ) : Quat) - z * star q := by
    rw [Quaternion.inner_def,← Quaternion.star_eq_two_re_sub,star_mul,star_star]
  have ht : z * star q * q = ‖q‖^2 • z := by
    rw [mul_assoc,Quaternion.star_mul_self,Quaternion.mul_coe_eq_smul,
      Quaternion.normSq_eq_norm_mul_self,sq]
  rw [projection,hs,sub_mul,ht,Quaternion.coe_mul_eq_smul]
  module

theorem orthogonal (q z : Quat) : ⟪projection q z,q⟫ = 0 := by
  rw [project,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

def accel (s : ℝ) (q v z : Quat) : Quat :=
  -‖v‖^2 • q - s^2 • projection q z

theorem radial (s : ℝ) (q v z : Quat) :
    ⟪accel s q v z,q⟫ + ⟪v,v⟫ = -‖v‖^2 * (⟪q,q⟫ - 1) := by
  rw [accel,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    orthogonal,real_inner_self_eq_norm_sq v]
  ring

omit [NeZero N] in
theorem acceleration_at (s : ℝ) (Q P : Motion N) (e : Link N) (t : Time) :
    acceleration s Q P e t = accel s (Q e t) (P e t) (staple Q e t) := by
  change (-(1:ℝ)) • (P e t * star (P e t) * Q e t) -
    s^2 • projection (Q e t) (staple Q e t) = _
  rw [accel,Quaternion.self_mul_star,Quaternion.coe_mul_eq_smul,
    Quaternion.normSq_eq_norm_mul_self,sq,smul_smul,neg_one_mul,sq]

def dot (x y : Track Quat) : Track ℝ :=
  ⟨fun t => ⟪x t,y t⟫,x.continuous.inner y.continuous⟩

theorem dot_eq (x y : Track Quat) (t : Time) : dot x y t = ⟪x t,y t⟫ := rfl

theorem Slope.dot_rule {x x' y y' : Track Quat} (hx : Slope x x') (hy : Slope y y') :
    Slope (dot x y) (dot x' y + dot x y') := by
  intro t ht
  have he := (hx t ht).inner ℝ (hy t ht)
  rw [add_comm] at he
  exact he

def defect (x : Track Quat) : Track ℝ := dot x x - flat 1

def drift (x v : Track Quat) : Track ℝ := (2:ℝ) • dot v x

def radialTerm (x v : Track Quat) : Track ℝ := (-(2:ℝ)) • (dot v v * defect x)

theorem defect_at (x : Track Quat) (t : Time) : defect x t = ‖x t‖^2 - 1 := by
  change ⟪x t,x t⟫ - 1 = _
  rw [real_inner_self_eq_norm_sq]

theorem slope_defect {x v : Track Quat} (h : Slope x v) :
    Slope (defect x) (drift x v) := by
  have he : dot v x + dot x v - 0 = drift x v := by
    rw [sub_zero,drift,two_smul]
    congr 1
    exact ContinuousMap.ext fun t => real_inner_comm (v t) (x t)
  rw [← he]
  exact (h.dot_rule h).sub (slope_flat 1)

theorem slope_drift {x v a z : Track Quat} (h : Slope x v) (k : Slope v a)
    (ha : ∀ t, a t = accel s (x t) (v t) (z t)) :
    Slope (drift x v) (radialTerm x v) := by
  have he : (2:ℝ) • (dot a x + dot v v) = radialTerm x v := by
    ext t
    change 2 * (⟪a t,x t⟫ + ⟪v t,v t⟫) = -2 * (⟪v t,v t⟫ * (⟪x t,x t⟫-1))
    rw [ha,radial,real_inner_self_eq_norm_sq (v t)]
    ring
  rw [← he]
  exact (k.dot_rule h).smul _

end KS.Microscopic.Path
