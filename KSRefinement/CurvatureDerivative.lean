import KSRefinement.CurvatureEquation

/-!
# Differentiating the covariant heat equation

The moving parallel transports contribute an additional commutator
with the link velocity. The identity can be applied repeatedly.
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {t : ℝ} {s : Set ℝ} {X : ℝ → Section N}
    {Y : Section N} {x : Vertex N} {a : ℝ → SU2} {q : ℝ → Quat} {v w : Quat}
variable (U : Config N) (i j : Fin 2)

theorem carry_deriv {r : ℝ} (ha : Moves a v r s t) (hv : star v = -v)
    (hq : HasDerivWithinAt q w s t) :
    HasDerivWithinAt (fun u => carry (a u) (q u))
      (carry (a t) w + r • (v*carry (a t) (q t) - carry (a t) (q t)*v)) s t := by
  unfold Moves at ha
  have hh := (ha.mul hq).mul (star_deriv ha)
  rw [Quaternion.star_smul,star_mul,hv,mul_neg,smul_neg,mul_neg,add_mul,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,add_comm _ ((a t:Quat)*w*star (a t:Quat)),
    add_assoc,← sub_eq_add_neg,← smul_sub] at hh
  simp only [carry,Pi.mul_apply,mul_assoc] at hh ⊢
  exact hh

def bracket (W Z : Section N) := W*Z - Z*W

def correction (X : Section N) :=
  crossLap U i X + bracket (wind U i) (up U i X)

def derived (X Y : Section N) := plus U i Y + correction U i X

theorem HeatAt.up_deriv (h : HeatAt V X Y s t) (hv : Motion V ((N:ℝ)^2) s t) (x : Vertex N) :
    HasDerivWithinAt (fun u => up (V u) i (X u) x)
      ((up (V t) i (lap (V t) (X t)+Y) +
        (N:ℝ)^2 • bracket (velocity (V t) i) (up (V t) i (X t))) x) s t :=
  carry_deriv (hv.moves x i) (velocity_skew _ _ _) (h (x+axis i))

theorem correction_eq (X Y : Section N) :
    (N:ℝ) • ((up U i (lap U X + Y) +
        (N:ℝ)^2 • bracket (velocity U i) (up U i X)) - (lap U X + Y)) =
      lap U (plus U i X) + derived U i X Y := by
  rw [add_sub_right_comm,smul_add,← plus_eq,map_add,plus_lap,derived,correction,wind_eq,
    bracket,bracket,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_sub,
    smul_sub]
  abel

theorem HeatAt.plus_deriv (h : HeatAt V X Y s t) (hv : Motion V ((N:ℝ)^2) s t) :
    HeatAt V (fun u => plus (V u) i (X u)) (derived (V t) i (X t) Y) s t := by
  intro y
  dsimp only
  rw [← correction_eq]
  exact ((h.up_deriv i hv y).sub (h y)).const_smul (N:ℝ)

end KS.WilsonHeat
