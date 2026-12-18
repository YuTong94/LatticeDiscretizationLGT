import KSRefinement.CovariantSource

/-!
# The exact inhomogeneous covariant heat equation at unit physical speed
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

theorem equation :
    (N:ℝ)^2 • ((N:ℝ)^2 • squareRate U) = lap U (curv U) + source U (curv U) := by
  have he : squareRate U = leftFlux U * square U + square U * rightFlux U := rfl
  rw [source,← add_assoc,← add_assoc,← lap_skew,lap_split,fluxL_eq,fluxR_eq,curv,he]
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_add,mul_sub,sub_mul,
    mul_one,one_mul]
  simp only [smul_add,smul_sub]
  abel

def HeatAt (V : ℝ → Config N) (X : ℝ → Section N) (Y : Section N)
    (s : Set ℝ) (t : ℝ) :=
  ∀ x, HasDerivWithinAt (fun u => X u x) ((lap (V t) (X t) + Y) x) s t

theorem Motion.heat (h : Motion V ((N:ℝ)^2) s t) :
    HeatAt V (fun u => curv (V u)) (source (V t) (curv (V t))) s t := by
  intro y
  rw [← equation]
  exact ((h.square y).sub_const 1).const_smul ((N:ℝ)^2)

def velocity (x : Vertex N) :=
  if i = 0 then speedX U x else speedY U x

def wind (i : Fin 2) : Section N :=
  if i = 0 then minus U 1 (skew (curv U)) else -minus U 0 (skew (curv U))

omit [NeZero N] in
theorem velocity_skew (x : Vertex N) : star (velocity U i x) = -velocity U i x := by
  unfold velocity
  split <;> simp only [speedX,speedY,bwd,star_sub,carry_star,flux,Quaternion.star_im,carry_neg]
    <;> abel

theorem wind_eq : wind U i = (N:ℝ) • ((N:ℝ)^2 • velocity U i) := by
  rw [wind,skew_curv,minus_eq,minus_eq,map_smul,map_smul,← smul_sub,← smul_sub]
  by_cases hi : i = 0
  · rw [ite_eq_left hi,show velocity U i = speedX U from funext fun _ => ite_eq_left hi]
    rfl
  rw [ite_eq_right hi,show velocity U i = speedY U from funext fun _ => ite_eq_right hi,
    ← smul_neg,← smul_neg,neg_sub]
  rfl

omit [NeZero N] in
theorem Motion.moves (h : Motion V ((N:ℝ)^2) s t) (x : Vertex N) (i : Fin 2) :
    Moves (fun u => V u x i) (velocity (V t) i x) ((N:ℝ)^2) s t := by
  fin_cases i
  · exact h.east x
  exact h.north x

end KS.WilsonHeat
