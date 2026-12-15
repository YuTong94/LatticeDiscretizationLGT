import KSRefinement.WilsonFlux

/-!
# Left velocities of the Wilson links and their ordered products
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set
variable {V : ℝ → Config N} {t r : ℝ} {s : Set ℝ} {x : Vertex N}
  {a b : ℝ → SU2} {v w : Quat}

def Motion (V : ℝ → Config N) (r : ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  ∀ x i, HasDerivWithinAt (fun u => (V u x i : Quat)) (r • force (V t) (x,i)) s t

theorem motion_of_solves {a : ℝ} {Φ : Flow N} (h : Solves a Φ) (U : Config N) (ht : 0 ≤ t) :
    Motion (fun u => Φ u U) (a^2)⁻¹ (Ici 0) t := by
  intro x i
  have he := h.ode U t ht
  rw [gradient_eq,smul_smul,show -(4/a^2)*(-1/4) = (a^2)⁻¹ by ring] at he
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Link N => Quat) (x,i)).hasFDerivAt.comp_hasDerivWithinAt
    _ he

def Moves (a : ℝ → SU2) (v : Quat) (r : ℝ) (s : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt (fun u => (a u : Quat)) (r • (v * (a t : Quat))) s t

theorem Moves.mul (ha : Moves a v r s t) (hb : Moves b w r s t) :
    Moves (fun u => a u * b u) (v + carry (a t) w) r s t := by
  unfold Moves at *
  have hd := ha.mul hb
  rw [smul_mul_assoc,mul_smul_comm,← smul_add] at hd
  change HasDerivWithinAt _ (r • ((v+carry (a t) w) * ((a t:Quat)*b t))) _ _
  rw [add_mul,← mul_assoc,← mul_assoc,carry_apply,mul_assoc (a t:Quat)]
  exact hd

theorem star_deriv {f : ℝ → Quat} (h : HasDerivWithinAt f v s t) :
    HasDerivWithinAt (fun u => star (f u)) (star v) s t := by
  letI : StarModule ℝ Quat := ⟨fun c x => by rw [star_trivial c, Quaternion.star_smul]⟩
  exact (starL' ℝ (A := Quat)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h

theorem Moves.close (ha : Moves a v r s t) (hb : Moves b w r s t) (hw : star w = -w) :
    let p := (a t : Quat) * star (b t : Quat)
    HasDerivWithinAt (fun u => (a u : Quat) * star (b u : Quat))
      (r • (v*p - p*w)) s t := by
  unfold Moves at *
  have hd := ha.mul (star_deriv hb)
  rw [Quaternion.star_smul,star_mul,hw,mul_neg,smul_mul_assoc,mul_smul_comm,
    ← smul_add,mul_neg,← sub_eq_add_neg,mul_assoc,← mul_assoc _ (star _)] at hd
  exact hd

omit [NeZero N] in
theorem Motion.east (h : Motion V r s t) (x : Vertex N) :
    Moves (fun u => V u x 0) (speedX (V t) x) r s t := by
  have hh := h x 0
  rw [force_X] at hh
  exact hh

omit [NeZero N] in
theorem Motion.north (h : Motion V r s t) (x : Vertex N) :
    Moves (fun u => V u x 1) (speedY (V t) x) r s t := by
  have hh := h x 1
  rw [force_Y] at hh
  exact hh

end KS.WilsonHeat
