import KSRefinement.OrthogonalBounds
import KSRefinement.Constraint

/-!
# Derivative and inverse estimates for the lifted constraint

The chart on the full coordinate space is the identity plus the
lifted difference from the linear constraint. We keep the value
at zero, since the reference need not block to the prescribed field.
-/
noncomputable section
namespace KS.Decay
open Metric
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X]
  (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)

def liftError (z : X → ℝ) := R *ᵥ (f z - L *ᵥ z)

def liftMatrix (z : X → ℝ) := R * (Flat.jacobian f z - L)

def rectify (z : X → ℝ) := z + liftError L R f z

def unrectify (r : ℝ) := Function.invFunOn (rectify L R f) (closedBall 0 r)

theorem rectify_eq (z : X → ℝ) :
    rectify L R f z = (1 - R*L) *ᵥ z + R *ᵥ f z := by
  rw [rectify,liftError,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  abel

variable [DecidableEq Y] {f} {x : X → ℝ}

theorem lifted_derivative (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (liftError L R f)
      (Matrix.toLin' (liftMatrix L R f x)).toContinuousLinearMap x := by
  have h := (Matrix.toLin' R).toContinuousLinearMap.hasFDerivAt.comp x
    (hf.hasFDerivAt.sub (Matrix.toLin' L).toContinuousLinearMap.hasFDerivAt)
  have he : (Matrix.toLin' (liftMatrix L R f x)).toContinuousLinearMap =
      (Matrix.toLin' R).toContinuousLinearMap.comp
       (fderiv ℝ f x - (Matrix.toLin' L).toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change (R * (Flat.jacobian f x - L)) *ᵥ v =
      R *ᵥ (fderiv ℝ f x v - L *ᵥ v)
    rw [← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Flat.jacobian_apply]
  rw [he]
  exact h

theorem rectify_derivative (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (rectify L R f)
      (Matrix.toLin' (1 + liftMatrix L R f x)).toContinuousLinearMap x := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).add (lifted_derivative L R hf)
  rw [map_add]
  change HasFDerivAt _ ((Matrix.toLin' (1 : Matrix X X ℝ)).toContinuousLinearMap +
    (Matrix.toLin' (liftMatrix L R f x)).toContinuousLinearMap) x
  have he : (Matrix.toLin' (1 : Matrix X X ℝ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (X → ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    exact Matrix.one_mulVec v
  rw [he]
  exact h

omit [DecidableEq X] in
theorem rectify_constraint (right : L * R = 1) (z : X → ℝ) :
    L *ᵥ rectify L R f z = f z := by
  rw [rectify,liftError,Matrix.mulVec_add,Matrix.mulVec_mulVec,right,Matrix.one_mulVec,
    add_sub_cancel]

theorem rectify_iff (right : L * R = 1) (z y : X → ℝ) :
    rectify L R f z = (1-R*L) *ᵥ y ↔
      f z = 0 ∧ (1-R*L) *ᵥ z = (1-R*L) *ᵥ y := by
  rw [← constraint_iff right,rectify,eq_comm,sub_eq_iff_eq_add]
  rfl

variable {L R} [PseudoMetricSpace Z] {p : X → Z} {r η : ℝ}

/-- A single bound on the derivative in the ambient geometry suffices. -/
theorem lifted_control (hη : 0 ≤ η)
    (hd : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℝ f z)
    (hh : ∀ z, ‖z‖ ≤ r → ExpRows p p η (1/2) (liftMatrix L R f z)) :
    (∀ x, ‖x‖ ≤ r → ∀ w, ‖w‖ ≤ r →
      ‖liftError L R f x - liftError L R f w‖ ≤ (1/2) * ‖x-w‖) ∧
    ∀ z, ‖z‖ ≤ r →
      let D := 1 + liftMatrix L R f z
      D * D⁻¹ = 1 ∧ D⁻¹ * D = 1 ∧ ExpRows p p η 2 D⁻¹ := by
  letI : PseudoMetricSpace X := PseudoMetricSpace.induced p inferInstance
  have hb (z : X → ℝ) : z ∈ closedBall (0 : X → ℝ) r ↔ ‖z‖ ≤ r := by
    rw [mem_closedBall,dist_zero_right]
  obtain ⟨hl,hi⟩ := constraint_derivative (L := L) (R := R) (C := f)
    (r := r) (q := 1/2) (liftMatrix L R f) hη (by norm_num) (by norm_num)
    (fun z hz => lifted_derivative L R (hd z ((hb z).mp hz)))
    (fun z hz => hh z ((hb z).mp hz))
  refine ⟨fun x hx w hw => hl x ((hb x).mpr hx) w ((hb w).mpr hw),fun z hz => ?_⟩
  have h := hi z ((hb z).mpr hz)
  rw [show 1/(1-1/2) = (2:ℝ) by norm_num] at h
  exact h

end KS.Decay
