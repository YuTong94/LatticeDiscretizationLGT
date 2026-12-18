import KSRefinement.LiftedDerivative

/-!
# The inverse chart of a constraint with a small lifted remainder

The inverse is selected on a closed ball. It is single valued there,
and its restriction to the kernel of the linearization solves (5).
-/
noncomputable section
namespace KS.Decay
open Metric Filter Topology
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {x y z : X → ℝ} {r η : ℝ}

structure LevelChart (p : X → Z) (L : Matrix Y X ℝ) (R : Matrix X Y ℝ)
    (f : (X → ℝ) → Y → ℝ) (r η : ℝ) : Prop where
  right : L * R = 1
  radius : 0 < r
  decay : 0 < η
  smooth : ∀ z, ‖z‖ ≤ r → ∀ n : ℕ, ContDiffAt ℝ n f z
  rows : ∀ z, ‖z‖ ≤ r → ExpRows p p η (1/2) (liftMatrix L R f z)
  columns : ∀ z, ‖z‖ ≤ r → ExpRows p p η (1/2) (liftMatrix L R f z)ᵀ

def levelMap (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (r : ℝ) (y : X → ℝ) :=
  unrectify L R f r ((1-R*L) *ᵥ y)

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem diff (hz : ‖z‖ ≤ r) : DifferentiableAt ℝ f z :=
  (h.smooth z hz 1).differentiableAt (by simp)

theorem contraction (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖liftError L R f x - liftError L R f z‖ ≤ 1/2 * ‖x-z‖ :=
  (lifted_control h.decay.le (fun _ => h.diff) h.rows).1 x hx z hz

theorem inverse (hz : ‖z‖ ≤ r) :
    let D := 1 + liftMatrix L R f z
    D * D⁻¹ = 1 ∧ D⁻¹ * D = 1 ∧ ExpRows p p η 2 D⁻¹ ∧ ExpRows p p η 2 (D⁻¹)ᵀ := by
  obtain ⟨ha,hb,hc⟩ := (lifted_control h.decay.le (fun _ => h.diff) h.rows).2 z hz
  refine ⟨ha,hb,hc,?_⟩
  let : PseudoMetricSpace X := PseudoMetricSpace.induced p inferInstance
  let D := 1 + liftMatrix L R f z
  have hd : Rows η (1/2) (1-Dᵀ) := by
    rw [show D = 1 + liftMatrix L R f z from rfl,Matrix.transpose_add,Matrix.transpose_one,
      sub_add_eq_sub_sub,sub_self,zero_sub]
    intro i
    simpa only [Matrix.neg_apply,abs_neg] using! h.columns z hz i
  have hi := (hd.nearIdentity h.decay.le (by norm_num)).2.2
  rw [show 1/(1-1/2) = (2:ℝ) by norm_num,← Matrix.transpose_nonsing_inv] at hi
  exact hi

theorem lower (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖x-z‖ ≤ 2 * ‖rectify L R f x - rectify L R f z‖ := by
  have hu := norm_sub_le (rectify L R f x - rectify L R f z)
    (liftError L R f x - liftError L R f z)
  rw [show rectify L R f x - rectify L R f z - (liftError L R f x - liftError L R f z)
      = x-z by unfold rectify; abel] at hu
  linarith only [hu,h.contraction hx hz]

theorem injective (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ r)
    (he : rectify L R f x = rectify L R f z) : x = z := by
  have hh := h.lower hx hz
  rw [he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem undo (hz : ‖z‖ ≤ r) :
    unrectify L R f r (rectify L R f z) = z := by
  have hh : z ∈ closedBall (0 : X → ℝ) r := by rwa [mem_closedBall,dist_zero_right]
  obtain ⟨ha,hb⟩ := Function.invFunOn_pos (f := rectify L R f) ⟨z,hh,rfl⟩
  rw [mem_closedBall,dist_zero_right] at ha
  exact h.injective ha hz hb

theorem solve (hs : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖ < r/2) :
    let z := levelMap L R f r y
    ‖z‖ < r ∧ f z = 0 ∧ (1-R*L) *ᵥ z = (1-R*L) *ᵥ y ∧
      (∀ w : X → ℝ, ‖w‖ ≤ r → f w = 0 → (1-R*L) *ᵥ w = (1-R*L) *ᵥ y → w = z) ∧
      Tendsto (fun n : ℕ => (fun x => (1-R*L) *ᵥ y - liftError L R f x)^[n] 0)
        atTop (𝓝 z) := by
  obtain ⟨z,hz,hf,he,hu,ht⟩ := solve_constraint (C := f) (y := y) (q := 1/2)
    h.right h.radius (by norm_num) (by norm_num) (by linarith only [hs])
    (fun x hx w hw => h.contraction (by simpa [mem_closedBall] using hx)
      (by simpa [mem_closedBall] using hw))
  have heq : levelMap L R f r y = z := by
    rw [levelMap,← (rectify_iff L R h.right z y (f := f)).mpr ⟨hf,he⟩,h.undo hz.le]
  dsimp only
  rw [heq]
  exact ⟨hz,hf,he,hu,ht⟩

theorem forward (hs : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖ < r/2) :
    rectify L R f (levelMap L R f r y) = (1-R*L) *ᵥ y := by
  obtain ⟨_,hf,he,_⟩ := h.solve hs
  exact (rectify_iff L R h.right _ _).mpr ⟨hf,he⟩

theorem size (hs : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖ < r/2) :
    ‖levelMap L R f r y‖ ≤ 2 * (‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖) := by
  have hn := h.lower (h.solve hs).1.le (z := 0) (by rw [norm_zero]; exact h.radius.le)
  rw [sub_zero,h.forward hs,rectify_eq,Matrix.mulVec_zero,zero_add] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_two)

end LevelChart
end KS.Decay
