import KSRefinement.RectifiedRows
import KSRefinement.ConstraintRows

/-!
# Weighted matrix bounds before substituting the level solution
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial Block
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {a b r g η θ H L C : ℝ}

theorem FormControl.apply (h : FormControl N T k B b H L) (ha : a ≤ b)
    (hH : 0 ≤ H) (hL : 0 ≤ L) {A D : ℝ} {w : (Source N T k → ℝ) → Target N T → ℝ}
    (hw : VectorControl (closedBall 0 a) A D w) :
    RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) 1 (H*A) (H*D + L*A)
      (fun x => constraintForm (hard N T k B) x (w x)) := by
  have hb {x : Source N T k → ℝ} (hx : x ∈ closedBall 0 a) :=
    (mem_closedBall_zero_iff.mp hx).trans ha
  refine ⟨mul_nonneg hH hw.size,add_nonneg (mul_nonneg hH hw.slope) (mul_nonneg hL hw.size),
    fun x hx => (h.rows x (hb hx) (w x)).mono
      (mul_le_mul_of_nonneg_left (hw.bound x hx) hH),fun x hx y hy => ?_⟩
  apply (h.change x y (hb hx) (hb hy) (w x) (w y)).mono
  refine (add_le_add (mul_le_mul_of_nonneg_left (hw.change x hx y hy) hH)
    (mul_le_mul_of_nonneg_left (hw.bound x hx) (mul_nonneg hL (norm_nonneg (y-x))))).trans_eq ?_
  ring

def multiplierAt (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (F : (Source N T k → ℝ) → ℝ) (z : Source N T k → ℝ) :=
  (normalMatrix N T k B z)ᵀ *ᵥ gradVec F z

def pulledMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (F : (Source N T k → ℝ) → ℝ) (z : Source N T k → ℝ) :=
  let D := tangentMatrix N T k B z
  Dᵀ * (hessian F z - constraintForm (hard N T k B) z (multiplierAt N T k B F z)) * D +
    flatProjection (baseMatrix N T k B)

def pulledSize (C M U H A : ℝ) := M * (U + H*(M*A)) * M + C

def pulledSlope (M P U V H L A D : ℝ) :=
  let G := U + H*(M*A)
  let G' := V + (H*(P*A + M*D) + L*(M*A))
  (P*G + M*G') * M + M*G*P

theorem HardChart.pulled_control (h : HardChart N T k B r g η C)
    {M P U V A D : ℝ} {F : (Source N T k → ℝ) → ℝ}
    (hθ : 0 ≤ θ) (hη : θ ≤ η) (he : θ ≤ 1)
    (ht : TangentControl N T k B a η M P)
    (hF : RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) θ U V (hessian F))
    (hG : VectorControl (closedBall 0 a) A D (gradVec F)) (ha : a ≤ b)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hf : FormControl N T k B b H L) :
    RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) θ
      (pulledSize C M U H A) (pulledSlope M P U V H L A D) (pulledMatrix N T k B F) := by
  have hw := ht.lift.mulVec hG h.chart.decay.le
  have hc := hF.sub ((hf.apply ha hH hL hw).restrict he)
  have hu := ((ht.cols.restrict hη).mul hc hθ).mul (ht.rows.restrict hη) hθ
  have hv := hu.add (RowControl.const h.cost.le (h.bound.projection.restrict hη))
  rw [add_zero] at hv
  exact hv

theorem HardChart.pulled_eq (h : HardChart N T k B r g η C)
    {S : Schedule} (A : Interaction S) (hA : A.Regular) (m : ℕ) {t δ : ℝ} (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) {y : Source N T k → ℝ}
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    hessian (constrainedEnergy A m t B r) y =
      pulledMatrix N T k B (freeEnergy A m t B) (hardSolve N T k B r y) :=
  h.hessian_formula A hA m ht hb hd hs hz

end KS.Flat
