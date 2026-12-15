import KSRefinement.LevelSecond
import KSRefinement.EnergyGradient

/-!
# The second derivative term as a local constraint form

The multiplier is the adjoint of the corrected right inverse applied
to the free gradient. This formula separates the inverse operators
from the two local second derivatives.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Axial Block
open scoped Matrix Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {f : (I → ℝ) → J → ℝ} {x : I → ℝ}

def pairing (w : J → ℝ) : (J → ℝ) →L[ℝ] ℝ :=
  ∑ j, w j • (ContinuousLinearMap.proj j : (J → ℝ) →L[ℝ] ℝ)

theorem pairing_apply (w : J → ℝ) (v : J → ℝ) : pairing w v = v ⬝ᵥ w := by
  rw [dotProduct_comm]
  simp only [pairing,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rfl

def constraintForm (f : (I → ℝ) → J → ℝ) (x : I → ℝ) (w : J → ℝ) :=
  hessian (pairing w ∘ f) x

omit [DecidableEq I] in
theorem paired_d2 (hf : ContDiffAt ℝ 2 f x) (w : J → ℝ) (u v : I → ℝ) :
    fderiv ℝ (fderiv ℝ (pairing w ∘ f)) x u v =
      fderiv ℝ (fderiv ℝ f) x u v ⬝ᵥ w := by
  rw [d2_comp (pairing w).contDiff.contDiffAt hf,d2_linear,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.zero_apply,zero_add,(pairing w).hasFDerivAt.fderiv,pairing_apply]

theorem constraintForm_apply (hf : ContDiffAt ℝ 2 f x) (w : J → ℝ) (i j : I) :
    constraintForm f x w i j =
      iteratedFDeriv ℝ 2 f x ![unit i,unit j] ⬝ᵥ w := by
  rw [constraintForm,hessian,paired_d2 hf,iteratedFDeriv_two_apply]
  rfl

theorem contraction_entry (hf : ContDiffAt ℝ 2 f x)
    (F : (I → ℝ) → ℝ) (D : Matrix I I ℝ) (W : Matrix I J ℝ) (i j : I) :
    fderiv ℝ F x (-(W *ᵥ fderiv ℝ (fderiv ℝ f) x (D *ᵥ unit i) (D *ᵥ unit j))) =
      -(Dᵀ * constraintForm f x (Wᵀ *ᵥ gradVec F x) * D) i j := by
  rw [map_neg,fderiv_grad,constraintForm,hessian_mul,paired_d2 hf,dotProduct_comm,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_comm]

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {B : Links}
    {r g η C δ t : ℝ} {y : Source N T k → ℝ}

def normalMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (z : Source N T k → ℝ) :=
  levelNormal (baseMatrix N T k B) (hardSection N T k B) (hard N T k B) z

theorem HardChart.second (h : HardChart N T k B r g η C)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (hs : C * (‖y‖ + originCost k * δ) < r/2)
    (u v : Source N T k → ℝ) :
    let z := hardSolve N T k B r y
    let D := solutionMatrix N T k B r y
    fderiv ℝ (fderiv ℝ (hardSolve N T k B r)) y u v =
      -(normalMatrix N T k B z *ᵥ fderiv ℝ (fderiv ℝ (hard N T k B)) z (D *ᵥ u) (D *ᵥ v)) :=
  h.chart.second (h.margin hb hd hs) u v

theorem HardChart.hessian_formula (h : HardChart N T k B r g η C)
    (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    let z := hardSolve N T k B r y
    let D := solutionMatrix N T k B r y
    let P := flatProjection (baseMatrix N T k B)
    let F := (freeEnergy A m t B : (Source N T k → ℝ) → ℝ)
    let w := (normalMatrix N T k B z)ᵀ *ᵥ gradVec F z
    hessian (constrainedEnergy A m t B r) y =
      Dᵀ * (hessian F z - constraintForm (hard N T k B) z w) * D + P := by
  have hf := h.chart.smooth _ (h.solution hb hd hs).inside.le 2
  dsimp only
  rw [h.energy_hessian A hA m ht hb hd hs hz,projection_symm,
    projection_square (L := baseMatrix N T k B) h.chart.right,
    Matrix.mul_sub,Matrix.sub_mul,sub_eq_add_neg]
  congr 2
  ext i j
  rw [Matrix.of_apply,h.second hb hd hs,Matrix.neg_apply]
  exact contraction_entry hf _ _ _ _ _

end KS.Flat
