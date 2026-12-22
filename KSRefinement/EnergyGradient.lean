import KSRefinement.GradientMatrix
import KSRefinement.FreeGradient

/-!
# The gradient in the Gaussian coordinates of a regular fiber
-/
noncomputable section
namespace KS.Flat
open Axial Decay Block
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {B : Links}
  {r g η C δ t : ℝ} {y : Source N T k → ℝ}

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem gradient (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    gradVec (constrainedEnergy A m t B r) y =
      (solutionMatrix N T k B r y)ᵀ *ᵥ gradVec (freeEnergy A m t B) (hardSolve N T k B r y) +
      flatProjection (baseMatrix N T k B) *ᵥ y := by
  have he := (h.derivative hb hd hs).1
  have hf := (freeEnergy_smooth A hA m 1 ht B hz).differentiableAt (by simp)
  unfold constrainedEnergy
  rw [gradVec_add (hf.comp y he.differentiableAt)
    ((normalEnergy_smooth _ 1).differentiable (by simp) _),gradVec_comp hf he,
    gradVec_normal (L := baseMatrix N T k B) h.chart.right]

theorem projected_solution (y : Source N T k → ℝ) :
    flatProjection (baseMatrix N T k B) * (solutionMatrix N T k B r y)ᵀ = 0 := by
  have he := projection_square (L := baseMatrix N T k B) h.chart.right
  rw [solutionMatrix,levelMatrix,hardSection,normal_projection,Matrix.transpose_mul,
    Matrix.transpose_sub,Matrix.transpose_one,projection_symm,← Matrix.mul_assoc,
    Matrix.mul_sub,Matrix.mul_one,he,sub_self,Matrix.zero_mul]

theorem projected_gradient (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3) :
    let P := flatProjection (baseMatrix N T k B)
    P *ᵥ gradVec (constrainedEnergy A m t B r) y = P *ᵥ y := by
  dsimp only
  rw [h.gradient A hA m ht hb hd hs hz,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    h.projected_solution,Matrix.zero_mulVec,zero_add,Matrix.mulVec_mulVec,
    projection_square (L := baseMatrix N T k B) h.chart.right]

theorem critical_kernel (A : Interaction S) (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (hz : ‖hardSolve N T k B r y‖ < 1/3)
    (hy : gradVec (constrainedEnergy A m t B r) y = 0) :
    flatProjection (baseMatrix N T k B) *ᵥ y = 0 := by
  rw [← h.projected_gradient A hA m ht hb hd hs hz,hy,Matrix.mulVec_zero]

end HardChart

theorem gradient_origin (A : Interaction S) (hA : A.Regular) (k : ℕ)
    {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m,
      ∀ {t : ℝ}, |t| ≤ 1 → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/13 → Axial.Regular δ B →
      ∀ {r g η : ℝ}, HardChart N T k B r g η C →
      C * (originCost k * δ) < r/2 → 2*C*(originCost k * δ) < 1/3 →
      ‖gradVec (constrainedEnergy A m t B r) (0 : Source N T k → ℝ)‖ ≤ M*δ := by
  obtain ⟨F,hf,he⟩ := free_gradient A hA k
  have ho := originCost_nonneg k
  refine ⟨2*C*(F*(1+2*C*originCost k)),by positivity,?_⟩
  intro N T _ _ B m t ht δ hd hδ hb r g η h hr hz
  have hs : C * (‖(0 : Source N T k → ℝ)‖ + originCost k * δ) < r/2 := by simpa using hr
  have hu := h.solution hb hd hs
  have hw := hu.size
  rw [norm_zero,zero_add] at hw
  have hx := hw.trans_lt hz
  rw [h.gradient A hA m ht hb hd hs hx,Matrix.mulVec_zero,add_zero]
  refine ((h.derivative_rows hu).2.norm h.chart.decay.le (by positivity) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((he N T B m ht hd hδ hb _ hx).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hw δ) hf)) (by positivity :
      0 ≤ 2*C)).trans_eq ?_
  ring

end KS.Flat
