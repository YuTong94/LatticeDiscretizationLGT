import KSRefinement.RowControl

/-!
# Variation of the inverse derivative, tangent map and normal lift
-/
noncomputable section
namespace KS.Flat
open Decay Axial Metric
open scoped Matrix Classical

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r a g η C L : ℝ}

def rectMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (x : Source N T k → ℝ) :=
  1 + liftMatrix (baseMatrix N T k B) (hardSection N T k B) (hard N T k B) x

def tangentMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  levelMatrix (baseMatrix N T k B) (hardSection N T k B) (hard N T k B)

def LocalJacobian (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (a L : ℝ) :=
  ∀ x y : Source N T k → ℝ, ‖x‖ ≤ a → ‖y‖ ≤ a →
    let H := hardMatrix N T k B y - hardMatrix N T k B x
    ExpRows (coarsePos N T) (finePos N T k) 1 (L*‖y-x‖) H ∧
    ExpRows (finePos N T k) (coarsePos N T) 1 (L*‖y-x‖) Hᵀ

structure TangentControl (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (a η M D : ℝ) : Prop where
  rows : RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) η M D
    (tangentMatrix N T k B)
  cols : RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) η M D
    (fun x => (tangentMatrix N T k B x)ᵀ)
  lift : RowControl (coarsePos N T) (finePos N T k) (closedBall 0 a) η M D
    (fun x => (normalMatrix N T k B x)ᵀ)

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem rect_change (hη : η ≤ 1) (hl : 0 ≤ L) (hj : LocalJacobian N T k B a L)
    {x y : Source N T k → ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
    let p := finePos N T k
    let J := rectMatrix N T k B y - rectMatrix N T k B x
    ExpRows p p η (C*L*‖y-x‖) J ∧ ExpRows p p η (C*L*‖y-x‖) Jᵀ := by
  obtain ⟨hu,hv⟩ := hj x y hx hy
  dsimp only [rectMatrix,liftMatrix]
  rw [add_sub_add_left_eq_sub,← Matrix.mul_sub,sub_sub_sub_cancel_right,
    Matrix.transpose_mul]
  constructor
  · rw [mul_assoc]
    exact h.bound.sectionRows.mul (hu.restrict hη) h.chart.decay.le (by positivity)
  rw [mul_comm C L,mul_right_comm]
  exact (hv.restrict hη).mul h.bound.sectionColumns h.chart.decay.le h.cost.le

theorem rect_rows (hη : η ≤ 1) (ha : a ≤ r) (hl : 0 ≤ L) (hj : LocalJacobian N T k B a L) :
    let p := finePos N T k
    let U := rectMatrix N T k B
    RowControl p p (closedBall 0 a) η 2 (2*(C*L)*2) (fun x => (U x)⁻¹) ∧
      RowControl p p (closedBall 0 a) η 2 (2*(C*L)*2) (fun x => ((U x)⁻¹)ᵀ) := by
  let U := rectMatrix N T k B
  have hr (x : Source N T k → ℝ) (hx : x ∈ closedBall 0 a) :=
    h.chart.inverse ((mem_closedBall_zero_iff.mp hx).trans ha)
  have hc := h.cost
  dsimp only
  constructor
  · refine RowControl.inverse h.chart.decay.le zero_le_two (mul_nonneg hc.le hl) ?_ ?_
    · intro x hx
      obtain ⟨hi,hj,hb,_⟩ := hr x hx
      exact ⟨hi,hj,hb⟩
    exact fun _ hx _ hy => (h.rect_change hη hl hj (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy)).1
  simp only [Matrix.transpose_nonsing_inv]
  refine RowControl.inverse (U := fun x => (U x)ᵀ) h.chart.decay.le zero_le_two
    (mul_nonneg hc.le hl) ?_ ?_
  · intro x hx
    obtain ⟨hi,hj,_,hb⟩ := hr x hx
    rw [← Matrix.transpose_nonsing_inv,← Matrix.transpose_mul,← Matrix.transpose_mul]
    exact ⟨(congrArg Matrix.transpose hj).trans Matrix.transpose_one,
      (congrArg Matrix.transpose hi).trans Matrix.transpose_one,hb⟩
  intro x hx y hy
  rw [← Matrix.transpose_sub]
  exact (h.rect_change hη hl hj (mem_closedBall_zero_iff.mp hx)
    (mem_closedBall_zero_iff.mp hy)).2

theorem tangent_control (hη : η ≤ 1) (ha : a ≤ r) (hl : 0 ≤ L)
    (hj : LocalJacobian N T k B a L) :
    TangentControl N T k B a η (2*C) (2*(C*L)*2*C) := by
  obtain ⟨hu,hv⟩ := h.rect_rows hη ha hl hj
  have hw : ExpRows (finePos N T k) (finePos N T k) η C (hardKernel N T k B)ᵀ := by
    rw [hardKernel,hardSection,normal_projection,Matrix.transpose_sub,Matrix.transpose_one,
      projection_symm]
    exact h.bound.kernel
  have ht := hu.mul (RowControl.const h.cost.le h.kernelRows) h.chart.decay.le
  have hc := (RowControl.const h.cost.le hw).mul hv h.chart.decay.le
  have hl' := (RowControl.const h.cost.le h.bound.sectionColumns).mul hv h.chart.decay.le
  simp only [mul_zero,add_zero,zero_mul,zero_add] at ht hc hl'
  refine ⟨ht,?_,?_⟩
  · simp only [tangentMatrix,levelMatrix,Matrix.transpose_mul,mul_comm (2:ℝ) C,
      mul_comm (2*(C*L)*2) C]
    exact hc
  simp only [normalMatrix,levelNormal,Matrix.transpose_mul,mul_comm (2:ℝ) C,
    mul_comm (2*(C*L)*2) C]
  exact hl'

end HardChart
end KS.Flat
