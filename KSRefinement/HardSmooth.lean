import KSRefinement.LevelDeterminant
import KSRefinement.HardSolution

/-!
# The derivative of the periodic solution and the determinant weight
-/
noncomputable section
namespace KS.Flat
open Axial Decay
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {δ r g η C : ℝ}
  {y : Source N T k → ℝ}

def hardWeight (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :=
  levelWeight (baseMatrix N T k B) (hardSection N T k B) (hard N T k B)

def solutionMatrix (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) (r : ℝ)
    (y : Source N T k → ℝ) :=
  levelMatrix (baseMatrix N T k B) (hardSection N T k B) (hard N T k B)
    (hardSolve N T k B r y)

theorem level_at_base {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (f : (X → ℝ) → Y → ℝ) (R : Matrix X Y ℝ) :
    levelMatrix (jacobian f 0) R f 0 = 1 - R * jacobian f 0 := by
  rw [levelMatrix,liftMatrix,sub_self,Matrix.mul_zero,add_zero,inv_one,Matrix.one_mul]

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem derivative (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) :
    HasFDerivAt (hardSolve N T k B r)
      (Matrix.toLin' (solutionMatrix N T k B r y)).toContinuousLinearMap y ∧
      ∀ n : ℕ, ContDiffAt ℝ n (hardSolve N T k B r) y :=
  h.chart.level_smooth (y := y) (h.margin hb hd hs)

theorem derivative_rows (hy : HardSolution B r C δ y) :
    let A := solutionMatrix N T k B r y
    ExpRows (finePos N T k) (finePos N T k) η (2*C) A ∧
    ExpRows (finePos N T k) (finePos N T k) η (2*C) Aᵀ := by
  obtain ⟨_,_,ha,hb⟩ := h.chart.inverse hy.inside.le
  refine ⟨ha.mul h.kernelRows h.chart.decay.le h.cost.le,?_⟩
  have he : (hardKernel N T k B)ᵀ = hardKernel N T k B := by
    rw [hardKernel,hardSection,normal_projection,Matrix.transpose_sub,Matrix.transpose_one,
      projection_symm]
  dsimp only [solutionMatrix,levelMatrix]
  rw [Matrix.transpose_mul,show (1 - hardSection N T k B * baseMatrix N T k B)ᵀ =
    hardKernel N T k B from he,mul_comm (2:ℝ)]
  exact h.kernelRows.mul hb h.chart.decay.le zero_le_two

theorem weight (hy : HardSolution B r C δ y) :
    let z := hardSolve N T k B r y
    0 < hardWeight N T k B z ∧
    ∀ n : ℕ, ContDiffAt ℝ n (fun w => -Real.log (hardWeight N T k B w)) z :=
  ⟨h.chart.weight_pos h.bound.gap h.gap hy.inside.le,
   h.chart.log_weight_smooth h.bound.gap h.gap hy.inside.le⟩

theorem weight_in_y (hb : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hs : C * (‖y‖ + originCost k * δ) < r/2) (n : ℕ) :
    ContDiffAt ℝ n (fun v => -Real.log (hardWeight N T k B (hardSolve N T k B r v))) y :=
  ((h.weight (h.solution hb hd hs)).2 n).comp y ((h.derivative hb hd hs).2 n)

theorem solution_zero (hb : Axial.Regular 0 B) : hardSolve N T k B r 0 = 0 := by
  have hy := h.solution hb le_rfl (y := 0)
    (by simpa using half_pos h.chart.radius)
  have hl := hy.size
  simp only [norm_zero,mul_zero,add_zero] at hl
  exact norm_le_zero_iff.mp hl

theorem derivative_zero (hb : Axial.Regular 0 B) :
    HasFDerivAt (hardSolve N T k B r)
      (Matrix.toLin' (hardKernel N T k B)).toContinuousLinearMap 0 := by
  have hd := (h.derivative hb le_rfl (y := 0)
    (by simpa using half_pos h.chart.radius)).1
  rw [solutionMatrix,h.solution_zero hb] at hd
  rw [hardKernel,show baseMatrix N T k B = jacobian (hard N T k B) 0 from rfl,
    ← level_at_base]
  exact hd

end HardChart
end KS.Flat
