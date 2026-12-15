import KSRefinement.PulledRows

/-!
# Comparing the constrained Hessian to the projected reference Hessian

The reference has the actual coarse connection B but zero fine
coordinates. It can have nontrivial holonomy. At this point the
nonlinear inverse correction is exactly the identity.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r g η θ C H L a : ℝ}

def referenceHessian (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    (F : (Source N T k → ℝ) → ℝ) := flatHessian (baseMatrix N T k B) (hessian F 0)

theorem tangent_zero (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :
    tangentMatrix N T k B 0 = hardKernel N T k B := by
  rw [tangentMatrix,baseMatrix,hardMatrix,level_at_base]
  rfl

theorem normal_zero (N T k : ℕ) [NeZero N] [NeZero T] (B : Links) :
    normalMatrix N T k B 0 = hardSection N T k B := by
  rw [normalMatrix,levelNormal,liftMatrix,baseMatrix,hardMatrix,sub_self,
    Matrix.mul_zero,add_zero,inv_one,Matrix.one_mul]

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem reference_difference (F : (Source N T k → ℝ) → ℝ) :
    let K := hardKernel N T k B
    let w := (hardSection N T k B)ᵀ *ᵥ gradVec F 0
    pulledMatrix N T k B F 0 - referenceHessian N T k B F =
      -(Kᵀ * constraintForm (hard N T k B) 0 w * K) := by
  have hp := projection_square (L := baseMatrix N T k B) h.chart.right
  dsimp only [pulledMatrix,referenceHessian,flatHessian,multiplierAt]
  rw [normal_zero,tangent_zero,hardKernel,hardSection,normal_projection,projection_symm,hp,
    Matrix.mul_sub _ (hessian F 0),Matrix.sub_mul]
  abel

theorem reference_rows (F : (Source N T k → ℝ) → ℝ) (hη : θ ≤ η) (he : θ ≤ 1)
    (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hH : 0 ≤ H) (hf : FormControl N T k B a H L) :
    let p := finePos N T k
    ExpRows p p θ (C*(H*(C*‖gradVec F 0‖))*C)
      (pulledMatrix N T k B F 0 - referenceHessian N T k B F) := by
  let w := (hardSection N T k B)ᵀ *ᵥ gradVec F 0
  have hw : ‖w‖ ≤ C*‖gradVec F 0‖ := h.bound.sectionColumns.norm h.chart.decay.le h.cost.le _
  have hk := h.kernelRows.restrict hη
  have hk' : ExpRows (finePos N T k) (finePos N T k) θ C (hardKernel N T k B)ᵀ := by
    rw [hardKernel,hardSection,normal_projection,Matrix.transpose_sub,Matrix.transpose_one,projection_symm]
    exact h.bound.kernel.restrict hη
  have hu := ((hf.rows 0 (by simpa) w).restrict he).mono (mul_le_mul_of_nonneg_left hw hH)
  have hx := (hk'.mul hu hθ (mul_nonneg hH (mul_nonneg h.cost.le (norm_nonneg _)))).mul hk hθ
    h.cost.le
  dsimp only
  rw [h.reference_difference]
  simpa only [ExpRows,Matrix.neg_apply,abs_neg] using hx

end HardChart
end KS.Flat
