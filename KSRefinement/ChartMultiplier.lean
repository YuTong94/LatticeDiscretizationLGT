import KSRefinement.ShellReconstruction
import KSRefinement.GaussianStationary

/-!
# Recovering the Lagrange multiplier from stationarity in the chart

Let L denote the derivative at the reference, R its right inverse and
J the derivative at the solution. The differential in the normal
coordinates is D = I + R(J-L). Its inverse transpose carries the
gradient back to a covector in the range of the transpose of L.
-/
noncomputable section
namespace KS.Flat
open Decay
open scoped Matrix Classical
set_option synthInstance.maxSize 1024

theorem multiplier_identity {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {L H : Matrix J I ℝ} {R : Matrix I J ℝ} {v : I → ℝ}
    (D : Matrix I I ℝ) (hd : D = 1 + R * (H - L)) (hi : D⁻¹ * D = 1)
    (hs : (D⁻¹ * (1-R*L))ᵀ *ᵥ v = 0) :
    v = Hᵀ *ᵥ (Rᵀ *ᵥ ((D⁻¹)ᵀ *ᵥ v)) := by
  let w := (D⁻¹)ᵀ *ᵥ v
  have hw : Dᵀ *ᵥ w = v := by
    rw [show w = _ from rfl,Matrix.mulVec_mulVec,← Matrix.transpose_mul,hi,
      Matrix.transpose_one,Matrix.one_mulVec]
  have hn : w = Lᵀ *ᵥ (Rᵀ *ᵥ w) := by
    rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,Matrix.transpose_sub,
      Matrix.transpose_one,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec,sub_eq_zero] at hs
    exact hs
  change v = Hᵀ *ᵥ (Rᵀ *ᵥ w)
  rw [← hw,hd,Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mulVec,
    Matrix.one_mulVec,Matrix.transpose_mul,← Matrix.mulVec_mulVec,
    Matrix.transpose_sub,Matrix.sub_mulVec,← hn,add_sub_cancel]

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Axial.Links} {r g η C s : ℝ}
    {x : Source N T k → ℝ}

theorem HardChart.multiplier (h : HardChart N T k B r g η C)
    (hz : ‖hardSolve N T k B s x‖ ≤ r) {v : Source N T k → ℝ}
    (hs : (solutionMatrix N T k B s x)ᵀ *ᵥ v = 0) :
    ∃ p : Target N T → ℝ, ‖p‖ ≤ C*(2*‖v‖) ∧
      v = (hardMatrix N T k B (hardSolve N T k B s x))ᵀ *ᵥ p := by
  let z := hardSolve N T k B s x
  let L := baseMatrix N T k B
  let R := hardSection N T k B
  let D := 1 + liftMatrix L R (hard N T k B) z
  obtain ⟨_,hi,_,ht⟩ := h.chart.inverse hz
  refine ⟨Rᵀ *ᵥ ((D⁻¹)ᵀ *ᵥ v),?_,multiplier_identity (L := L) (H := hardMatrix N T k B z) (R := R) (v := v) D rfl hi hs⟩
  exact (h.bound.sectionColumns.norm h.chart.decay.le h.cost.le _).trans
    (mul_le_mul_of_nonneg_left (ht.norm h.chart.decay.le zero_le_two v) h.cost.le)

end KS.Flat
