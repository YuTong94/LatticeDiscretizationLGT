import KSRefinement.BoxNormal

/-!
# Transpose tangent and logarithm of the hard-coordinate correction

The transpose tangent transports the free gradient back to kernel
coordinates. Both uses of the inverse have bounds on the full patch.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Axial ShellChart Decay Real Trial Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P] {a : Radii k}
  {B V : Links} {R L η : ℝ} {x : Source N T k → ℝ} {w : Source M P k → ℝ}
  {z : Point N T} {y : Point M P} {hz : Fits N T R} {hy : Fits M P R}

theorem normal_inverse (h : HardChart N T k B a.r a.g a.η a.C) (hx : ‖x‖ ≤ a.d) :
    let A := (Radii.normalMap N T k B x)ᵀ
    IsUnit A.det ∧ ExpRows (finePos N T k) (finePos N T k) a.η 2 A⁻¹ := by
  obtain ⟨hi,_,_,hv⟩ := h.chart.inverse (hx.trans a.valid.size.outer)
  dsimp only
  rw [Matrix.det_transpose,← Matrix.transpose_nonsing_inv]
  exact ⟨isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_right_inverse hi),hv⟩

theorem tangent_eq (B : Links) (x : Source N T k → ℝ) :
    (Radii.tangentMap N T k B x)ᵀ =
      hardKernel N T k B * ((Radii.normalMap N T k B x)ᵀ)⁻¹ := by
  change ((Radii.normalMap N T k B x)⁻¹ * hardKernel N T k B)ᵀ = _
  rw [Matrix.transpose_mul,HardControl.kernel_symm,Matrix.transpose_nonsing_inv]

theorem tangent_rows (h : HardChart N T k B a.r a.g a.η a.C) (hx : ‖x‖ ≤ a.d) :
    ExpRows (finePos N T k) (finePos N T k) a.η (a.C*2) (Radii.tangentMap N T k B x)ᵀ := by
  rw [tangent_eq]
  exact h.kernelRows.mul (normal_inverse (a := a) h hx).2 a.positive.1.le zero_le_two

namespace HardControl
variable (H : HardControl a)

def tangentCost (η L : ℝ) :=
  a.C*(2*H.normalCost η L*2) + kernelCost η H.size a.C * 2

theorem tangent (h : Fields a z y R B V) (hx : ‖x‖ ≤ a.d) (hw : ‖w‖ ≤ a.d)
    (he : 0 ≤ η) (ht : η ≤ H.rate) (hl : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    let F := fineMap k z y hz hy
    Transfers (finePos N T k) (Flat.position z) R η (H.tangentCost η L) F.mat F.mat
      (Radii.tangentMap N T k B x)ᵀ (Radii.tangentMap M P k V w)ᵀ := by
  have hd := (H.normal h hx hw he ht hl hi).2
  have ha := normal_inverse (a := a) h.chart hx
  have hb := normal_inverse (a := a) h.chart' hw
  have hp := H.normal_nonneg η hl
  have ht' := ht.trans H.chart
  have hu := hb.2.plain a.positive.1.le
  have hv := hd.inverse ha.1 hb.1 ha.2 hu he ht' hp zero_le_two
  have hk := (h.matchBox.kernel_transfer hz hy h.left h.right (H.base h.regular)
    (H.base h.regular') h.chart h.chart' he (ht.trans H.unit) ht' H.cost).2
  dsimp only
  rw [tangent_eq,tangent_eq]
  exact hk.mul hv h.chart.kernelRows hu he ht' (by positivity) zero_le_two

theorem logarithm (h : Fields a z y R B V) (hx : ‖x‖ ≤ a.d) (hw : ‖w‖ ≤ a.d)
    (he : 0 ≤ η) (ht : η ≤ H.rate) (hl : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    let F := fineMap k z y hz hy
    Transfers (finePos N T k) (Flat.position z) R η (2*H.normalCost η L*2) F.mat F.mat
      (matrixLog (Radii.normalMap N T k B x)) (matrixLog (Radii.normalMap M P k V w)) := by
  letI := fineMetric N T k
  letI := fineMetric M P k
  have hu := h.chart.rect_log (hx.trans a.valid.size.outer)
  have hv := h.chart'.rect_log (hw.trans a.valid.size.outer)
  exact (H.normal h hx hw he ht hl hi).1.log hv hu.regular (θ := a.η)
    (fun t h => hu.inverse t h) he (ht.trans H.chart) (H.normal_nonneg η hl)

end HardControl
end KS.Tile.Box
