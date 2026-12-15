import KSRefinement.BoxGram

/-!
# The normal section and projection on overlapping boxes

The normal matrix uses the inverse Gram matrix on each torus. The
same estimate for the transpose will be used for the multiplier.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay Real Finset Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R η C D r g θ : ℝ} {B V : Links}

def sectionCost (η C D : ℝ) := C * (D * gramCostBound η C * D) + edgeCost η C * D

def kernelCost (η C D : ℝ) := D * edgeCost η C + sectionCost η C D * C

theorem sectionCost_pos (η : ℝ) (hc : 0 < C) (hd : 0 < D) : 0 < sectionCost η C D := by
  have hp := gramCostBound_pos η hc
  unfold sectionCost edgeCost
  positivity

theorem kernelCost_pos (η : ℝ) (hc : 0 < C) (hd : 0 < D) : 0 < kernelCost η C D := by
  have hp := sectionCost_pos η hc hd
  unfold kernelCost edgeCost
  positivity

theorem Agrees.section_transfer (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : BaseRows N T k C B) (hw : BaseRows M P k C V)
    (hu : HardChart N T k B r g θ D) (ht : HardChart M P k V r g θ D)
    (hη : 0 ≤ η) (hl : η ≤ 1) (hm : η ≤ θ) (hc : 0 < C) :
    let E := coarseMap z y hz hy
    let F := fineMap k z y hz hy
    let A := hardSection N T k B
    let H := hardSection M P k V
    Transfers (finePos N T k) (Flat.position z) R η (sectionCost η C D) F.mat E.mat A H ∧
    Transfers (coarsePos N T) (Flat.position z) R η (sectionCost η C D) E.mat F.mat Aᵀ Hᵀ := by
  have he := h.gram hz hy hb hv hx hw hη hl hc.le
  obtain ⟨ha,ha'⟩ := h.base hz hy hb hv hx hw hη hc.le
  have hi := he.inverse (hu.bound.gap.det_unit hu.gap) (ht.bound.gap.det_unit ht.gap)
    hu.bound.inverse (ht.bound.inverse.plain ht.chart.decay.le) hη hm
    (gramCostBound_pos η hc).le ht.cost.le
  have hp := hu.cost
  constructor
  · exact ha'.mul hi hx.2.2 (ht.bound.inverse.plain ht.chart.decay.le)
      hη hl (by have := gramCostBound_pos η hc; positivity) hp.le
  · dsimp only [hardSection,normal]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,gram_inv_symm,gram_inv_symm,
      Matrix.transpose_transpose,Matrix.transpose_transpose,sectionCost,
      show C * (D * gramCostBound η C * D) + edgeCost η C * D =
        D * edgeCost η C + D * gramCostBound η C * D * C by ring]
    exact hi.mul ha hu.bound.inverse (hw.2.1.plain zero_le_one) hη hm
      (by unfold edgeCost; positivity) hc.le

theorem Agrees.kernel_transfer (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : BaseRows N T k C B) (hw : BaseRows M P k C V)
    (hu : HardChart N T k B r g θ D) (ht : HardChart M P k V r g θ D)
    (hη : 0 ≤ η) (hl : η ≤ 1) (hm : η ≤ θ) (hc : 0 < C) :
    let F := fineMap k z y hz hy
    let A := flatProjection (baseMatrix N T k B)
    let H := flatProjection (baseMatrix M P k V)
    Transfers (finePos N T k) (Flat.position z) R η (kernelCost η C D) F.mat F.mat A H ∧
    Transfers (finePos N T k) (Flat.position z) R η (kernelCost η C D) F.mat F.mat
      (hardKernel N T k B) (hardKernel M P k V) := by
  have he := (h.section_transfer hz hy hb hv hx hw hu ht hη hl hm hc).1
  have ha := (h.base hz hy hb hv hx hw hη hc.le).1
  have hf := he.mul ha hu.bound.sectionRows (hw.2.1.plain zero_le_one)
    hη hm (by unfold edgeCost; positivity) hc.le
  constructor
  · dsimp only
    rw [← normal_projection,← normal_projection]
    exact hf
  · simpa only [zero_add] using (Transfers.one _ _ _ _ _).sub hf

end KS.Tile.Box
