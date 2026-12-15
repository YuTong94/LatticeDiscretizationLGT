import KSRefinement.BoxDerivative

/-!
# Cross-period transfer of the hard-coordinate Jacobian

The normal map is the sum of the constant kernel projection and the
normal section composed with the current derivative. This formula also
provides the transpose transfer, with the factors in reversed order.
-/
noncomputable section
namespace KS
open scoped Classical Matrix

namespace Decay
open Matrix

variable {I I' J J' Z W : Type} [Fintype I'] [Fintype J] [Fintype J']
  [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {q : J → Z} {q' : J' → W} {z : Z} {y : W} {R η C D : ℝ}

theorem Transfers.change_left {P : Matrix I I' ℝ} {e : BoxMap q q' z y R}
    {A H : Matrix I J ℝ} {B : Matrix I' J' ℝ}
    (h : Transfers p z R η C P e.mat H B) (hd : InteriorRows p z R η D (A-H)) :
    Transfers p z R η (D+C) P e.mat A B := by
  have he : defect P e.mat A B = (A-H)*e.mat + defect P e.mat H B := by
    rw [defect,defect,Matrix.sub_mul,sub_add_sub_cancel]
  rw [Transfers,he]
  have hh := (hd.right e.sum_row zero_le_one).add h
  rwa [mul_one] at hh

end Decay

namespace Tile.Box
open Flat Cover Grid Axial ShellChart Decay Real Trial Block Smooth Finset Metric
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P] {a : Radii k}
  {B V : Links} {R L η : ℝ} {x : Source N T k → ℝ} {w : Source M P k → ℝ}
  {z : Point N T} {y : Point M P} {hz : Fits N T R} {hy : Fits M P R}

structure Fields (a : Radii k) (z : Point N T) (y : Point M P) (R : ℝ) (B V : Links) : Prop where
  left : Repeats N T B
  right : Repeats M P V
  matchBox : Agrees z y R B V
  regular : Axial.Regular a.σ B
  regular' : Axial.Regular a.σ V
  chart : HardChart N T k B a.r a.g a.η a.C
  chart' : HardChart M P k V a.r a.g a.η a.C

namespace HardControl

variable (H : HardControl a)

def changeCost (η L : ℝ) := H.slope*L + edgeCost η H.size
def normalCost (η L : ℝ) :=
  a.C*H.changeCost η L + sectionCost η H.size a.C * H.size + kernelCost η H.size a.C

theorem change_nonneg (η : ℝ) (hl : 0 ≤ L) : 0 ≤ H.changeCost η L := by
  have := H.nonneg
  have := H.cost
  unfold changeCost edgeCost
  positivity

theorem normal_nonneg (η : ℝ) (hl : 0 ≤ L) : 0 ≤ H.normalCost η L := by
  have hd := a.positive.2.1
  have hc := H.cost
  have := H.change_nonneg η hl
  have := sectionCost_pos η hc hd
  have := kernelCost_pos η hc hd
  unfold normalCost
  positivity

theorem derivative (h : Fields a z y R B V) (hx : ‖x‖ ≤ a.d) (hw : ‖w‖ ≤ a.d)
    (he : 0 ≤ η) (ht : η ≤ H.rate) (hl : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    let E := coarseMap z y hz hy
    let F := fineMap k z y hz hy
    let A := hardMatrix N T k B x
    let D := hardMatrix M P k V w
    Transfers (coarsePos N T) (Flat.position z) R η (H.changeCost η L) E.mat F.mat A D ∧
    Transfers (finePos N T k) (Flat.position z) R η (H.changeCost η L) F.mat E.mat Aᵀ Dᵀ := by
  let F := fineMap k z y hz hy
  have hu := (F.mul_norm w).trans hw
  have ha := H.rows _ _ B h.regular _ hu
  have hb := H.rows _ _ V h.regular' w hw
  obtain ⟨h₁,h₂⟩ := h.matchBox.transfer hz hy (matches_copy hz hy w) h.left h.right
    ha.1 hb.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2 he H.cost.le
  obtain ⟨h₃,h₄⟩ := H.change N T _ h.regular x _ hx hu _ _ he ht hl hi
  rw [Matrix.transpose_sub] at h₄
  exact ⟨h₁.change_left h₃,h₂.change_left h₄⟩

theorem normal_eq (B : Links) (x : Source N T k → ℝ) :
    Radii.normalMap N T k B x =
      hardSection N T k B * hardMatrix N T k B x + hardKernel N T k B := by
  rw [Radii.normalMap,liftMatrix,Matrix.mul_sub,hardKernel,← add_sub_assoc,← add_sub_assoc,add_comm 1]
  rfl

theorem kernel_symm (B : Links) :
    (hardKernel N T k B)ᵀ = hardKernel N T k B := by
  rw [hardKernel,hardSection,normal_projection,Matrix.transpose_sub,Matrix.transpose_one,
    projection_symm]

theorem normal (h : Fields a z y R B V) (hx : ‖x‖ ≤ a.d) (hw : ‖w‖ ≤ a.d)
    (he : 0 ≤ η) (ht : η ≤ H.rate) (hl : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    let F := fineMap k z y hz hy
    let A := Radii.normalMap N T k B x
    let D := Radii.normalMap M P k V w
    Transfers (finePos N T k) (Flat.position z) R η (H.normalCost η L) F.mat F.mat A D ∧
    Transfers (finePos N T k) (Flat.position z) R η (H.normalCost η L) F.mat F.mat Aᵀ Dᵀ := by
  have ht' := ht.trans H.chart
  have h₁ := ht.trans H.unit
  have ha := H.rows _ _ B h.regular x hx
  have hb := H.rows _ _ V h.regular' w hw
  have hs := h.matchBox.section_transfer hz hy h.left h.right (H.base h.regular)
    (H.base h.regular') h.chart h.chart' he h₁ ht' H.cost
  have hk := (h.matchBox.kernel_transfer hz hy h.left h.right (H.base h.regular)
    (H.base h.regular') h.chart h.chart' he h₁ ht' H.cost).2
  have hd := H.derivative h hx hw he ht hl hi
  have hg := a.positive.1.le
  have hC := a.positive.2.1
  dsimp only
  rw [normal_eq,normal_eq,Matrix.transpose_add,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_mul,kernel_symm,kernel_symm]
  constructor
  · exact (hs.1.mul hd.1 h.chart.bound.sectionRows (hb.2.1.plain zero_le_one) he ht'
      (H.change_nonneg η hl) H.cost.le).add hk
  have hu := (hd.2.mul hs.2 ha.2.2 (h.chart'.bound.sectionColumns.plain hg)
    he h₁ (sectionCost_pos η H.cost hC).le hC.le).add hk
  rw [normalCost,show a.C*H.changeCost η L + sectionCost η H.size a.C * H.size =
    H.size*sectionCost η H.size a.C + H.changeCost η L*a.C by ring]
  exact hu

end HardControl
end Tile.Box
end KS
