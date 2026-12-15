import KSRefinement.WilsonCutTime
import KSRefinement.WilsonLinkCurvature
import KSRefinement.WilsonSampleSide
import KSRefinement.WilsonTwoGrids

/-!
# Curvature, size and first differences from the early solution
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N} {M m : ℕ} [NeZero M] {z : Data M} {Z : ℝ → Data M}
variable {δ E : ℝ}

namespace Early
variable (h : Early f K (cutTime K) Y)
include h

theorem cut_value (ht : t ∈ Icc (cutTime K/2) (cutTime K)) :
    Power K 64 ‖Y t‖ := by
  have k := h.data.scale
  have hp := (k.power 2).mul (k.cut_power ht (r := -53/200) (by norm_num))
  exact (hp.below (norm_nonneg _) (h.value (k.cut_interval ht))).raise (by decide)

theorem cut_slope (ht : t ∈ Icc (cutTime K/2) (cutTime K)) :
    Slope (Y t) (K^64) := by
  have k := h.data.scale
  have hp := (k.power 2).mul (k.cut_power ht (r := -153/200) (by norm_num))
  exact (h.gradient (k.cut_interval ht)).mono (hp.raise (m := 64) (by decide)).le

theorem cut_links (j : Geometry K) (ht : t ∈ Icc (cutTime K/2) (cutTime K)) :
    ShortLinks (links (Y t)) (K^66) ∧ LinkSlope (links (Y t)) (K^66) := by
  have k := h.data.scale
  have he := ((k.constant 3).mul (h.cut_value ht)).raise (m := 66) (by decide)
  have hs := (k.base.mul (k.power 64)).raise (m := 66) (by decide)
  have hh := (h.chart (Ioc_subset_Icc_self (k.cut_interval ht))).trans k.chart.unit
  exact ⟨fun x i => ((links_short _ x i).trans
    (mul_le_mul_of_nonneg_left he.le (mesh_pos N).le)),fun x i l =>
    (j.link_slope hh (h.cut_slope ht) x i l).trans (mul_le_mul_of_nonneg_left hs.le
      (sq_nonneg _))⟩

theorem cut_curvature (j : Geometry K) :
    ‖curv (links (Y (cutTime K/2)))‖ ≤ bend K := by
  have k := h.data.scale
  obtain ⟨ha,hb⟩ := h.cut_links j (left_mem_Icc.mpr (half_le_self k.cut_pos.le))
  have a := k.power 66
  have hh := ((k.constant 2).mul a).add ((k.constant 2).mul (a.pow 2))
  exact (hb.curvature ha).trans (hh.raise (m := 140) (by decide)).le

end Early
end KS.SpatialFlow.Local
