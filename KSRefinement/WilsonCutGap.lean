import KSRefinement.WilsonCutWindow

/-!
# Error at the transition from the early comparison to the late one
-/
noncomputable section
namespace KS.SpatialFlow.Local
attribute [local irreducible] cutTime
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N} {M m : ℕ} [NeZero M] {z : Data M} {Z : ℝ → Data M}
variable {δ E : ℝ}
variable {b : ℝ} {V : ℝ → Config N} {W : ℝ → Config M}

def startError (K δ : ℝ) := K^80 * δ^(17/100:ℝ)

namespace Restart
variable (h : Restart f z Y Z m K (cutTime K) δ)
include h

theorem mesh_rate : mesh M ≤ δ^(17/100:ℝ) := by
  have k := h.fine.data.scale
  rw [h.mesh_eq,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge h.pos (h.time.trans k.cut_short.unit) (by norm_num)

theorem mesh_start : mesh M ≤ startError K δ :=
  h.mesh_rate.trans (le_mul_of_one_le_left (Real.rpow_nonneg h.pos.le _)
    (one_le_pow₀ h.fine.data.scale.one))

theorem cut_gap (c : Controls K) (hm : FineEnough M K) :
    ‖coord (links (Z (cutTime K))) - coord (block M m (links (Y (cutTime K))))‖ ≤
      startError K δ := by
  have k := c.scale
  have ht : cutTime K ∈ Icc (cutTime K/2) (cutTime K) :=
    right_mem_Icc.mpr (half_le_self k.cut_pos.le)
  have hy := h.fine.chart (right_mem_Icc.mpr k.cut_pos.le)
  have hz := h.coarse.chart (right_mem_Icc.mpr k.cut_pos.le)
  have hb := hm.chart (h.fine.cut_value ht) (by decide)
  have hh := h.H10 (right_mem_Icc.mpr h.time)
  refine (c.geometry.start_gap h.aligned (hy.trans k.chart.unit) (h.fine.cut_slope ht)
    k.chart hb hz hh).trans ?_
  have hp := k.pos
  have hd := h.pos
  have ha := k.cut_power ht (r := -(1/5)) (by norm_num)
  have he := ((k.power 13).mul ha).add (k.base.mul (k.base.mul (k.power 64)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (he.raise (m := 80) (by decide)).le
    (show 0 ≤ δ^(17/100:ℝ) by positivity))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.mesh_rate (by positivity : 0 ≤ K*K^64)) hp.le)).trans_eq ?_
  ring

theorem cut_window (c : Controls K) (hm : FineEnough M K) (hb : b ≤ K)
    (hv : Evolves V ((N:ℝ)^2) 0) (hi : V (cutTime K) = links (Y (cutTime K)))
    (hc : ‖curv (V (cutTime K/2))‖ ≤ bend K)
    (hw : Evolves W ((M:ℝ)^2) 0) (hw' : W (cutTime K) = links (Z (cutTime K))) :
    Window W (fun u => block M m (V u)) (late K) (cutTime K) b := by
  apply h.fine.window c hm h.aligned hb hv hi hc hw
  rw [hw']
  exact c.scale.chart.inside (h.coarse.chart (right_mem_Icc.mpr c.scale.cut_pos.le))

end Restart
end KS.SpatialFlow.Local
