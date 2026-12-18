import KSRefinement.WilsonCutMesh
import KSRefinement.WilsonWindowStability

/-!
# Production of the late comparison window

The curvature estimate is taken at half the restart time. A single
fixed gauge at restart then suffices for the entire fine reference.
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
variable {b : ℝ} {V : ℝ → Config N} {W : ℝ → Config M}

structure Controls (K : ℝ) : Prop where
  scale : Scale K
  geometry : Geometry K
  comparison : comparisonCost ≤ K
  large : Scale (late K)
  chart : Geometry (late K)

theorem controls_threshold : ∃ C, 1 ≤ C ∧ ∀ K, C ≤ K → Controls K := by
  obtain ⟨A,hA,ha⟩ := scale_threshold
  obtain ⟨B,_,hb⟩ := geometry_threshold
  refine ⟨max (max A B) comparisonCost,hA.trans ((le_max_left ..).trans (le_max_left ..)),
    fun K hK => ?_⟩
  have he := (le_max_left ..).trans hK
  have a := (le_max_left ..).trans he
  have b := (le_max_right ..).trans he
  have hl : K ≤ late K := (pow_one K).symm.trans_le
    (pow_le_pow_right₀ (ha K a).one (by decide))
  exact ⟨ha _ a,hb _ b,(le_max_right ..).trans hK,ha _ (a.trans hl),hb _ (b.trans hl)⟩

attribute [local irreducible] cutTime

theorem Early.late_regular (h : Early f K (cutTime K) Y) (c : Controls K)
    (hN : bend K ≤ (N:ℝ)^2) (hv : Evolves V ((N:ℝ)^2) 0)
    (hi : V (cutTime K) = links (Y (cutTime K)))
    (hc : ‖curv (V (cutTime K/2))‖ ≤ bend K) (ht : t ∈ Icc (cutTime K) b) :
    RegularLinks (V t) (bend K) (first K) (Local.second K)
      (spanSize (K^66) (first K) (b-cutTime K))
      (spanSlope (bend K) (first K) (Local.second K) (K^66) (K^66) (b-cutTime K)) := by
  have k := c.scale
  obtain ⟨ha,hb⟩ := h.cut_links c.geometry (right_mem_Icc.mpr (half_le_self k.cut_pos.le))
  rw [← hi] at ha hb
  exact (hv.after (half_pos k.cut_pos).le).regularity hN hc k.smoothing_short k.waiting ha hb ht

theorem Early.window (h : Early f K (cutTime K) Y) (c : Controls K)
    (hm : FineEnough M K) (hn : N = M*m) (hb : b ≤ K)
    (hv : Evolves V ((N:ℝ)^2) 0) (hi : V (cutTime K) = links (Y (cutTime K)))
    (hc : ‖curv (V (cutTime K/2))‖ ≤ bend K)
    (hw : Evolves W ((M:ℝ)^2) 0) (hw' : Inside (W (cutTime K))) :
    Window W (fun u => block M m (V u)) (late K) (cutTime K) b := by
  have k := c.scale
  have hv' := hv.after k.cut_pos.le
  have hr := fun t (ht : t ∈ Icc (cutTime K) b) =>
    h.late_regular c (hm.curvature hn) hv hi hc ht
  have hd : b-cutTime K ≤ K := (sub_le_self _ k.cut_pos.le).trans hb
  refine ⟨c.large,c.chart,hm.late_mesh,hw',hw.after k.cut_pos.le,?_,?_,?_,?_⟩
  · intro t ht x i
    obtain ⟨q,hq,hq'⟩ := (hv'.window_motion ht).consistency hn (hr t ht).curvature x i
    exact ⟨q,hq,hq'.trans (mul_le_mul_of_nonneg_left k.rate_power (sq_nonneg _))⟩
  · intro t ht
    have ha := k.size_power (sub_nonneg.mpr (ht.1.trans ht.2)) hd
    exact inside_of_short k.chart ((hr t ht).short_links.block hn) (hm.chart ha (by decide))
  · intro t ht
    have ha := k.size_power (sub_nonneg.mpr (ht.1.trans ht.2)) hd
    exact (c.geometry.coord_size ((hr t ht).short_links.block hn)).trans
      ((k.base.mul ha).raise (m := 6000) (by decide)).le
  · intro t ht
    have ha := k.slope_power (sub_nonneg.mpr (ht.1.trans ht.2)) hd
    exact (c.geometry.coord_slope ((hr t ht).first.block hn)).mono
      ((k.base.mul ha).raise (m := 6000) (by decide)).le

end KS.SpatialFlow.Local
