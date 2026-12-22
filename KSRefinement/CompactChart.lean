import KSRefinement.HardCoarea

/-!
# Continuous extension of a test through the inverse chart

A cutoff inside the coordinate ball keeps the support away from
its boundary. The extension by zero is continuous on the whole
rectified space and bounded by one finite constant.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Filter Topology Set Metric
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {z : X → ℝ} {r η d : ℝ} {V : (X → ℝ) → ℝ}

def rectExtend (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (r d : ℝ) (V : (X → ℝ) → ℝ) :=
  (rectify L R f '' ball 0 d).indicator (V ∘ unrectify L R f r)

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem rect_open (hd : d ≤ r) : IsOpen (rectify L R f '' ball 0 d) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have he := (mem_ball_zero_iff.mp hx).le.trans hd
  have hh := (h.smooth_forward he 1).hasStrictFDerivAt
    (rectify_derivative L R (h.diff he)) (by simp)
  have hr := hh.map_nhds_eq_of_surj
  have hu : Function.Surjective (rectLinear L R f x) := by
    intro v
    refine ⟨(1 + liftMatrix L R f x)⁻¹ *ᵥ v,?_⟩
    change (1 + liftMatrix L R f x) *ᵥ _ = v
    rw [Matrix.mulVec_mulVec,(h.inverse he).1,Matrix.one_mulVec]
  rw [← hr (LinearMap.range_eq_top.mpr hu)]
  exact image_mem_map (isOpen_ball.mem_nhds hx)

theorem compact_image (hd : d ≤ r) :
    IsCompact (rectify L R f '' closedBall 0 d) :=
  (isCompact_closedBall _ _).image_of_continuousOn fun _ hx =>
    (h.smooth_forward ((mem_closedBall_zero_iff.mp hx).trans hd) 0).continuousAt.continuousWithinAt

theorem extend_zero (hd : d ≤ r) (hv : ∀ x, d/2 ≤ ‖x‖ → V x = 0)
    (hz : z ∉ rectify L R f '' closedBall 0 (d/2)) : rectExtend L R f r d V z = 0 := by
  rw [rectExtend]
  by_cases he : z ∈ rectify L R f '' ball 0 d
  · rw [indicator_of_mem he]
    obtain ⟨x,hx,rfl⟩ := he
    rw [Function.comp_apply,h.undo ((mem_ball_zero_iff.mp hx).le.trans hd)]
    exact hv x (le_of_not_gt fun hx' => hz ⟨x,mem_closedBall_zero_iff.mpr hx'.le,rfl⟩)
  rw [indicator_of_notMem he]

theorem extend_continuous (hp : 0 < d) (hd : d ≤ r)
    (hc : ContinuousOn V (ball 0 d)) (hv : ∀ x, d/2 ≤ ‖x‖ → V x = 0) :
    Continuous (rectExtend L R f r d V) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases he : u ∈ rectify L R f '' ball 0 d
  · have hn := (h.rect_open hd).mem_nhds he
    obtain ⟨x,hx,rfl⟩ := he
    have hl := (mem_ball_zero_iff.mp hx).trans_le hd
    have ht := (h.smooth_inverse hl).1.continuousAt
    have hV : ContinuousAt V (unrectify L R f r (rectify L R f x)) := by
      rw [h.undo hl.le]
      exact (hc _ hx).continuousAt (isOpen_ball.mem_nhds hx)
    apply (hV.comp ht).congr
    filter_upwards [hn] with v hmem
    exact (indicator_of_mem hmem _).symm
  have hm := h.compact_image ((half_le_self hp.le).trans hd)
  have ho : u ∈ (rectify L R f '' closedBall 0 (d/2))ᶜ :=
    fun h' => he (image_mono (closedBall_subset_ball (half_lt_self hp)) h')
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [hm.isClosed.isOpen_compl.mem_nhds ho] with v hmem
  exact (h.extend_zero hd hv hmem).symm

theorem extend_bound (hp : 0 < d) (hd : d ≤ r)
    (hc : ContinuousOn V (ball 0 d)) (hv : ∀ x, d/2 ≤ ‖x‖ → V x = 0) :
    ∃ M : ℝ, ∀ z, ‖rectExtend L R f r d V z‖ ≤ M := by
  obtain ⟨M,hm⟩ := (h.compact_image ((half_le_self hp.le).trans hd)).exists_bound_of_continuousOn
    (h.extend_continuous hp hd hc hv).continuousOn
  refine ⟨max 0 M,fun z => ?_⟩
  by_cases hz : z ∈ rectify L R f '' closedBall 0 (d/2)
  · exact (hm z hz).trans (le_max_right ..)
  rw [h.extend_zero hd hv hz,norm_zero]
  exact le_max_left ..

end LevelChart
end KS.Decay
