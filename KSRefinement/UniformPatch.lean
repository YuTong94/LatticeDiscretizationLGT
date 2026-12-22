import KSRefinement.BlockCoordinates

/-!
# Period-independent radii for the Haar formula

The edge deviation relative to the actual output and the displacement
of its reference relative to a nearby center have separate budgets.
-/
noncomputable section
namespace KS
open Cube Axial Wilson Grid Torus Set
open scoped Classical

theorem Cube.LinkBox.shrink {d e : ℝ} (h : LinkBox e) (hd : 0 < d) (he : d ≤ e) :
    LinkBox d :=
  ⟨hd,fun x hx => h.inverse x (hx.trans_le he),
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans_lt h.small,
    fun x hx => h.lower x (hx.trans_le he),fun x hx => h.upper x (hx.trans_le he)⟩

namespace Flat

structure PatchSize (k : ℕ) (r d a σ : ℝ) : Prop where
  box : LinkBox d
  outer : d ≤ r
  curvature : 0 < σ
  inside : σ ≤ d
  reach : 0 < a
  edge : a+a < Chart.width/4
  angle : coordCost * (a+a) < d/4
  dev : deviationCost k * σ ≤ a
  exact : 16^k * (3*d+8*σ) < Chart.width/4

theorem patch_size (k : ℕ) {r : ℝ} (hr : 0 < r) : ∃ d a σ, PatchSize k r d a σ := by
  obtain ⟨v,hv⟩ := link_box
  have hp := hv.pos
  have hw := Chart.width_pos
  have hc := coordCost_nonneg
  have hD := deviationCost_pos k
  let d := min (min r v) (Chart.width / (88 * 16^k))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * (88 * 16^k) ≤ Chart.width :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let a := min (Chart.width/16) (d/(16*(1+coordCost)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a * (16*(1+coordCost)) ≤ d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ha'' : a ≤ Chart.width/16 := min_le_left ..
  let σ := min d (a/deviationCost k)
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ ≤ d := min_le_left ..
  refine ⟨d,a,σ,hv.shrink hd ((min_le_left ..).trans (min_le_right ..)),
    (min_le_left ..).trans (min_le_left ..),hs,hs',ha,?_,?_,?_,?_⟩
  · linarith only [hw,ha'']
  · linarith only [ha,ha',hd]
  · rw [mul_comm]
    exact (le_div_iff₀ hD).mp (min_le_right ..)
  have hl := mul_le_mul_of_nonneg_left hs' (by positivity : (0:ℝ) ≤ 16^k)
  linarith only [hl,hd',hw]

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {d r a σ : ℝ} {B : Bond N T → SU2} {H : Set (Fine N T k → SU2)}

def refPatch (k : ℕ) (B : Bond N T → SU2) (d a : ℝ) :=
  arrayPatch d B ∩ ⋂ i : Fine N T k,
    {B' | gap (freeReference k B' i * (freeReference k B i)⁻¹) < a}

theorem refPatch_open (k : ℕ) (B : Bond N T → SU2) (d a : ℝ) :
    IsOpen (refPatch k B d a) := by
  refine (arrayPatch_open d B).inter (isOpen_iInter_of_finite fun i => ?_)
  exact isOpen_lt (continuous_gap.comp
    (((continuous_apply i).comp (reference_cont k N T)).mul continuous_const)) continuous_const

namespace PatchSize
variable (h : PatchSize k r d a σ)
include h

omit [NeZero N] [NeZero T] in
theorem ref_mem (B : Bond N T → SU2) : B ∈ refPatch k B d a := by
  refine ⟨h.box.self_mem B,mem_iInter.mpr fun i => ?_⟩
  simpa using h.reach

theorem bound {u : Fine N T k → SU2} (hu : Axial.Regular σ (freeField k u))
    (hb : blockOutput k u ∈ refPatch k B d a) (i : Fine N T k) :
    gap (u i * (freeReference k B i)⁻¹) < a+a := by
  have he : gap (freeReference k (blockOutput k u) i * (freeReference k B i)⁻¹) < a :=
    mem_iInter.mp hb.2 i
  have hx := (gap_mul _ _).trans_lt
    (add_lt_add_of_le_of_lt ((free_deviation u hu h.curvature.le i).trans h.dev) he)
  rwa [← mul_assoc,inv_mul_cancel_right] at hx

theorem reach_inner {u : Fine N T k → SU2} (hu : Axial.Regular σ (freeField k u))
    (hb : blockOutput k u ∈ refPatch k B d a) :
    u ∈ arrayPatch d (freeReference k B) ∧ ‖linkLog (freeReference k B) u‖ ≤ d/4 := by
  have he (i : Fine N T k) :
      ‖Cube.angle (u i * (freeReference k B i)⁻¹)‖ < d/4 :=
    (angle_le _).trans_lt
      ((mul_le_mul_of_nonneg_left (h.bound hu hb i).le coordCost_nonneg).trans_lt h.angle)
  refine ⟨fun i _ => ⟨(h.bound hu hb i).trans h.edge,
    (he i).trans (by linarith only [h.box.pos])⟩,?_⟩
  apply le_of_lt
  rw [colors_norm_lt (by linarith only [h.box.pos] : 0 < d/4)]
  intro i
  unfold colors linkLog
  exact he i

theorem patch (hb : Axial.Regular σ (coarseField B))
    (hu : ∀ u ∈ H, Axial.Regular σ (freeField k u)) :
    RegularPatch (blockOutput k) (freeReference k B) B H (refPatch k B d a)
      (hard N T k (coarseField B)) d d :=
  ⟨h.box,h.box,block_measurable _ _ _,refPatch_open _ _ _ _,h.ref_mem B,
    inter_subset_left,fun u he => h.reach_inner (hu u he),fun x _ => block_log k B x,
    block_write B hb h.curvature.le h.box.pos h.exact⟩

end PatchSize
end Flat
end KS
