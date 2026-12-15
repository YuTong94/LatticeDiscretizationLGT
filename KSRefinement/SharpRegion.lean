import KSRefinement.FiberExpansion
import KSRefinement.FiberSplit
import KSRefinement.HardCoarea

/-!
# The sharp input cutoff on an exact fiber

The small-plaquette estimate for the kernel component holds on the
entire retained slice. It does not involve a critical point.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Axial Decay MeasureTheory Metric Set
open scoped Classical Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c ε ω : ℝ}
  {B : Bond N T → SU2} {y : Source N T k → ℝ}

def normalProject (k : ℕ) (B : Bond N T → SU2) :=
  flatProjection (baseMatrix N T k (coarseField B))

def sharpCost (k : ℕ) := coordCost * deviationCost k

theorem sharpCost_nonneg (k : ℕ) : 0 ≤ sharpCost k :=
  mul_nonneg coordCost_nonneg (deviationCost_pos k).le

theorem deviation_size (R : Radii k) (he : 0 < ε) (hb : 2*b ≤ ε^2)
    {z : Source N T k → ℝ} (hz : ‖z‖ < R.d)
    (heq : Binary.raw^[k] (background N T k (coarseField B) z) = coarseField B)
    (hu : linksAt (freeReference k B) z ∈ retainedFree N T k b) :
    ‖z‖ ≤ sharpCost k * ε := by
  let u := linksAt (freeReference k B) z
  have hf : Axial.Regular ε (freeField k u) := belongs he hb hu
  have hout : blockOutput k u = B := by
    funext i
    rw [blockOutput,show freeField k u = background N T k (coarseField B) z from planted_field k B z,heq,coarse_read]
  have hlog : linkLog (freeReference k B) u = z := R.valid.size.box.log_linksAt _ hz
  rw [← hlog]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (sharpCost_nonneg _) he.le)).mpr ?_
  rintro ⟨i,j⟩
  have hd := free_deviation u hf he.le i
  rw [hout] at hd
  rw [sharpCost,mul_assoc]
  have hl := (angle_le (u i * (freeReference k B i)⁻¹)).trans
    (mul_le_mul_of_nonneg_left hd coordCost_nonneg)
  exact (norm_le_pi_norm (Cube.angle (u i * (freeReference k B i)⁻¹)) j).trans hl

namespace Radii
variable (R : Radii k)

def selected (B : Bond N T → SU2) (b : ℝ) :=
  fiberSelection (freeReference k B) (baseMatrix N T k (coarseField B))
    (hard N T k (coarseField B)) R.r R.d (retainedFree N T k b)

def region (B : Bond N T → SU2) (b ω : ℝ) :=
  R.selected B b ∩ normalWindow (normalProject k B) ω

variable (hc : 2*c ≤ R.σ^2) (hB : B ∈ retainedOutput N T c)
include hc hB

theorem measurable_selected (b : ℝ) : MeasurableSet (R.selected B b) :=
  fiberSelection_measurable (R.valid.localChart hc hB).chart R.valid.size.outer _
    (open_free N T k b).measurableSet

theorem measurable_region (b ω : ℝ) : MeasurableSet (R.region B b ω) :=
  (R.measurable_selected hc hB b).inter (normalWindow_measurable _ _)

theorem selected_iff :
    y ∈ R.selected B b ↔
      let z := hardSolve N T k (coarseField B) R.r y
      ‖z‖ < R.d ∧ Binary.raw^[k] (background N T k (coarseField B) z) = coarseField B ∧
      hardKernel N T k (coarseField B) *ᵥ z = hardKernel N T k (coarseField B) *ᵥ y ∧
      linksAt (freeReference k B) z ∈ retainedFree N T k b := by
  have hh := R.valid.localChart hc hB
  have he := hh.zero_slice (s := ball 0 R.d) (D := 0) (b := univ) (y := y)
    (fun _ hz => (mem_ball_zero_iff.mp hz).le.trans R.valid.size.outer)
  simp only [mem_univ,true_and,mem_ball_zero_iff] at he
  dsimp only
  constructor
  · rintro ⟨ha,hf⟩
    rw [mem_preimage,fiberRead_eq _ _ ha] at hf
    obtain ⟨hz,ht,hk⟩ := he.mp ha
    exact ⟨hz,ht,hk,hf⟩
  rintro ⟨hz,ht,hk,hf⟩
  have hu : y ∈ fiberBox (baseMatrix N T k (coarseField B)) (hard N T k (coarseField B)) R.d :=
    he.mpr ⟨hz,ht,hk⟩
  exact ⟨hu,by rw [mem_preimage,fiberRead_eq _ _ hu]; exact hf⟩

theorem selected_size (he : 0 < ε) (hb : 2*b ≤ ε^2) (hy : y ∈ R.selected B b) :
    ‖hardSolve N T k (coarseField B) R.r y‖ ≤ sharpCost k * ε := by
  obtain ⟨hz,ht,_,hf⟩ := (R.selected_iff hc hB).mp hy
  exact deviation_size R he hb hz ht hf

theorem outer_bound (he : 0 < ε) (hb : 2*b ≤ ε^2) (hy : y ∈ R.region B b ω) :
    ‖y‖ ≤ R.C*(sharpCost k*ε) + ω := by
  have hh := R.valid.localChart hc hB
  obtain ⟨_,_,hk,_⟩ := (R.selected_iff hc hB).mp hy.1
  have hp : ‖normalProject k B *ᵥ y‖ ≤ ω := mem_closedBall_zero_iff.mp hy.2
  have hn := hh.kernelRows.norm hh.chart.decay.le hh.cost.le
    (hardSolve N T k (coarseField B) R.r y)
  rw [hk] at hn
  have heq : hardKernel N T k (coarseField B) *ᵥ y + normalProject k B *ᵥ y = y := by
    rw [hardKernel,hardSection,normal_projection,Matrix.sub_mulVec,Matrix.one_mulVec,
      normalProject,sub_add_cancel]
  exact (congrArg norm heq.symm).trans_le ((norm_add_le _ _).trans (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left (R.selected_size hc hB he hb hy.1) hh.cost.le)) hp))

end Radii
end KS.Flat
