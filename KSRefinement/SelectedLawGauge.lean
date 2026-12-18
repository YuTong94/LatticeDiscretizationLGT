import KSRefinement.SelectedDensityGauge

/-!
# Exact gauge transport of the sharp trial fiber law

This pointwise identity can be used after picking the frame for a
given coarse field. No exceptional set depends on the chosen frame.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Wilson MeasureTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}
  {b c ε t : ℝ}
local notation "Φ" => sourceSpin N T k g
open ProbabilityTheory Set

def inserted (N T k : ℕ) : (Fine N T k → SU2) → SpaceTime (N*2^k) (T*2^k) :=
  insertFree

def carried (N T k : ℕ) (g : Frame) :=
  spacetimeGauge (extendFrame N T k g) ∘ inserted N T k

theorem inserted_measurable : Measurable (inserted N T k) :=
  (cont_insertFree _ _ _).measurable

theorem carried_measurable : Measurable (carried N T k g) :=
  (Reconstruction.continuous_frames.comp
    (continuous_const.prodMk (cont_insertFree _ _ _))).measurable

variable (Q) in
theorem free_event (hc : 2*c ≤ Q.R.σ^2) (hu : U ∈ Trial.support _ _ c)
    (b t : ℝ) (m : ℕ) {X : Type} [MeasurableSpace X] {r : (Fine N T k → SU2) → X}
    (hr : Measurable r) {E : Set X} (hE : MeasurableSet E) :
    ((Q.freeLaw m U b t).map r) E = ∫⁻ x,
      ((r ∘ Q.R.readout (readB U)) ⁻¹' E).indicator (Q.sharpDensity m U b t) x := by
  have hh := (Q.R.valid.localChart hc (readB_mem hu)).chart
  have hf : Measurable (Q.R.readout (readB U)) :=
    fiberRead_measurable hh Q.R.valid.size.outer _
  rw [freeLaw,Radii.freeLaw,readLaw,Measure.map_map hr hf,Measure.map_apply (hr.comp hf) hE,
    withDensity_apply _ ((hr.comp hf) hE),lintegral_indicator ((hr.comp hf) hE)]
  rfl

namespace GaugePair
variable (h : Q.GaugePair m U W g b c ε)
include h

theorem free_map (t : ℝ) :
    (Q.freeLaw m W b t).map (inserted N T k) =
      (Q.freeLaw m U b t).map (carried N T k g) := by
  ext1 E hE
  rw [Q.free_event h.coarse h.target _ _ _ inserted_measurable hE,
    Q.free_event h.coarse h.source _ _ _ carried_measurable hE,(Φ).lintegral_op]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Q.R.selected (readB U) b
  · simp only [mem_preimage,indicator,Function.comp_apply,inserted,carried,h.read hx,h.density]
  have hz : Q.sharpDensity m U b t x = 0 := Q.R.density_zero hx
  simp only [indicator,h.density,hz,ite_self]

theorem total (t : ℝ) : Q.freeLaw m W b t univ = Q.freeLaw m U b t univ := by
  have he := congrArg (fun M => M univ) (h.free_map t)
  simpa only [Measure.map_apply inserted_measurable MeasurableSet.univ,
    Measure.map_apply carried_measurable MeasurableSet.univ,preimage_univ] using he

theorem normalized (t : ℝ) :
    (cond (Q.freeLaw m W b t) univ).map (inserted N T k) =
      (cond (Q.freeLaw m U b t) univ).map (carried N T k g) := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.restrict_univ,Measure.restrict_univ,
    Measure.map_smul _ inserted_measurable.aemeasurable,
    Measure.map_smul _ carried_measurable.aemeasurable,h.total,h.free_map]

end GaugePair
end KS.Tile.ShellChart
