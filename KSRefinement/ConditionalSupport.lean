import KSRefinement.BackwardKernel

/-!
# Sampling back into the correct fiber

A change of the coarse marginal absolutely continuous with respect to
the trial pushforward leaves the conditional kernel on its fiber.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {ε : ℝ}

theorem Dom.ac (h : Dom ε μ ν) : μ ≪ ν := by
  refine (Measure.absolutelyContinuous_of_le h).trans ?_
  intro s hs
  rw [Measure.smul_apply,hs,smul_zero]

variable [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure ν] {p : X → Y}

theorem kernel_fiber (ν : Measure X) [IsFiniteMeasure ν] (hp : Measurable p)
    {s : Set Y} (hs : MeasurableSet s) :
    (fun y => condDistrib id p ν y (p ⁻¹' s)) =ᵐ[ν.map p] s.indicator 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (ProbabilityTheory.Kernel.measurable_coe _ (hp hs)) (measurable_one.indicator hs)
    (fun t ht _ => ?_)
  rw [lintegral_indicator_one hs,Measure.restrict_map hp ht,Measure.map_apply hp hs,
    lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ (hp hs)) hp,
    setLIntegral_preimage_condDistrib hp aemeasurable_id (hp hs) ht,Set.preimage_id,
    Measure.restrict_apply (hp hs),Set.inter_comm]

theorem kernel_map {ζ : Measure Y} (hp : Measurable p) (h : ζ ≪ ν.map p) :
    (condDistrib id p ν ∘ₘ ζ).map p = ζ := by
  ext s hs
  rw [Measure.map_apply hp hs,Measure.bind_apply (hp hs) (condDistrib id p ν).aemeasurable,
    lintegral_congr_ae (h.ae_eq (kernel_fiber ν hp hs)),lintegral_indicator_one hs]

end KS.Transport
