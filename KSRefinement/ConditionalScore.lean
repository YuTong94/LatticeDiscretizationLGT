import KSRefinement.ConditionalSupport
import KSRefinement.Comparison

/-!
# Comparing probabilities after forgetting some variables

A measurable score on a sampled space need not be constant on
the fibers of the output map. It suffices to bound it for every
matching pair, outside one null set on the sampled space.
-/
noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure Y} {ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Y → ℝ} {g : Z → ℝ} {ε L : ℝ}

structure Score (f : Y → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ y, 0 ≤ f y
  bound : ∀ y, f y ≤ 1

namespace Score

theorem abs (h : Score f) (y : Y) : |f y| ≤ 1 := by
  rw [abs_of_nonneg (h.nonneg _)]
  exact h.bound _

theorem integrable (h : Score f) (μ : Measure Y) [IsFiniteMeasure μ] : Integrable f μ :=
  Comparison.integrable_unit μ h.meas h.abs

theorem expectation (h : Score f) (μ : Measure Y) [IsProbabilityMeasure μ]
    (hc : ∀ y, f y ≤ L) : (∫ y, f y ∂μ) ≤ L := by
  simpa using integral_mono (h.integrable μ) (integrable_const L) hc

theorem event {E : Set Y} (he : MeasurableSet E) : Score (E.indicator (fun _ => (1:ℝ))) := by
  refine ⟨measurable_const.indicator he,fun y => ?_,fun y => ?_⟩ <;>
    by_cases hy : y ∈ E <;> simp [indicator,hy]

theorem average (h : Score f) (κ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ] :
    Score (fun x => ∫ y, f y ∂κ x) :=
  ⟨h.meas.stronglyMeasurable.integral_kernel.measurable,
    fun _ => integral_nonneg h.nonneg,fun x => h.expectation (κ x) h.bound⟩

theorem image_compare {p : Y → X} {q : Z → X} (hp : Measurable p) (hq : Measurable q)
    (ht : Comparison.tv (μ.map p) (ν.map q) ≤ ε)
    {w : X → ℝ} (hw : Score w) (hg : Score g)
    (h : ∀ z, w (q z) ≤ g z + L) :
    (∫ x, w x ∂μ.map p) ≤ (∫ z, g z ∂ν) + L + 2*ε := by
  let := (Measure.isProbabilityMeasure_map_iff (μ := μ) hp.aemeasurable).2 inferInstance
  let := (Measure.isProbabilityMeasure_map_iff (μ := ν) hq.aemeasurable).2 inferInstance
  have he := (le_abs_self _).trans
    (Comparison.integral_le_two_tv (μ.map p) (ν.map q) hw.meas hw.abs)
  rw [integral_map hq.aemeasurable hw.meas.aestronglyMeasurable] at he
  have hs := integral_mono ((hw.integrable (ν.map q)).comp_measurable hq)
    ((hg.integrable ν).add (integrable_const L)) h
  simp only [Pi.add_apply,Function.comp_apply] at hs
  rw [integral_add (hg.integrable ν) (integrable_const L),integral_const] at hs
  simp only [probReal_univ,one_smul] at hs
  linarith only [he,hs,ht]

variable [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X] [T2Space X]

theorem fiber_compare {p : Y → X} {q : Z → X} (hp : Measurable p) (hq : Measurable q)
    (ht : Comparison.tv (μ.map p) (ν.map q) ≤ ε) (hf : Score f) (hg : Score g) (hl : 0 ≤ L)
    (h : ∀ᵐ y ∂μ, ∀ z, p y = q z → f y ≤ g z + L) :
    (∫ y, f y ∂μ) ≤ (∫ z, g z ∂ν) + L + 2*ε := by
  let good := fun y => ∀ z, p y = q z → f y ≤ g z + L
  obtain ⟨E,he,hE,h₀⟩ := exists_measurable_superset_of_null (μ := μ)
    (s := {y | ¬good y}) (ae_iff.mp h)
  let D := {a : X × Y | p a.2 = a.1} ∩ Prod.snd ⁻¹' Eᶜ
  have hd : MeasurableSet D :=
    (isClosed_diagonal.measurableSet.preimage
      ((hp.comp measurable_snd).prodMk measurable_fst)).inter (measurable_snd hE.compl)
  let φ := D.indicator (f ∘ Prod.snd)
  have hφ : Score φ := by
    refine ⟨(hf.meas.comp measurable_snd).indicator hd,fun a => ?_,fun a => ?_⟩
    · exact indicator_nonneg (fun x _ => hf.nonneg _) _
    by_cases ha : a ∈ D
    · unfold φ
      rw [indicator_of_mem ha]
      exact hf.bound _
    simp [φ,ha]
  let κ := condDistrib id p μ
  let w := fun x => ∫ y, φ (x,y) ∂κ x
  have hfib (x) : Score (fun y => φ (x,y)) :=
    ⟨hφ.meas.comp (measurable_const.prodMk measurable_id),
      fun y => hφ.nonneg _,fun y => hφ.bound _⟩
  have hw : Score w :=
    ⟨hφ.meas.stronglyMeasurable.integral_kernel_prod_right'.measurable,
      fun x => integral_nonneg (hfib x).nonneg,
      fun x => (hfib x).expectation (κ x) (hfib x).bound⟩
  have heq : (∫ x, w x ∂μ.map p) = ∫ y, f y ∂μ := by
    unfold w κ
    rw [← Measure.integral_compProd (hφ.integrable _),compProd_map_condDistrib hp.aemeasurable aemeasurable_id,
      integral_map (hp.prodMk measurable_id).aemeasurable hφ.meas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ y ∂μ, y ∉ E from measure_eq_zero_iff_ae_notMem.mp h₀] with y hy
    exact indicator_of_mem (show (p y,id y) ∈ D from ⟨rfl,hy⟩) _
  rw [← heq]
  apply image_compare hp hq ht hw hg
  intro z
  apply (hfib (q z)).expectation
  intro y
  by_cases hy : (q z,y) ∈ D
  · have hh : good y := by_contra fun hn => hy.2 (he hn)
    exact (indicator_of_mem hy _).trans_le (hh z hy.1)
  exact (indicator_of_notMem hy _).trans_le (add_nonneg (hg.nonneg _) hl)

end Score
end KS.Transport
