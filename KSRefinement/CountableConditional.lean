import KSRefinement.ConditionalSupport

/-!
# Recovering conditional laws from open-event densities

Choose the determining events before removing the exceptional set.
The result can then be applied to any choice of the normalizing
factor and any finite measure realizing the event densities.
-/
noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Classical
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [TopologicalSpace Z] [SecondCountableTopology Z] [BorelSpace Z]

theorem open_system (Z : Type) [MeasurableSpace Z]
    [TopologicalSpace Z] [SecondCountableTopology Z] [BorelSpace Z] :
    ∃ C : Set (Set Z), C.Countable ∧ IsPiSystem C ∧
      ‹MeasurableSpace Z› = MeasurableSpace.generateFrom C ∧ ∀ E ∈ C, IsOpen E := by
  letI : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
  let f := fun F : Finset (countableBasis Z) => ⋂ U ∈ (F : Set (countableBasis Z)), (U : Set Z)
  refine ⟨range f,countable_range _,?_,?_,?_⟩
  · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ _
    exact ⟨A ∪ B,by simp only [f,Finset.coe_union,biInter_union]⟩
  · apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := Z),(isBasis_countableBasis Z).borel_eq_generateFrom]
      apply MeasurableSpace.generateFrom_mono
      intro E hE
      exact ⟨{⟨E,hE⟩},by simp only [f,Finset.coe_singleton,biInter_singleton]⟩
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,rfl⟩
    exact (isOpen_biInter_finset fun U (_ : U ∈ A) =>
      isOpen_of_mem_countableBasis U.property).measurableSet
  rintro _ ⟨A,rfl⟩
  exact isOpen_biInter_finset fun U _ => isOpen_of_mem_countableBasis U.property

variable [StandardBorelSpace X] [Nonempty X]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [SigmaFinite ν]
  {p : X → Y} {r : X → Z} {s : Set Y} {f : Set Z → Y → ℝ≥0∞}

def EventDensity (μ : Measure X) (ν : Measure Y) (p : X → Y) (r : X → Z)
    (s : Set Y) (f : Set Z → Y → ℝ≥0∞) :=
  ∀ E, IsOpen E → Measurable (f E) ∧
    ((μ.restrict (r ⁻¹' E)).map p).restrict s = ν.withDensity (f E)

namespace EventDensity
variable (h : EventDensity μ ν p r s f)
include h

omit [MeasurableSpace Z] [SecondCountableTopology Z] [BorelSpace Z] [StandardBorelSpace X]
  [Nonempty X] [IsFiniteMeasure μ] [SigmaFinite ν] in
theorem total : (μ.map p).restrict s = ν.withDensity (f univ) := by
  simpa only [preimage_univ,Measure.restrict_univ] using (h univ isOpen_univ).2

omit [SecondCountableTopology Z] in
theorem conditional (hp : Measurable p) (hr : Measurable r) (hs : MeasurableSet s)
    {E : Set Z} (he : IsOpen E) :
    ∀ᵐ y ∂ν, f E y = f univ y * (condDistrib id p μ y) (r ⁻¹' E) := by
  have hm := ProbabilityTheory.Kernel.measurable_coe (condDistrib id p μ) (hr he.measurableSet)
  have hu := (h univ isOpen_univ).1
  obtain ⟨hf,hf'⟩ := h E he
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf (hu.mul hm) fun A hA _ => ?_
  change _ = ∫⁻ x in A, (f univ * fun y => condDistrib id p μ y (r ⁻¹' E)) x ∂ν
  rw [← withDensity_apply _ hA,← hf',← setLIntegral_withDensity_eq_setLIntegral_mul ν hu hm hA,
    ← h.total,Measure.restrict_apply hA,Measure.restrict_restrict hA,
    Measure.restrict_map hp (hA.inter hs),lintegral_map hm hp,
    setLIntegral_preimage_condDistrib hp aemeasurable_id (hr he.measurableSet) (hA.inter hs),
    Measure.map_apply hp (hA.inter hs),Measure.restrict_apply (hp (hA.inter hs)),preimage_id]

theorem conditional_map (hp : Measurable p) (hr : Measurable r) (hs : MeasurableSet s) :
    ∀ᵐ y ∂(μ.map p).restrict s, ∀ (M : Measure Z) (a : ℝ≥0∞),
      (∀ E, IsOpen E → M E = a * f E y) → 0 < M.real univ →
      (condDistrib id p μ y).map r = cond M univ := by
  obtain ⟨C,hC,hπ,hh,hopen⟩ := open_system Z
  have hall : ∀ᵐ y ∂ν, ∀ E ∈ C, f E y = f univ y * (condDistrib id p μ y) (r ⁻¹' E) :=
    (ae_ball_iff hC).mpr fun E he => h.conditional hp hr hs (hopen E he)
  rw [h.total,ae_withDensity_iff (h univ isOpen_univ).1]
  filter_upwards [hall] with y hy
  intro _ M a hM hpos
  have h₀ := ENNReal.toReal_pos_iff.mp hpos
  have hu : (M univ)⁻¹ * M univ = 1 := ENNReal.inv_mul_cancel h₀.1.ne' h₀.2.ne
  apply ext_of_generate_finite C hh hπ
  · intro E he
    rw [Measure.map_apply hr (hopen E he).measurableSet,cond_apply MeasurableSet.univ,
      univ_inter,hM E (hopen E he),hy E he,← mul_assoc a,← hM univ isOpen_univ,← mul_assoc,
      hu,one_mul]
  rw [Measure.map_apply hr MeasurableSet.univ,preimage_univ,measure_univ,cond_apply MeasurableSet.univ,
    univ_inter,hu]

end EventDensity
end KS.Transport
