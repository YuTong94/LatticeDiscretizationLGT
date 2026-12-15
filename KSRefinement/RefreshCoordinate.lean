import KSRefinement.ConditionalScore
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Replacing a single coordinate in a product of probability spaces

The spaces may differ between levels. Resampling any one coordinate
preserves the whole product distribution.
-/
noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal Classical
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype I] [∀ i, MeasurableSpace (X i)] in
theorem replace_event (i : I) (s : ∀ j, Set (X j)) :
    (fun p : (∀ j, X j) × X i => update p.1 i p.2) ⁻¹' (Set.pi univ s) =
      (Set.pi univ (update s i univ)) ×ˢ s i := by
  ext ⟨x,y⟩
  simp only [mem_preimage,mem_pi,mem_univ,forall_true_left,mem_prod]
  constructor
  · intro h
    refine ⟨fun j => ?_,by simpa using h i⟩
    by_cases hj : j = i
    · subst j
      simp
    simpa only [update_of_ne hj] using h j
  rintro ⟨h,h'⟩ j
  by_cases hj : j = i
  · subst j
    simpa
  simpa only [update_of_ne hj] using h j

theorem replace_preserving (i : I) :
    MeasurePreserving (fun p : (∀ j, X j) × X i => update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update',(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs),replace_event,
    Measure.prod_prod,Measure.pi_pi]
  let K := Finset.univ.erase i
  have he (v : ∀ j, Set (X j)) :
      (∏ j, μ j (v j)) = (∏ j ∈ K, μ j (v j)) * μ i (v i) :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  rw [he (update s i univ),he s,update_self,measure_univ,mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.mem_erase.mp hj).1]

def refresh (i : I) (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :=
  ∫ y, f (update x i y) ∂μ i

variable {μ} {f : (∀ j, X j) → ℝ}

omit [Fintype I] in
theorem Score.refresh (h : Score f) (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : I) : Score (Transport.refresh μ i f) := by
  have hm := h.meas.comp (measurable_update' (a := i))
  have hs (x : ∀ j, X j) : Score (f ∘ update x i) :=
    ⟨h.meas.comp (measurable_update x),fun _ => h.nonneg _,fun _ => h.bound _⟩
  exact ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,
    fun _ => integral_nonneg fun _ => h.nonneg _,fun x => (hs x).expectation (μ i) (hs x).bound⟩

theorem Score.refresh_integral (h : Score f) (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : I) :
    (∫ x, Transport.refresh μ i f x ∂Measure.pi μ) = ∫ x, f x ∂Measure.pi μ := by
  have hh := replace_preserving μ i
  have hi := Comparison.integrable_unit ((Measure.pi μ).prod (μ i)) (h.meas.comp hh.measurable)
    (fun _ => h.abs _)
  have he := integral_map (μ := (Measure.pi μ).prod (μ i)) hh.measurable.aemeasurable h.meas.aestronglyMeasurable
  rw [hh.map_eq] at he
  exact (integral_prod _ hi).symm.trans he.symm

end KS.Transport
