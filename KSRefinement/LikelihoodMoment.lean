import KSRefinement.TrialPartition

/-!
# Transporting a nonnegative moment before discarding any bad histories

The likelihood ratio is used only when the history has positive mass.
The submeasure bound is independent of that mass.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Real

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ε : ℝ}
    {μ ν ρ : Measure Y} {f g : Y → ℝ}

theorem LogError.domination [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : LogError ε f g) (hf : Comparison.NormalizedDensity μ ρ f)
    (hg : Comparison.NormalizedDensity ν ρ g) :
    μ ≤ ENNReal.ofReal (exp (2*ε)) • ν := by
  obtain ⟨c,hc,h⟩ := h
  refine Measure.le_iff.mpr fun s hs => ?_
  have he := Comparison.normalized_event_le hf (rescale_density hg hc) (exp_pos ε).le
    (ae_of_all _ h.upper) (ae_of_all _ h.lower) hs
  rw [← exp_add,← two_mul] at he
  have h' := ENNReal.ofReal_le_ofReal he
  rwa [measureReal_def,measureReal_def,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'

theorem restrict_le_cond (ξ : Measure X) [IsProbabilityMeasure ξ] (G : Set X) :
    ξ.restrict G ≤ cond ξ G := by
  refine Measure.le_iff'.mpr fun s => ?_
  rw [ProbabilityTheory.cond,Measure.smul_apply,smul_eq_mul]
  exact le_mul_of_one_le_left (zero_le _) (ENNReal.one_le_inv.mpr prob_le_one)

def Endpoint (ξ : Measure X) (G : Set X) (p : X → Y) (ρ : Measure Y) (g : Y → ℝ) (ε : ℝ) :=
  ξ G ≠ 0 → ∃ f : Y → ℝ, Comparison.NormalizedDensity ((cond ξ G).map p) ρ f ∧ LogError ε f g

variable {ξ : Measure X} [IsProbabilityMeasure ξ] {G : Set X} {p : X → Y}

theorem Endpoint.domination [IsProbabilityMeasure ν] (h : Endpoint ξ G p ρ g ε)
    (hp : Measurable p) (hg : Comparison.NormalizedDensity ν ρ g) :
    (ξ.restrict G).map p ≤ ENNReal.ofReal (exp (2*ε)) • ν := by
  by_cases hz : ξ G = 0
  · rw [Measure.restrict_eq_zero.mpr hz,Measure.map_zero]
    exact bot_le
  letI := cond_isProbabilityMeasure hz
  obtain ⟨f,hf,h⟩ := h hz
  exact (Measure.map_mono (restrict_le_cond ξ G) hp).trans (h.domination hf hg)

theorem Endpoint.moment [IsProbabilityMeasure ν] (h : Endpoint ξ G p ρ g ε)
    (hp : Measurable p) (hg : Comparison.NormalizedDensity ν ρ g)
    {F : Y → ℝ} (hn : ∀ y, 0 ≤ F y) (hm : Measurable F) (hi : Integrable F ν)
    {D : ℝ} (hb : (∫ y, F y ∂ν) ≤ exp D) :
    (∫ x in G, F (p x) ∂ξ) ≤ exp (2*ε+D) := by
  rw [← integral_map hp.aemeasurable hm.aestronglyMeasurable]
  refine (integral_mono_measure (h.domination hp hg) (ae_of_all _ hn)
    (hi.smul_measure ENNReal.ofReal_ne_top)).trans ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,exp_add]
  exact mul_le_mul_of_nonneg_left hb (exp_pos _).le

end KS.Transport
