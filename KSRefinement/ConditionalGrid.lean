import KSRefinement.CommonEndpoint
import KSRefinement.TrialTransfer

/-!
# Conditional total variation in (18) and the discarded mass

Both maps are measured on the original probability spaces. Terminal
support is common, whereas all restrictions before that level can differ.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Real

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {ξ : Measure X} {ζ : Measure Z} [IsProbabilityMeasure ξ] [IsProbabilityMeasure ζ]
    {ρ : Measure Y} {G : Set X} {H : Set Z} {p : X → Y} {q : Z → Y}
    {u v : Y → ℝ} {δ η ε : ℝ}

theorem conditional_real (hg : ξ G ≠ 0) (hG : MeasurableSet G) (s : Set X) :
    ξ.real (s ∩ G) = (cond ξ G).real s * ξ.real G := by
  have ht := ENNReal.toReal_pos hg (measure_ne_top ξ G)
  rw [measureReal_def,measureReal_def,measureReal_def,cond_apply hG,Set.inter_comm G,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  field_simp

theorem Endpoint.comparison (hl : Endpoint ξ G p ρ u δ) (hr : Endpoint ζ H q ρ v η)
    (h : LogError ε u v) (he : 0 ≤ δ + ε + η)
    (hp : Measurable p) (hq : Measurable q) (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hg : ξ G ≠ 0) (hh : ζ H ≠ 0) :
    Comparison.tv ((cond ξ G).map p) ((cond ζ H).map q) ≤ 4 * (δ + ε + η) ∧
    Comparison.tv (ξ.map p) (ζ.map q) ≤ 4 * (δ + ε + η) + ξ.real Gᶜ + ζ.real Hᶜ := by
  let := cond_isProbabilityMeasure hg
  let := cond_isProbabilityMeasure hh
  let : IsProbabilityMeasure ((cond ξ G).map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ((cond ζ H).map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  obtain ⟨f,hf,h₁⟩ := hl hg
  obtain ⟨g,hg',h₂⟩ := hr hh
  have ht := two_trial_tv hf hg' h₁ h₂ h he
  have hc := Comparison.tv_le_regular hp hq hG hH
    (fun s _ => conditional_real hg hG s) (fun t _ => conditional_real hh hH t)
  exact ⟨ht,hc.trans (add_le_add (add_le_add ht le_rfl) le_rfl)⟩

end KS.Transport

namespace KS.Trial
open MeasureTheory Real Transport Block

variable {N T i : ℕ} [NeZero N] [NeZero T] {μ ρ ε : ℝ}

theorem weight_ratio (s : Set (States N T i)) {v w : Jets}
    (h : ∀ U : States N T i, |logDensity μ ρ i U v - logDensity μ ρ i U w| ≤ ε) :
    LogError ε (weight μ ρ i s v) (weight μ ρ i s w) := by
  refine ⟨1,one_pos,fun U => ?_,fun U => ?_⟩
  · by_cases hu : U ∈ s
    · rw [weight,weight,Set.indicator_of_mem hu,Set.indicator_of_mem hu,one_mul,← exp_add]
      exact exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp (h U)).2)
    simp [weight,hu]
  by_cases hu : U ∈ s
  · rw [weight,weight,Set.indicator_of_mem hu,Set.indicator_of_mem hu,one_mul,← exp_add]
    exact exp_le_exp.mpr (by linarith only [(abs_le.mp (h U)).1])
  simp [weight,hu]

end KS.Trial
