import KSRefinement.RatioDensity
import KSRefinement.RegularEndpoint

/-!
# The actual stopped pushforward and the unnormalized trial measure
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Real

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {G : Set X} {p : X → Y} {ν ρ ζ : Measure Y} {f g : Y → ℝ} {ε : ℝ}

theorem Density.conditioned [IsFiniteMeasure μ] (h : Density ((μ.restrict G).map p) ρ f)
    (hp : Measurable p) (hs : MeasurableSet G) (hg : μ G ≠ 0) :
    Comparison.NormalizedDensity ((cond μ G).map p) ρ f := by
  have he : μ.real G = ∫ y, f y ∂ρ := by
    rw [← h.total,measureReal_def,measureReal_def,Measure.map_apply hp MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ]
  have ht := ENNReal.toReal_pos hg (measure_ne_top μ G)
  refine ⟨ae_of_all _ h.nonneg,h.integrable,he ▸ ht,fun s h' => ?_⟩
  rw [← he,← h.event s h',measureReal_def,measureReal_def,measureReal_def,
    Measure.map_apply hp h',Measure.map_apply hp h',Measure.restrict_apply (hp h'),
    cond_apply hs,Set.inter_comm G,ENNReal.toReal_mul,ENNReal.toReal_inv]
  field_simp

theorem Ratio.endpoint [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : Ratio ε ((μ.restrict G).map p) ν) (he : 0 ≤ ε) (hg : Density ν ρ g)
    (hp : Measurable p) (hs : MeasurableSet G) : Endpoint μ G p ρ g ε := by
  obtain ⟨u,hu,h'⟩ := h.density he hg
  exact fun hn => ⟨u,hu.conditioned hp hs hn,h'⟩

theorem Density.comparison (h : Density ν ρ f) (k : Density ζ ρ g) (he : LogError ε f g) :
    Ratio ε ν ζ := by
  obtain ⟨c,hc,hb⟩ := he
  refine ⟨log c,fun s hs => ?_⟩
  rw [h.event s hs,k.event s hs,exp_sub,exp_add,exp_log hc,← integral_const_mul,
    ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on (k.integrable.const_mul _).integrableOn
      h.integrable.integrableOn hs (fun x _ => ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ (exp_pos _),mul_comm (f x)]
    exact hb.lower x
  refine setIntegral_mono_on h.integrable.integrableOn (k.integrable.const_mul _).integrableOn
    hs (fun x _ => ?_)
  rw [mul_comm c,mul_assoc]
  exact hb.upper x

theorem Density.of_integrable (hf : ∀ x, 0 ≤ f x) (hi : Integrable f ρ) :
    Density (ρ.withDensity (fun y => ENNReal.ofReal (f y))) ρ f := by
  refine ⟨hf,hi,fun s hs => ?_⟩
  rw [measureReal_def,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hf),
    ENNReal.toReal_ofReal (integral_nonneg hf)]

theorem finite_of_integrable (hf : ∀ x, 0 ≤ f x) (hi : Integrable f ρ) :
    IsFiniteMeasure (ρ.withDensity (fun y => ENNReal.ofReal (f y))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)]
  exact ENNReal.ofReal_lt_top

end KS.Transport

namespace KS.Trial
open MeasureTheory Real Block Transport

variable {N T i : ℕ} [NeZero N] [NeZero T] {μ : ℝ}

def raw (N T : ℕ) [NeZero N] [NeZero T] (μ ρ : ℝ) (i : ℕ) (d : ℝ) (w : Jets) :=
  (base N T i).withDensity (fun U => ENNReal.ofReal (weight μ ρ i (support _ _ d) w U))

theorem weight_nonneg (μ ρ : ℝ) (i : ℕ) (d : ℝ) (w : Jets) (U : States N T i) :
    0 ≤ weight μ ρ i (support _ _ d) w U :=
  Set.indicator_nonneg (fun _ _ => (exp_pos _).le) U

theorem weight_integrable (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ) (i : ℕ)
    (d : ℝ) (w : Jets) : Integrable (weight μ ρ i (support _ _ d) w) (base N T i) := by
  letI : BorelSpace (States N T i) := borel _ _
  exact ((logDensity_continuous hm ρ i w).rexp.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator (support_measurable _ _ _)

theorem raw_density (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ)
    (i : ℕ) (d : ℝ) (w : Jets) :
    Density (raw N T μ ρ i d w) (base N T i) (weight μ ρ i (support _ _ d) w) :=
  Density.of_integrable (weight_nonneg _ _ _ _ _) (weight_integrable _ _ hm _ _ _ _)

theorem raw_finite (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ)
    (i : ℕ) (d : ℝ) (w : Jets) : IsFiniteMeasure (raw N T μ ρ i d w) :=
  finite_of_integrable (weight_nonneg _ _ _ _ _) (weight_integrable _ _ hm _ _ _ _)

end KS.Trial
