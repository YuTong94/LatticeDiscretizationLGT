import KSRefinement.TrialContinuity

/-!
# Normalized laws of the actual trial weights

Any common measurable restriction of positive Haar measure is allowed.
The normalization and the event identity are constructed by integration.
-/

noncomputable section
namespace KS.Trial
open MeasureTheory Real Block

variable {X : Type} [MeasurableSpace X]

def normalize (ν : Measure X) (f : X → ℝ) : Measure X :=
  ν.withDensity fun x => ENNReal.ofReal (f x / ∫ y, f y ∂ν)

theorem normalized {ν : Measure X} {f : X → ℝ} (h : ∀ x, 0 ≤ f x)
    (hi : Integrable f ν) (hp : 0 < ∫ x, f x ∂ν) :
    IsProbabilityMeasure (normalize ν f) ∧ Comparison.NormalizedDensity (normalize ν f) ν f := by
  have he (s : Set X) (hs : MeasurableSet s) :
      normalize ν f s = ENNReal.ofReal ((∫ x in s, f x ∂ν)/(∫ x, f x ∂ν)) := by
    rw [normalize,withDensity_apply _ hs,← integral_div]
    exact (ofReal_integral_eq_lintegral_ofReal (hi.div_const _).integrableOn
      (ae_of_all _ fun x => div_nonneg (h x) hp.le)).symm
  constructor
  · constructor
    rw [he _ MeasurableSet.univ,Measure.restrict_univ,div_self hp.ne',ENNReal.ofReal_one]
  refine ⟨ae_of_all _ h,hi,hp,fun s hs => ?_⟩
  rw [Measure.real_def,he s hs,ENNReal.toReal_ofReal
    (div_nonneg (integral_nonneg h) hp.le),div_mul_cancel₀ _ hp.ne']

variable {N T : ℕ} [NeZero N] [NeZero T] {μ : ℝ}

def weight (μ ρ : ℝ) (i : ℕ) (s : Set (States N T i)) (v : Jets) :=
  s.indicator fun U => exp (logDensity μ ρ i U v)

abbrev base (N T : ℕ) [NeZero N] [NeZero T] (i : ℕ) :=
  productHaar (N*2^i) (T*2^i)

def law (μ ρ : ℝ) (i : ℕ) (s : Set (States N T i)) (v : Jets) :=
  normalize (base N T i) (weight μ ρ i s v)

set_option synthInstance.maxSize 512 in
theorem borel (n t : ℕ) [NeZero n] [NeZero t] : BorelSpace (SpaceTime n t) := inferInstance

theorem prob (hm : 0 < μ) (ρ : ℝ) (i : ℕ) {s : Set (States N T i)}
    (hs : MeasurableSet s) (hp : 0 < base N T i s) (v : Jets) :
    IsProbabilityMeasure (law μ ρ i s v) ∧
    Comparison.NormalizedDensity (law μ ρ i s v) (base N T i) (weight μ ρ i s v) := by
  letI : BorelSpace (States N T i) := borel (N*2^i) (T*2^i)
  have hn : 0 ≤ weight μ ρ i s v := fun U => Set.indicator_nonneg
    (fun _ _ => (exp_pos _).le) U
  have hi : Integrable (weight μ ρ i s v) (base N T i) :=
    ((logDensity_continuous hm ρ i v).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hs
  apply normalized hn hi
  rw [integral_pos_iff_support_of_nonneg hn hi]
  refine hp.trans_le (measure_mono fun U hu => ?_)
  change weight μ ρ i s v U ≠ 0
  rw [weight,Set.indicator_of_mem hu]
  exact (exp_pos _).ne'

end KS.Trial
