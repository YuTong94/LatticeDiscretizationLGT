import KSRefinement.ContinuousQuantile

/-!
# Positive bounded weights and their conditional marginals

Working with weights preserves the multiplicative inequality for each
coordinate under integration over the unused coordinates.
-/
noncomputable section
namespace KS.Quantile
open MeasureTheory Set Shell

variable {X Y A : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    {μ : Measure X} {ν : Measure Y}

structure Positive (p : X → ℝ) : Prop extends Bounded p where
  pos : ∀ x, 0 < p x

def weighted (μ : Measure X) (p : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (p x / ∫ y, p y ∂μ)

variable {p : X → ℝ} {g : Y → ℝ}

theorem _root_.KS.Shell.Bounded.comp (hg : Bounded g) {f : X → Y} (hf : Measurable f) :
    Bounded (g ∘ f) := by
  obtain ⟨C,hC⟩ := hg.bound
  exact ⟨hg.meas.comp hf,C,fun x => hC (f x)⟩

theorem Positive.comp (hp : Positive g) {f : X → Y} (hf : Measurable f) :
    Positive (g ∘ f) := ⟨hp.toBounded.comp hf,fun x => hp.pos (f x)⟩

theorem _root_.KS.Shell.Bounded.mul (hp : Bounded p) {f : X → ℝ} (hf : Bounded f) :
    Bounded (fun x => p x * f x) := by
  obtain ⟨C,hC⟩ := hp.bound
  obtain ⟨D,hD⟩ := hf.bound
  refine ⟨hp.meas.mul hf.meas,C*D,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem _root_.KS.Shell.Bounded.integrable (hp : Bounded p) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable p μ := by
  obtain ⟨C,hC⟩ := hp.bound
  exact (integrable_const C).mono' hp.meas.aestronglyMeasurable
    (ae_of_all μ fun x => by simpa using hC x)

theorem _root_.KS.Shell.Bounded.marginal {f : X × Y → ℝ} (h : Bounded f) (ν : Measure Y)
    [IsProbabilityMeasure ν] : Bounded (fun x => ∫ y, f (x,y) ∂ν) := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,C,fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  simpa [integral_const,Measure.real_def] using norm_integral_le_of_norm_le
    (f := fun y => f (x,y)) (integrable_const (μ := ν) C)
    (ae_of_all ν fun y => by simpa using hC (x,y))

theorem Positive.total (hp : Positive p) (μ : Measure X) [IsProbabilityMeasure μ] :
    0 < ∫ x, p x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp.pos x).le) (hp.integrable μ)]
  have he : Function.support p = univ := Set.eq_univ_of_forall fun x => (hp.pos x).ne'
  simp [he]

theorem Positive.marginal {f : X × Y → ℝ} (h : Positive f) (ν : Measure Y)
    [IsProbabilityMeasure ν] : Positive (fun x => ∫ y, f (x,y) ∂ν) := by
  refine ⟨h.toBounded.marginal ν,fun x => ?_⟩
  exact (h.comp (measurable_const.prodMk measurable_id)).total ν

theorem Positive.prob (hp : Positive p) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (weighted μ p) := by
  constructor
  rw [weighted,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((hp.integrable μ).div_const _)
      (ae_of_all _ fun x => div_nonneg (hp.pos x).le (hp.total μ).le),
    integral_div,div_self (hp.total μ).ne', ENNReal.ofReal_one]

theorem Positive.integral (hp : Positive p) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) :
    (∫ x, f x ∂weighted μ p) = (∫ x, p x * f x ∂μ) / ∫ x, p x ∂μ := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul
    (hp.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _ => by simp), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (hp.pos x).le (hp.total μ).le), smul_eq_mul]
  ring

theorem Positive.event (hp : Positive p) (μ : Measure X) [IsProbabilityMeasure μ]
    {s : Set X} (hs : MeasurableSet s) :
    (weighted μ p).real s = (∫ x in s, p x ∂μ) / ∫ x, p x ∂μ := by
  rw [← integral_indicator_one hs, hp.integral, ← integral_indicator hs]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ s <;> simp [hx])

theorem Positive.full {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    (hp : Positive q) (hm : Full μ) : Full (weighted μ q) := by
  refine ⟨(withDensity_absolutelyContinuous _ _).trans hm.ac,hm.lower.trans ?_⟩
  exact withDensity_absolutelyContinuous' (hp.meas.div_const _).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (div_pos (hp.pos x) (hp.total μ))).ne')

theorem Positive.measurable_mass {q : A → ℝ → ℝ} (h : Positive (Function.uncurry q))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ) :
    Measurable fun a => mass (weighted μ (q a)) r := by
  have he (a : A) : Positive (q a) :=
    h.comp (measurable_const.prodMk measurable_id)
  simp_rw [mass, fun a => (he a).event μ (s := Iic r) measurableSet_Iic]
  exact (h.meas.stronglyMeasurable.integral_prod_right' (ν := μ.restrict (Iic r))).measurable.div
    (h.meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

end KS.Quantile
