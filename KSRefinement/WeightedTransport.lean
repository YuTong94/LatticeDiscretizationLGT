import KSRefinement.PositiveWeight

/-!
# Composition of a marginal draw with a conditional draw

The joint law is proved by testing bounded measurable functions.
The denominator in the second draw cancels the marginal weight.
-/
noncomputable section
namespace KS.Quantile
open MeasureTheory Set Shell

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem integral_push {T : X → Y} (h : MeasurePreserving T μ ν) {g : Y → ℝ} (hg : Bounded g) :
    (∫ x, g (T x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hg.meas.aestronglyMeasurable).symm

theorem preserves_of_test [IsFiniteMeasure μ] [IsFiniteMeasure ν] {T : X → Y}
    (hm : Measurable T)
    (h : ∀ g : Y → ℝ, Bounded g → (∫ x, g (T x) ∂μ) = ∫ y, g y ∂ν) :
    MeasurePreserving T μ ν := by
  refine ⟨hm, ?_⟩
  ext s hs
  have hg : Bounded (s.indicator (1 : Y → ℝ)) := by
    refine ⟨measurable_const.indicator hs,1,fun x => ?_⟩
    by_cases hx : x ∈ s <;> simp [hx]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map T).real s = ν.real s
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map hm.aemeasurable hg.meas.aestronglyMeasurable]
  exact h _ hg

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem weighted_push {T : X → Y} (h : MeasurePreserving T μ ν)
    {p : Y → ℝ} (hp : Positive p) :
    MeasurePreserving T (weighted μ (p ∘ T)) (weighted ν p) := by
  haveI := hp.prob ν
  haveI := (hp.comp h.measurable).prob μ
  apply preserves_of_test h.measurable
  intro g hg
  rw [(hp.comp h.measurable).integral,hp.integral]
  exact congrArg₂ (· / ·) (integral_push h (hp.toBounded.mul hg)) (integral_push h hp.toBounded)

def combine (T : X → X) (U : X → Y → Y) (z : X × Y) :=
  (T z.1, U (T z.1) z.2)

theorem combine_measurable {T : X → X} {U : X → Y → Y}
    (ht : Measurable T) (hu : Measurable (Function.uncurry U)) : Measurable (combine T U) :=
  (ht.comp measurable_fst).prodMk
    (hu.comp ((ht.comp measurable_fst).prodMk measurable_snd))

theorem combine_preserves {p : X × Y → ℝ} (hp : Positive p)
    {T : X → X} {U : X → Y → Y}
    (ht : MeasurePreserving T μ (weighted μ (fun x => ∫ y, p (x,y) ∂ν)))
    (hu : Measurable (Function.uncurry U))
    (hw : ∀ x, MeasurePreserving (U x) ν (weighted ν (fun y => p (x,y)))) :
    MeasurePreserving (combine T U) (μ.prod ν) (weighted (μ.prod ν) p) := by
  haveI := hp.prob (μ.prod ν)
  have hm := combine_measurable ht.measurable hu
  apply preserves_of_test hm
  intro g hg
  have hs : Measurable (fun z : X × Y => (z.1,U z.1 z.2)) :=
    measurable_fst.prodMk hu
  have hj : Bounded (fun x => ∫ y, g (x,U x y) ∂ν) := (hg.comp hs).marginal ν
  rw [hp.integral, integral_prod (fun z => g (combine T U z)) ((hg.comp hm).integrable (μ.prod ν)),
    integral_prod _ ((hp.toBounded.mul hg).integrable (μ.prod ν)),
    integral_prod _ (hp.integrable (μ.prod ν))]
  change (∫ x, (∫ y, g (T x,U (T x) y) ∂ν) ∂μ) = _
  have h₁ := integral_push ht hj
  rw [(hp.marginal ν).integral] at h₁
  refine h₁.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hpx : Positive (fun y => p (x,y)) := hp.comp (measurable_const.prodMk measurable_id)
  have hgx : Bounded (fun y => g (x,y)) := hg.comp (measurable_const.prodMk measurable_id)
  have hx := integral_push (hw x) hgx
  rw [hpx.integral] at hx
  exact (congrArg ((∫ y, p (x,y) ∂ν) * ·) hx).trans (mul_div_cancel₀ _ (hpx.total ν).ne')

end KS.Quantile
