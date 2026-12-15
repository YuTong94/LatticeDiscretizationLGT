import KSRefinement.WindowFraction

/-!
# Retaining the same Gaussian fraction in every measured event
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set
open scoped Matrix NNReal ENNReal

variable {I X : Type} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    {P : Matrix I I ℝ} {F : (I → ℝ) → ℝ≥0∞} {t : ℝ≥0}
    {s : Set (I → ℝ)} {r : ℝ} {u : (I → ℝ) → X}

def readLaw (F : (I → ℝ) → ℝ≥0∞) (u : (I → ℝ) → X) :=
  (volume.withDensity F).map u

/-- All dependence of the measured quantity and the non-Gaussian part
of the density on the field is through the kernel projection. -/
structure SplitLaw (P : Matrix I I ℝ) (t : ℝ≥0) (F : (I → ℝ) → ℝ≥0∞)
    (u : (I → ℝ) → X) : Prop where
  orthogonal : OrthogonalSplit P
  density : Measurable F
  gaussian : NormalGaussian P t F
  read : Measurable u
  keep : ∀ v w, u (mixNormal P v w) = u v

namespace SplitLaw
variable (h : SplitLaw P t F u)
include h

theorem event (ht : t ≠ 0) (r : ℝ) {E : Set X} (he : MeasurableSet E) :
    readLaw F u E * Shell.law I t (normalWindow P r) =
      ∫⁻ v in normalWindow P r ∩ u ⁻¹' E, F v := by
  have ha (v w : I → ℝ) : mixNormal P v w ∈ u ⁻¹' E ↔ v ∈ u ⁻¹' E := by
    simp only [mem_preimage,h.keep]
  have hb := h.orthogonal.fraction ht (h.density.indicator (h.read he))
    (h.gaussian.indicator ha) r
  rw [lintegral_indicator (h.read he),lintegral_indicator (h.read he),
    Measure.restrict_restrict (h.read he),inter_comm] at hb
  rw [readLaw,Measure.map_apply h.read he,withDensity_apply F (h.read he)]
  exact hb

theorem retained (ht : t ≠ 0) (hm : MeasurableSet s)
    (hs : ∀ v ∈ normalWindow P r, v ∉ s → F v = 0)
    {E : Set X} (he : MeasurableSet E) :
    readLaw F u E * Shell.law I t (normalWindow P r) =
      ∫⁻ v in s ∩ normalWindow P r ∩ u ⁻¹' E, F v := by
  rw [h.event ht r he,inter_assoc,← Measure.restrict_restrict hm,← lintegral_indicator hm]
  refine setLIntegral_congr_fun ((normalWindow_measurable _ _).inter (h.read he))
    (Filter.Eventually.of_forall fun v hv => ?_)
  by_cases hy : v ∈ s
  · rw [indicator_of_mem hy]
  rw [indicator_of_not_mem hy,hs v hv.1 hy]

end SplitLaw
end KS.Decay
