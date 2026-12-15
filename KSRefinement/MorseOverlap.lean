import KSRefinement.WindowEvents
import KSRefinement.MorseChange
import KSRefinement.ShellDomain

/-!
# The shell overlap identity from the Morse substitution

The theorem takes a pointwise equality on the retained region and a
support inclusion. It constructs the measurable recovery function and
proves the change of measure for every event of the recovered field.
-/
noncomputable section
namespace KS.Flat
open Decay Metric MeasureTheory Real Set
open scoped Matrix ENNReal NNReal

variable {I X : Type} [Fintype I] [DecidableEq I]
  {d : MorseParameters} {x : I → ℝ} {f : (I → ℝ) → ℝ}
  {s : Set (I → ℝ)} {u : (I → ℝ) → X} {W : (I → ℝ) → ℝ} {t : ℝ≥0}

def readMorse (d : MorseParameters) (f : (I → ℝ) → ℝ) (x : I → ℝ) (s : Set (I → ℝ))
    (u : (I → ℝ) → X) :=
  u ∘ (centeredMorse f x '' s).indicator (fromMorse d f x)

variable [PseudoMetricSpace I]
namespace MorseCoordinates
variable (h : MorseCoordinates d f x) (hm : MeasurableSet s)
  (hs : ∀ y ∈ s, ‖y-x‖ < d.domain)
include h hs

theorem read_apply {y : I → ℝ} (hy : y ∈ s) :
    readMorse d f x s u (centeredMorse f x y) = u y := by
  rw [readMorse,Function.comp_apply,indicator_of_mem (mem_image_of_mem _ hy),
    h.recover (hs y hy).le]

theorem read_event (u : (I → ℝ) → X) (E : Set X) :
    (centeredMorse f x '' s) ∩ readMorse d f x s u ⁻¹' E =
      centeredMorse f x '' (s ∩ u ⁻¹' E) := by
  ext w
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,he⟩
    rw [mem_preimage,h.read_apply hs hy] at he
    exact ⟨y,⟨hy,he⟩,rfl⟩
  rintro ⟨y,⟨hy,he⟩,rfl⟩
  exact ⟨mem_image_of_mem _ hy,by rw [mem_preimage,h.read_apply hs hy]; exact he⟩

variable [MeasurableSpace X]
include hm

theorem read_measurable (hu : Measurable u) : Measurable (readMorse d f x s u) := by
  apply hu.comp
  refine measurable_indicator_of_continuousOn ?_
    (h.measurable_image (fun y hy => (hs y hy).le) hm)
  rintro _ ⟨y,hy,rfl⟩
  exact (continuousAt_const.add (h.inverse _ (hs y hy)).1.continuousAt).continuousWithinAt

theorem event (ht : t ≠ 0) (hu : Measurable u) (hW : Measurable W)
    {F : (I → ℝ) → ℝ≥0∞}
    (heq : ∀ y ∈ s, F y = ENNReal.ofReal (morseDensity f x t y) *
      ENNReal.ofReal (Shell.weight W 1 (centeredMorse f x y)))
    {E : Set X} (he : MeasurableSet E) :
    (∫⁻ y in s ∩ u ⁻¹' E, F y).toReal =
      ∫ w in (centeredMorse f x '' s) ∩ readMorse d f x s u ⁻¹' E,
        Shell.weight W 1 w ∂Shell.law I t := by
  have hw : Measurable (Shell.weight W 1) := (measurable_const.mul hW.neg).exp
  have hm' := hm.inter (hu he)
  have hs' (y : I → ℝ) (hy : y ∈ s ∩ u ⁻¹' E) := (hs y hy.1).le
  rw [h.read_event hs u E,integral_eq_lintegral_of_nonneg_ae (f := Shell.weight W 1)
    (ae_of_all _ fun _ => (exp_pos _).le) hw.aestronglyMeasurable,
    h.gaussian hs' hm' ht hw.ennreal_ofReal]
  exact congrArg ENNReal.toReal (setLIntegral_congr_fun hm'
    (Filter.Eventually.of_forall fun y hy => heq y hy.1))

theorem overlap {P : Matrix I I ℝ} {F : (I → ℝ) → ℝ≥0∞} {r : ℝ}
    (ht : t ≠ 0) (hl : SplitLaw P t F u) (hW : Measurable W)
    (hb : s ⊆ normalWindow P r) (hz : ∀ y ∈ normalWindow P r, y ∉ s → F y = 0)
    (heq : ∀ y ∈ s, F y = ENNReal.ofReal (morseDensity f x t y) *
      ENNReal.ofReal (Shell.weight W 1 (centeredMorse f x y))) :
    Shell.Overlap (readLaw F u) t W (centeredMorse f x '' s)
      (normalWindow P r) (readMorse d f x s u) := by
  refine ⟨h.measurable_image (fun y hy => (hs y hy).le) hm,normalWindow_measurable _ _,
    h.read_measurable hm hs hl.read,?_⟩
  intro E he
  have ha := hl.retained ht hm hz he
  rw [inter_eq_self_of_subset_left hb] at ha
  rw [measureReal_def,measureReal_def,← ENNReal.toReal_mul,ha]
  exact h.event hm hs ht hl.read hW heq he

end MorseCoordinates
end KS.Flat
