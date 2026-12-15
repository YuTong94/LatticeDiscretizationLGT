import KSRefinement.FiberContent
import KSRefinement.WindowEvents

/-!
# Measurable link events and the sharp zero slice

The level solution is read only where it lies in the chart. Outside
that set the output is the reference link array. This gives a measurable
readout on the entire Euclidean space.
-/
noncomputable section
namespace KS.Cube
open Decay Wilson MeasureTheory Set Metric
open scoped NNReal ENNReal Matrix

set_option synthInstance.maxSize 1024

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I × Fin 3 → Z}
  {L : Matrix (J × Fin 3) (I × Fin 3) ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ} {V : (I → SU2) → ℝ}
  {A : I → SU2} {E : Set (I → SU2)} {r d η : ℝ} {t : ℝ≥0}

def fiberRead (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) :=
  linksAt A ∘ (fiberBox L f d).indicator (levelMap L (normal L) f r)

def fiberSelection (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) (E : Set (I → SU2)) :=
  fiberBox L f d ∩ fiberRead A L f r d ⁻¹' E

def selectedDensity (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) (t : ℝ≥0) (E : Set (I → SU2))
    (V : (I → SU2) → ℝ) (c : ℝ≥0∞) :=
  (fiberSelection A L f r d E).indicator (fun y => c * fiberWeight A L f r d t V y)

theorem fiberRead_eq (A : I → SU2) (r : ℝ) {y : I × Fin 3 → ℝ} (hy : y ∈ fiberBox L f d) :
    fiberRead A L f r d y = linksAt A (levelMap L (normal L) f r y) := by
  rw [fiberRead,Function.comp_apply,indicator_of_mem hy]

theorem selectedDensity_eq (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) (t : ℝ≥0) (E : Set (I → SU2))
    (V : (I → SU2) → ℝ) (c : ℝ≥0∞) :
    selectedDensity A L f r d t E V c =
      (fiberBox L f d).indicator (fun y => c * fiberWeight A L f r d t (E.indicator V) y) := by
  ext y
  by_cases hy : y ∈ fiberBox L f d
  · rw [selectedDensity,indicator_of_mem hy]
    by_cases he : fiberRead A L f r d y ∈ E
    · rw [indicator_of_mem (show y ∈ fiberSelection A L f r d E from ⟨hy,he⟩)]
      rw [fiberRead_eq A r hy] at he
      simp only [fiberWeight,inputTest,indicator_of_mem he]
    have hz : y ∉ fiberSelection A L f r d E := fun hh => he hh.2
    rw [indicator_of_not_mem hz]
    rw [fiberRead_eq A r hy] at he
    simp [fiberWeight,inputTest,indicator_of_not_mem he]
  rw [selectedDensity,indicator_of_not_mem hy,indicator_of_not_mem
    (show y ∉ fiberSelection A L f r d E from fun hh => hy hh.1)]

variable (h : LevelChart p L (normal L) f r η) (hr : d ≤ r)
include h hr

theorem fiberRead_measurable (A : I → SU2) : Measurable (fiberRead A L f r d) :=
  (linksAt_continuous A).measurable.comp
    (measurable_indicator_of_continuousOn (fiberMap_continuous h hr) (fiberBox_measurable h hr))

theorem fiberSelection_measurable (A : I → SU2) (he : MeasurableSet E) :
    MeasurableSet (fiberSelection A L f r d E) :=
  (fiberBox_measurable h hr).inter (fiberRead_measurable h hr A he)

theorem selectedDensity_measurable (A : I → SU2) (he : MeasurableSet E) (hv : Continuous V)
    (t : ℝ≥0) (c : ℝ≥0∞) : Measurable (selectedDensity A L f r d t E V c) := by
  classical
  have hc := fiberWeight_continuous h hr t A hv
  have hm := (hc.mono (show fiberSelection A L f r d E ⊆ fiberBox L f d from
    inter_subset_left)).measurable_piecewise continuous_zero.continuousOn
      (fiberSelection_measurable h hr A he)
  have hm' : Measurable ((fiberSelection A L f r d E).indicator (fiberWeight A L f r d t V)) := hm
  simp only [selectedDensity,funext (fun y => indicator_mul_right
    (i := y) (fiberSelection A L f r d E) (fun _ => c) (fiberWeight A L f r d t V))]
  exact measurable_const.mul hm'

theorem selected_mass (A : I → SU2) (t : ℝ≥0) (E : Set (I → SU2)) (V : (I → SU2) → ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    readLaw (selectedDensity A L f r d t E V
        (c * ENNReal.ofReal (linkScale d ^ Fintype.card J)⁻¹))
      (fiberRead A L f r d) univ = c * fiberContent A L f r d t (E.indicator V) := by
  rw [readLaw,Measure.map_apply (fiberRead_measurable h hr A) MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,selectedDensity_eq,
    lintegral_indicator (fiberBox_measurable h hr),lintegral_const_mul' _ _
      (ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top),fiberContent,mul_assoc]

end KS.Cube
