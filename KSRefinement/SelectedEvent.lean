import KSRefinement.OpenFiber

/-!
# Individual events in the exact fiber density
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

theorem selected_event (h : LevelChart p L (normal L) f r η) (hr : d ≤ r)
    (A : I → SU2) (t : ℝ≥0) (E : Set (I → SU2)) (V : (I → SU2) → ℝ)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {H : Set (I → SU2)} (hH : MeasurableSet H) :
    readLaw (selectedDensity A L f r d t E V
        (c * ENNReal.ofReal (linkScale d ^ Fintype.card J)⁻¹))
      (fiberRead A L f r d) H = c * fiberContent A L f r d t ((H ∩ E).indicator V) := by
  have hm := fiberRead_measurable h hr A
  rw [← selected_mass h hr _ _ _ _ _ hc,readLaw,readLaw,Measure.map_apply hm hH,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,withDensity_apply _ (hm hH),
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← lintegral_indicator (hm hH)]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ fiberRead A L f r d ⁻¹' H
  · have he : y ∈ fiberSelection A L f r d (H ∩ E) ↔ y ∈ fiberSelection A L f r d E := by
      simp only [fiberSelection,preimage_inter,mem_inter_iff,hy,true_and]
    rw [indicator_of_mem hy]
    by_cases hx : y ∈ fiberSelection A L f r d E
    · rw [selectedDensity,selectedDensity,indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
    rw [selectedDensity,selectedDensity,indicator_of_not_mem hx,indicator_of_not_mem (mt he.mp hx)]
  rw [indicator_of_not_mem hy,selectedDensity,indicator_of_not_mem]
  exact fun h => hy h.2.1

end KS.Cube

namespace KS.Flat
open Wilson Cube Grid Torus MeasureTheory Decay Set Real
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c : ℝ}
  {V : (Fine N T k → SU2) → ℝ} {H : Set (Fine N T k → SU2)} {B : Bond N T → SU2}

theorem Radii.freeLaw_event (R : Radii k) (hc : 2*c ≤ R.σ^2) (hB : B ∈ retainedOutput N T c)
    (t E : ℝ) (hH : MeasurableSet H) :
    R.freeLaw B V b t E H = ENNReal.ofReal (exp (E/t-R.normalization N T t)) *
      outputValue k R.r R.d c t.toNNReal ((H ∩ retainedFree N T k b).indicator V) B := by
  rw [outputValue,indicator_of_mem hB]
  exact selected_event (R.valid.localChart hc hB).chart R.valid.size.outer _ _ _ _ _
    ENNReal.ofReal_ne_top hH

end KS.Flat
