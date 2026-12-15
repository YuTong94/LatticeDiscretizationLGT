import KSRefinement.FiberSelection

/-!
# The exact regular fiber satisfies the normal Gaussian splitting
-/
noncomputable section
namespace KS.Cube
open Decay Wilson MeasureTheory Set Metric Real
open scoped NNReal ENNReal Matrix

set_option synthInstance.maxSize 1024

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I × Fin 3 → Z}
  {L : Matrix (J × Fin 3) (I × Fin 3) ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ} {V : (I → SU2) → ℝ}
  {E : Set (I → SU2)} {r d η : ℝ}
  (h : LevelChart p L (normal L) f r η)
include h

theorem fiberBox_mix (d : ℝ) (v w : I × Fin 3 → ℝ) :
    mixNormal (flatProjection L) v w ∈ fiberBox L f d ↔ v ∈ fiberBox L f d := by
  simp only [fiberBox,sliceSet,mem_setOf_eq,mem_univ,true_and,fiberPoint,
    (flat_split h.right).kernel]

theorem levelMap_mix (v w : I × Fin 3 → ℝ) :
    levelMap L (normal L) f r (mixNormal (flatProjection L) v w) =
      levelMap L (normal L) f r v := by
  rw [levelMap,levelMap,normal_projection,(flat_split h.right).kernel]

theorem fiberRead_mix (A : I → SU2) (d : ℝ) (v w : I × Fin 3 → ℝ) :
    fiberRead A L f r d (mixNormal (flatProjection L) v w) = fiberRead A L f r d v := by
  by_cases hv : v ∈ fiberBox L f d
  · rw [fiberRead_eq A r ((fiberBox_mix h d v w).mpr hv),fiberRead_eq A r hv,levelMap_mix h]
  rw [fiberRead,Function.comp_apply,Function.comp_apply,
    indicator_of_not_mem (mt (fiberBox_mix h d v w).mp hv),indicator_of_not_mem hv]

theorem selected_split (hr : d ≤ r) (A : I → SU2) (he : MeasurableSet E)
    (hv : Continuous V) (t : ℝ≥0) (c : ℝ≥0∞) :
    SplitLaw (flatProjection L) t (selectedDensity A L f r d t E V c) (fiberRead A L f r d) := by
  have hp := flat_split h.right
  refine ⟨hp,selectedDensity_measurable h hr A he hv t c,?_,fiberRead_measurable h hr A,
    fiberRead_mix h A d⟩
  apply NormalGaussian.indicator
  · let U (y : I × Fin 3 → ℝ) :=
      let z := levelMap L (normal L) f r y
      c * (ENNReal.ofReal (gaussianPrefactor (J × Fin 3) t * levelWeight L (normal L) f z) *
        ENNReal.ofReal (inputTest A d V z))
    have hu (v w : I × Fin 3 → ℝ) : U (mixNormal (flatProjection L) v w) = U v := by
      dsimp only [U]
      rw [levelMap_mix h]
    convert hp.gaussian t U hu using 1
    ext1 y
    have heq : normalFactor L t y = exp (-(2*(t:ℝ))⁻¹ * mass (flatProjection L *ᵥ y)) *
        gaussianPrefactor (J × Fin 3) t := by
      rw [normalFactor,normalEnergy,mul_comm]
      congr 2
      ring
    dsimp only [fiberWeight,U]
    rw [heq,mul_assoc,ENNReal.ofReal_mul (exp_pos _).le]
    ac_rfl
  · intro v w
    simp only [fiberSelection,mem_inter_iff,mem_preimage,fiberBox_mix h,fiberRead_mix h]

end KS.Cube
