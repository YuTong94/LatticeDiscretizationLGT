import KSRefinement.ConstraintDisintegration

/-!
# Coarea in logarithmic coordinates

The product of the inverse square root Gram determinant and the inverse
nonlinear Jacobian occurs once. The remaining exponential is the added
normal energy divided by the variance. The Gaussian normalization uses
the number of constraints.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set Real
open scoped Matrix NNReal ENNReal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ}
  {f : (X → ℝ) → Y → ℝ} {r η : ℝ} {s : Set (X → ℝ)}
  {U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞}
  {D : Matrix Y Y ℝ} {t : ℝ≥0} {b : Set (Y → ℝ)} {a : Y → ℝ} {y : X → ℝ}

def normalEnergy (L : Matrix Y X ℝ) (y : X → ℝ) := mass (flatProjection L *ᵥ y) / 2

def normalFactor (L : Matrix Y X ℝ) (t : ℝ≥0) (y : X → ℝ) :=
  (√(2 * Real.pi * t))⁻¹ ^ Fintype.card Y * exp (-normalEnergy L y / t)

def sliceSet (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ) (s : Set (X → ℝ))
    (D : Matrix Y Y ℝ) (b : Set (Y → ℝ)) (a : Y → ℝ) :=
  {y | D *ᵥ L *ᵥ y ∈ b ∧ fiberPoint L a y ∈ rectify L (normal L) f '' s}

def sliceCoords (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ) (r : ℝ)
    (a : Y → ℝ) (y : X → ℝ) :=
  unrectify L (normal L) f r (fiberPoint L a y)

theorem slice_zero (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ) (r : ℝ) (y : X → ℝ) :
    sliceCoords L f r 0 y = levelMap L (normal L) f r y := by
  rw [sliceCoords,fiberPoint,Matrix.mulVec_zero,add_zero,levelMap,normal_projection]

omit [DecidableEq X] in
theorem normal_density_factor (L : Matrix Y X ℝ) (t : ℝ≥0) (y : X → ℝ) :
    normalDensity L t (L *ᵥ y) = gramWeight L * normalFactor L t y := by
  rw [normalDensity,normalFactor,normalEnergy,Matrix.mulVec_mulVec,normal_projection]
  congr 3
  ring

theorem fiber_formula (right : L * normal L = 1) (hc : NormalCoords L D)
    (t : ℝ≥0) (b : Set (Y → ℝ)) (r : ℝ) (s : Set (X → ℝ))
    (U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞) (f : (X → ℝ) → Y → ℝ)
    (a : Y → ℝ) (y : X → ℝ) :
    fiberTest L f r s U D t b a y =
      (sliceSet L f s D b a).indicator (fun w =>
        let z := sliceCoords L f r a w
        ENNReal.ofReal (normalFactor L t w * levelWeight L (normal L) f z) * U a z) y := by
  have hg : 0 < gramWeight L := hc.volume ▸ hc.positive
  have hn : 0 ≤ normalFactor L t y := by unfold normalFactor; positivity
  have he : L *ᵥ fiberPoint L a y = a := by
    rw [fiberPoint,← normal_projection,exchange_snd right]
  by_cases hb : D *ᵥ L *ᵥ y ∈ b
  · by_cases hy : fiberPoint L a y ∈ rectify L (normal L) f '' s
    · rw [fiberTest,indicator_of_mem (show y ∈ sliceSet L f s D b a from ⟨hb,hy⟩),
        windowWeight,indicator_of_mem (show L *ᵥ y ∈ D.mulVec ⁻¹' b from hb),rectTest,
        indicator_of_mem hy]
      dsimp only [sliceCoords,levelWeight]
      rw [he,normal_density_factor,ENNReal.ofReal_mul hg.le,ENNReal.ofReal_mul hn,
        ENNReal.ofReal_mul hg.le]
      ac_rfl
    have hh : y ∉ sliceSet L f s D b a := fun h => hy h.2
    rw [indicator_of_not_mem hh,fiberTest,rectTest,indicator_of_not_mem hy,mul_zero]
  have hh : y ∉ sliceSet L f s D b a := fun h => hb h.1
  rw [indicator_of_not_mem hh,fiberTest,windowWeight,
    indicator_of_not_mem (show L *ᵥ y ∉ D.mulVec ⁻¹' b from hb),zero_mul]

namespace LevelChart
variable (h : LevelChart p L (normal L) f r η)
include h

theorem measurable_slice (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (D : Matrix Y Y ℝ) (hb : MeasurableSet b) (a : Y → ℝ) :
    MeasurableSet (sliceSet L f s D b a) := by
  have hL : Continuous L.mulVec := (Matrix.toLin' L).continuous_of_finiteDimensional
  have hv : Continuous (fiberPoint L a) :=
    (mulVec_continuous (1-flatProjection L)).add continuous_const
  exact (((mulVec_continuous D).comp hL).measurable hb).inter
    (hv.measurable (h.image_measurable hm hs))

theorem slice_iff (hs : ∀ z ∈ s, ‖z‖ ≤ r) :
    y ∈ sliceSet L f s D b a ↔
      D *ᵥ L *ᵥ y ∈ b ∧ sliceCoords L f r a y ∈ s ∧
      f (sliceCoords L f r a y) = a ∧
      (1-flatProjection L) *ᵥ sliceCoords L f r a y = (1-flatProjection L) *ᵥ y := by
  constructor
  · rintro ⟨hb,hy⟩
    obtain ⟨hz,he,hu⟩ := h.fiber_read hs hy
    refine ⟨hb,hz,he,?_⟩
    rw [rectify_eq,normal_projection,he,fiberPoint] at hu
    exact add_right_cancel hu
  · rintro ⟨hb,hz,he,hk⟩
    refine ⟨hb,_,hz,?_⟩
    rw [rectify_eq,normal_projection,he,hk,fiberPoint]

theorem coarea (hc : NormalCoords L D) (ht : t ≠ 0) (hb : MeasurableSet b)
    (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (hu : Measurable (Function.uncurry U)) :
    Shell.law Y t b * (∫⁻ z in s, U (f z) z) =
      ∫⁻ a, ∫⁻ y in sliceSet L f s D b a,
        let z := sliceCoords L f r a y
        ENNReal.ofReal (normalFactor L t y * levelWeight L (normal L) f z) * U a z := by
  rw [h.disintegrate hc ht hb hm hs hu]
  apply lintegral_congr
  intro a
  rw [← lintegral_indicator (h.measurable_slice hm hs D hb a)]
  exact lintegral_congr (fiber_formula h.right hc t b r s U f a)

end LevelChart
end KS.Decay
