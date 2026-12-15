import KSRefinement.NormalWindow

/-!
# The fixed-background constraint measure

First perform the nonlinear change on the whole box. Then exchange
the linear constraint variable and a Gaussian of the same dimension.
The two integrations apply to nonnegative tests, including indicators.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set
open scoped Matrix NNReal ENNReal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
  {f : (X → ℝ) → Y → ℝ} {r η : ℝ} {s : Set (X → ℝ)}
  {U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞}

def rectTest (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (r : ℝ) (s : Set (X → ℝ)) (U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞) :=
  (rectify L R f '' s).indicator (fun u =>
    let z := unrectify L R f r u
    ENNReal.ofReal (rectDet L R f z)⁻¹ * U (L *ᵥ u) z)

omit [DecidableEq X] in
theorem measurable_indicator_of_continuousOn {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {W : (X → ℝ) → E}
    (hc : ContinuousOn W s) (hm : MeasurableSet s) : Measurable (s.indicator W) := by
  classical
  exact hc.measurable_piecewise continuous_zero.continuousOn hm

namespace LevelChart
variable (h : LevelChart p L R f r η)
include h

theorem test_measurable (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (hu : Measurable (Function.uncurry U)) : Measurable (rectTest L R f r s U) := by
  let a := rectify L R f '' s
  let v := unrectify L R f r
  let j := fun u => rectDet L R f (v u)
  have ha : MeasurableSet a := h.image_measurable hm hs
  have hv : ContinuousOn v a := h.inverse_continuous hs
  have hj : ContinuousOn j a := by
    rintro _ ⟨z,hz,rfl⟩
    have he : v (rectify L R f z) = z := h.undo (hs z hz)
    have hc : ContinuousAt (rectDet L R f) (v (rectify L R f z)) := by
      rw [he]
      exact (h.rect_smooth (hs z hz) 0).continuousAt
    exact hc.comp_continuousWithinAt (hv _ ⟨z,hz,rfl⟩)
  have hL : Measurable L.mulVec := (Matrix.toLin' L).continuous_of_finiteDimensional.measurable
  have he : rectTest L R f r s U = a.indicator (fun u =>
      ENNReal.ofReal (a.indicator j u)⁻¹ * U (L *ᵥ u) (a.indicator v u)) := by
    funext u
    change a.indicator _ u = _
    by_cases hx : u ∈ a
    · simp only [indicator_of_mem hx]
      rfl
    simp only [indicator_of_not_mem hx]
  rw [he]
  exact (((measurable_indicator_of_continuousOn hj ha).inv.ennreal_ofReal).mul
    (hu.comp (hL.prodMk (measurable_indicator_of_continuousOn hv ha)))).indicator ha

theorem test_integral (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞) :
    (∫⁻ z in s, U (f z) z) = ∫⁻ u, rectTest L R f r s U u := by
  rw [rectTest,lintegral_indicator (h.image_measurable hm hs),h.rectified_lintegral hm hs]

end LevelChart

def fiberPoint (L : Matrix Y X ℝ) (a : Y → ℝ) (y : X → ℝ) :=
  (1-flatProjection L) *ᵥ y + normal L *ᵥ a

def fiberTest (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ)
    (r : ℝ) (s : Set (X → ℝ)) (U : (Y → ℝ) → (X → ℝ) → ℝ≥0∞)
    (D : Matrix Y Y ℝ) (t : ℝ≥0) (b : Set (Y → ℝ)) (a : Y → ℝ) (y : X → ℝ) :=
  windowWeight L D t b (L *ᵥ y) * rectTest L (normal L) f r s U (fiberPoint L a y)

variable {D : Matrix Y Y ℝ} {t : ℝ≥0} {b : Set (Y → ℝ)}

theorem LevelChart.disintegrate (h : LevelChart p L (normal L) f r η)
    (hc : NormalCoords L D) (ht : t ≠ 0) (hb : MeasurableSet b)
    (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    (hu : Measurable (Function.uncurry U)) :
    Shell.law Y t b * (∫⁻ z in s, U (f z) z) =
      ∫⁻ a, ∫⁻ y, fiberTest L f r s U D t b a y := by
  rw [h.test_integral hm hs]
  exact hc.integrate h.right ht hb (h.test_measurable hm hs hu)

theorem LevelChart.fiber_read (h : LevelChart p L (normal L) f r η)
    (hs : ∀ z ∈ s, ‖z‖ ≤ r) {a : Y → ℝ} {y : X → ℝ}
    (hy : fiberPoint L a y ∈ rectify L (normal L) f '' s) :
    let z := unrectify L (normal L) f r (fiberPoint L a y)
    z ∈ s ∧ f z = a ∧ rectify L (normal L) f z = fiberPoint L a y := by
  obtain ⟨z,hz,he⟩ := hy
  dsimp only
  rw [← he,h.undo (hs _ hz)]
  refine ⟨hz,?_,rfl⟩
  rw [← rectify_constraint _ _ (f := f) h.right z,he,fiberPoint,← normal_projection,exchange_snd h.right]

end KS.Decay
