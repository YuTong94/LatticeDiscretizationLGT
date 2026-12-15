import KSRefinement.SliceGaussian

/-!
# A continuous density of the pushforward in logarithmic coordinates

A test function of the constraint is arbitrary and nonnegative. The
weight on the source is continuous and supported inside the chart.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set Metric
open scoped Matrix NNReal ENNReal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ}
  {f : (X → ℝ) → Y → ℝ} {r η d g : ℝ} {t : ℝ≥0}
  {V : (X → ℝ) → ℝ} {a : Y → ℝ} {D : Matrix Y Y ℝ}

namespace LevelChart
variable (h : LevelChart p L (normal L) f r η)
include h

theorem slice_nonnegative (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (u : X → ℝ) :
    0 ≤ rectExtend L (normal L) f r d (sliceWeight L f t V) u := by
  apply indicator_nonneg
  rintro _ ⟨x,hx,rfl⟩
  have he := mem_ball_zero_iff.mp hx
  rw [Function.comp_apply,h.undo (he.le.trans hd)]
  exact h.slice_weight_nonneg hd hv hG hg ht he

theorem slice_nonneg (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (a : Y → ℝ) :
    0 ≤ sliceValue L f r d t V a :=
  integral_nonneg fun _ => h.slice_nonnegative hd hv hG hg ht _

theorem slice_gaussian (hp : 0 < d) (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (a : Y → ℝ) :
    ENNReal.ofReal (sliceValue L f r d t V a) = ∫⁻ y,
      ENNReal.ofReal (Shell.density t y) * ENNReal.ofReal
        (rectExtend L (normal L) f r d (sliceWeight L f t V) (fiberPoint L a y)) := by
  have hc := h.extend_continuous hp hd (h.adjusted hd hv t) (hv.zero L f t)
  obtain ⟨M,hM⟩ := h.extend_bound hp hd (h.adjusted hd hv t) (hv.zero L f t)
  have he : Continuous (fiberPoint L a) :=
    (mulVec_continuous (1-flatProjection L)).add continuous_const
  have hu : Integrable (fun y =>
      rectExtend L (normal L) f r d (sliceWeight L f t V) (fiberPoint L a y))
      (Shell.law X t) :=
    (integrable_const M).mono' (hc.comp he).aestronglyMeasurable (ae_of_all _ fun _ => hM _)
  have hs : Continuous (Shell.density (J := X) t) :=
    continuous_iff_continuousAt.mpr fun y => (Shell.density_deriv t y).continuousAt
  rw [sliceValue,ofReal_integral_eq_lintegral_ofReal hu
      (ae_of_all _ fun _ => h.slice_nonnegative hd hv hG hg ht _),Shell.law_density ht,
    lintegral_withDensity_eq_lintegral_mul _ hs.measurable.ennreal_ofReal
      (show Measurable (fun y => ENNReal.ofReal (rectExtend L (normal L) f r d
        (sliceWeight L f t V) (fiberPoint L a y))) from (hc.comp he).measurable.ennreal_ofReal)]
  rfl

theorem slice_point (hd : d ≤ r)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (D : Matrix Y Y ℝ) (a : Y → ℝ)
    (y : X → ℝ) :
    ENNReal.ofReal (Shell.density t y) * ENNReal.ofReal
        (rectExtend L (normal L) f r d (sliceWeight L f t V) (fiberPoint L a y)) =
    (sliceSet L f (ball 0 d) D univ a).indicator (fun v =>
      let z := sliceCoords L f r a v
      ENNReal.ofReal (normalFactor L t v * levelWeight L (normal L) f z) *
        ENNReal.ofReal (V z)) y := by
  have hb : ∀ z ∈ ball (0 : X → ℝ) d, ‖z‖ ≤ r :=
    fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hd
  by_cases he : fiberPoint L a y ∈ rectify L (normal L) f '' ball 0 d
  · have hy : y ∈ sliceSet L f (ball 0 d) D univ a := ⟨mem_univ _,he⟩
    obtain ⟨_,hz,_,hk⟩ := (h.slice_iff hb).mp hy
    have hu := normalRatio_cancel h.right ht hk
    have hn := (normalRatio_pos L ht (sliceCoords L f r a y)).le
    have hw := (h.weight_pos hG hg (hb _ hz)).le
    have hs := (Shell.density_pos ht y).le
    rw [indicator_of_mem hy,rectExtend,indicator_of_mem he,Function.comp_apply]
    change ENNReal.ofReal _ * ENNReal.ofReal (sliceWeight _ _ _ _ (sliceCoords L f r a y)) = _
    dsimp only [sliceWeight]
    rw [← hu,← ENNReal.ofReal_mul hs,← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hs hn) hw)]
    simp only [mul_assoc]
  have hy : y ∉ sliceSet L f (ball 0 d) D univ a := fun h' => he h'.2
  rw [indicator_of_not_mem hy,rectExtend,indicator_of_not_mem he,ENNReal.ofReal_zero,mul_zero]

theorem slice_integral (hp : 0 < d) (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (D : Matrix Y Y ℝ) (a : Y → ℝ) :
    ENNReal.ofReal (sliceValue L f r d t V a) =
      ∫⁻ y in sliceSet L f (ball 0 d) D univ a,
        let z := sliceCoords L f r a y
        ENNReal.ofReal (normalFactor L t y * levelWeight L (normal L) f z) *
          ENNReal.ofReal (V z) := by
  have hb : ∀ z ∈ ball (0 : X → ℝ) d, ‖z‖ ≤ r :=
    fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hd
  rw [h.slice_gaussian hp hd hv hG hg ht,← lintegral_indicator
    (h.measurable_slice measurableSet_ball hb D MeasurableSet.univ a)]
  apply lintegral_congr
  intro y
  exact h.slice_point (V := V) hd hG hg ht D a y

theorem log_pushforward (hp : 0 < d) (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) {φ : (Y → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    (∫⁻ z in ball 0 d, ENNReal.ofReal (V z) * φ (f z)) =
      ∫⁻ a, ENNReal.ofReal (sliceValue L f r d t V a) * φ a := by
  obtain ⟨D,hD⟩ := normal_coords hG hg
  let U (a : Y → ℝ) (z : X → ℝ) := ENNReal.ofReal (V z) * φ a
  have hu : Measurable (Function.uncurry U) :=
    (hv.continuous.measurable.ennreal_ofReal.comp measurable_snd).mul (hφ.comp measurable_fst)
  have hb : ∀ z ∈ ball (0 : X → ℝ) d, ‖z‖ ≤ r :=
    fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hd
  have he := h.coarea hD ht MeasurableSet.univ measurableSet_ball hb hu
  rw [measure_univ,one_mul] at he
  refine he.trans (lintegral_congr fun a => ?_)
  dsimp only [U]
  rw [h.slice_gaussian hp hd hv hG hg ht a,
    ← lintegral_indicator (h.measurable_slice measurableSet_ball hb D MeasurableSet.univ a)]
  have hc := h.extend_continuous hp hd (h.adjusted hd hv t) (hv.zero L f t)
  have ha : Continuous (fiberPoint L a) :=
    (mulVec_continuous (1-flatProjection L)).add continuous_const
  have hs : Continuous (Shell.density (J := X) t) :=
    continuous_iff_continuousAt.mpr fun y => (Shell.density_deriv t y).continuousAt
  have hm : Measurable (fun y => ENNReal.ofReal (Shell.density t y) * ENNReal.ofReal
      (rectExtend L (normal L) f r d (sliceWeight L f t V) (fiberPoint L a y))) :=
    hs.measurable.ennreal_ofReal.mul (hc.comp ha).measurable.ennreal_ofReal
  rw [← lintegral_mul_const _ hm]
  apply lintegral_congr
  intro y
  rw [h.slice_point (V := V) hd hG hg ht D a y,← indicator_mul_const]
  simp only [mul_assoc]

end LevelChart
end KS.Decay
