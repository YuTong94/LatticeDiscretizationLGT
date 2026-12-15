import KSRefinement.CompactChart

/-!
# Writing the slice integral against a fixed Gaussian probability

The squared norm in the kernel is bounded on a compact coordinate
box. Restoring its Gaussian factor leaves a continuous weight with
compact support in the rectified variable.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Real Set Metric
open scoped Matrix NNReal ENNReal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ}
  {f : (X → ℝ) → Y → ℝ} {r η d g : ℝ} {t : ℝ≥0}
  {V : (X → ℝ) → ℝ} {z y : X → ℝ}

def gaussianPrefactor (I : Type) [Fintype I] (t : ℝ≥0) :=
  (√(2 * Real.pi * t))⁻¹ ^ Fintype.card I

def normalRatio (L : Matrix Y X ℝ) (t : ℝ≥0) (z : X → ℝ) :=
  gaussianPrefactor Y t / gaussianPrefactor X t *
    exp (mass ((1-flatProjection L) *ᵥ z) / (2 * t))

def sliceWeight (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ) (t : ℝ≥0)
    (V : (X → ℝ) → ℝ) (z : X → ℝ) :=
  normalRatio L t z * (levelWeight L (normal L) f z * V z)

def sliceValue (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ) (r d : ℝ) (t : ℝ≥0)
    (V : (X → ℝ) → ℝ) (a : Y → ℝ) :=
  ∫ y, rectExtend L (normal L) f r d (sliceWeight L f t V) (fiberPoint L a y) ∂Shell.law X t

theorem prefactor_pos (I : Type) [Fintype I] (ht : t ≠ 0) : 0 < gaussianPrefactor I t := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  unfold gaussianPrefactor
  positivity

theorem normalRatio_pos (L : Matrix Y X ℝ) (ht : t ≠ 0) (z : X → ℝ) :
    0 < normalRatio L t z :=
  mul_pos (div_pos (prefactor_pos Y ht) (prefactor_pos X ht)) (exp_pos _)

theorem normalRatio_continuous (L : Matrix Y X ℝ) (t : ℝ≥0) :
    Continuous (normalRatio L t) := by
  have he : Continuous (mass (X := X)) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
  exact continuous_const.mul
    (Real.continuous_exp.comp ((he.comp (mulVec_continuous (1-flatProjection L))).div_const _))

theorem normalRatio_cancel (right : L * normal L = 1) (ht : t ≠ 0)
    (he : (1-flatProjection L) *ᵥ z = (1-flatProjection L) *ᵥ y) :
    Shell.density t y * normalRatio L t z = normalFactor L t y := by
  have hh := (flat_orthogonal L (normal L) right y).2
  have hp := prefactor_pos X ht
  rw [Shell.density_eq,normalRatio,he,normalFactor,normalEnergy]
  change gaussianPrefactor X t * exp (-(2 * (t:ℝ))⁻¹ * mass y) *
    (gaussianPrefactor Y t / gaussianPrefactor X t * _) = gaussianPrefactor Y t * _
  rw [mul_mul_mul_comm,mul_div_cancel₀ _ hp.ne',← Real.exp_add,hh]
  congr 2
  ring

structure SliceTest (d : ℝ) (V : (X → ℝ) → ℝ) : Prop where
  continuous : Continuous V
  nonneg : ∀ z, ‖z‖ < d → 0 ≤ V z
  vanish : ∀ z, d/2 ≤ ‖z‖ → V z = 0

theorem SliceTest.zero (hv : SliceTest d V) (L : Matrix Y X ℝ) (f : (X → ℝ) → Y → ℝ)
    (t : ℝ≥0) (z : X → ℝ) (hz : d/2 ≤ ‖z‖) : sliceWeight L f t V z = 0 := by
  rw [sliceWeight,hv.vanish z hz,mul_zero,mul_zero]

namespace LevelChart
variable (h : LevelChart p L (normal L) f r η)
include h

theorem adjusted (hd : d ≤ r) (hv : SliceTest d V) (t : ℝ≥0) :
    ContinuousOn (sliceWeight L f t V) (ball 0 d) := by
  have hj : ContinuousOn (levelWeight L (normal L) f) (ball 0 d) :=
    fun _ hz => (h.weight_smooth ((mem_ball_zero_iff.mp hz).le.trans hd) 0).continuousAt.continuousWithinAt
  exact (normalRatio_continuous L t).continuousOn.mul (hj.mul hv.continuous.continuousOn)

theorem slice_weight_nonneg (hd : d ≤ r) (hv : SliceTest d V)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (ht : t ≠ 0) (hz : ‖z‖ < d) :
    0 ≤ sliceWeight L f t V z :=
  mul_nonneg (normalRatio_pos L ht z).le
    (mul_nonneg (h.weight_pos hG hg (hz.le.trans hd)).le (hv.nonneg _ hz))

theorem slice_continuous (hp : 0 < d) (hd : d ≤ r) (hv : SliceTest d V) (t : ℝ≥0) :
    Continuous (sliceValue L f r d t V) := by
  have hc := h.extend_continuous hp hd (h.adjusted hd hv t) (hv.zero L f t)
  obtain ⟨M,hM⟩ := h.extend_bound hp hd (h.adjusted hd hv t) (hv.zero L f t)
  apply continuous_iff_continuousAt.mpr
  intro a
  have hn : Continuous (normal L).mulVec :=
    (Matrix.toLin' (normal L)).continuous_of_finiteDimensional
  apply continuousAt_of_dominated (bound := fun _ => M)
  · exact Filter.Eventually.of_forall fun _ =>
      (hc.comp ((mulVec_continuous (1-flatProjection L)).add continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => ae_of_all _ fun _ => hM _
  · exact integrable_const _
  exact ae_of_all _ fun _ => (hc.comp (continuous_const.add hn)).continuousAt

end LevelChart
end KS.Decay
