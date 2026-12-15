import KSRefinement.MovingHaar
import KSRefinement.OpenApproximation

/-!
# The zero-slice integral as a positive functional of a link weight

The explicit integral includes the cutoff, the two determinants,
the auxiliary Gaussian and the ratio of the input and output Haar
densities. Its domain is independent of the weight.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric Decay
open scoped ENNReal NNReal Matrix

variable {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I × Fin 3 → Z}
  {L : Matrix (J × Fin 3) (I × Fin 3) ℝ}
  {f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ} {V : (I → SU2) → ℝ}
  {r d g η : ℝ} {t : ℝ≥0}

def fiberBox (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (d : ℝ) :=
  sliceSet L f (ball 0 d) 0 univ 0

def fiberWeight (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) (t : ℝ≥0)
    (V : (I → SU2) → ℝ) (y : I × Fin 3 → ℝ) :=
  let z := levelMap L (normal L) f r y
  ENNReal.ofReal (normalFactor L t y * levelWeight L (normal L) f z) *
    ENNReal.ofReal (inputTest A d V z)

def fiberContent (A : I → SU2) (L : Matrix (J × Fin 3) (I × Fin 3) ℝ)
    (f : (I × Fin 3 → ℝ) → J × Fin 3 → ℝ) (r d : ℝ) (t : ℝ≥0)
    (V : (I → SU2) → ℝ) :=
  ENNReal.ofReal (linkScale d ^ Fintype.card J)⁻¹ *
    ∫⁻ y in fiberBox L f d, fiberWeight A L f r d t V y

theorem fiber_center (h : LevelChart p L (normal L) f r η)
    (hG : Gap g (L*Lᵀ)) (hg : 0 < g) (hd : LinkBox d) (hr : d ≤ r) (ht : t ≠ 0)
    (A : I → SU2) (hc : Continuous V) (hv : ∀ u, 0 ≤ V u) :
    centerValue A L f r d d t V = fiberContent A L f r d t V := by
  have he := h.slice_integral hd.pos hr (input_test hd A hc hv) hG hg ht 0 0
  rw [centerValue,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr
    (pow_nonneg hd.scale_pos.le _)),he,fiberContent,fiberBox]
  simp only [slice_zero,fiberWeight]

theorem fiberBox_measurable (h : LevelChart p L (normal L) f r η) (hr : d ≤ r) :
    MeasurableSet (fiberBox L f d) :=
  h.measurable_slice measurableSet_ball (fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hr)
    0 MeasurableSet.univ 0

theorem fiberBox_inside (h : LevelChart p L (normal L) f r η) (hr : d ≤ r)
    {y : I × Fin 3 → ℝ} (hy : y ∈ fiberBox L f d) :
    ‖levelMap L (normal L) f r y‖ < d := by
  have hs := h.fiber_read (s := ball 0 d) (fun _ hz => (mem_ball_zero_iff.mp hz).le.trans hr)
    (a := 0) (y := y) hy.2
  rw [← slice_zero]
  exact mem_ball_zero_iff.mp hs.1

theorem fiberMap_continuous (h : LevelChart p L (normal L) f r η) (hr : d ≤ r) :
    ContinuousOn (levelMap L (normal L) f r) (fiberBox L f d) := by
  have hu := h.inverse_continuous (s := ball 0 d) fun _ hz =>
    (mem_ball_zero_iff.mp hz).le.trans hr
  have hp : Continuous (fiberPoint L 0) :=
    (mulVec_continuous (1-flatProjection L)).add continuous_const
  have he : levelMap L (normal L) f r = unrectify L (normal L) f r ∘ fiberPoint L 0 :=
    funext fun y => (slice_zero _ _ _ y).symm
  rw [he]
  exact hu.comp hp.continuousOn fun _ hy => hy.2

theorem fiberWeight_continuous (h : LevelChart p L (normal L) f r η) (hr : d ≤ r)
    (t : ℝ≥0) (A : I → SU2) (hv : Continuous V) :
    ContinuousOn (fiberWeight A L f r d t V) (fiberBox L f d) := by
  have hv' : Continuous (inputTest A d V) := by
    have hh : Continuous (innerCut (X := I × Fin 3) d) := by unfold innerCut; fun_prop
    exact hh.mul ((arrayJac_smooth d 0).continuous.mul (hv.comp (linksAt_continuous A)))
  have hp : Continuous (normalFactor L t) := by
    have he : Continuous (mass (X := I × Fin 3)) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
    exact continuous_const.mul (Real.continuous_exp.comp
      (((he.comp (mulVec_continuous (flatProjection L))).div_const 2).neg.div_const _))
  intro y hy
  have hc := fiberMap_continuous h hr y hy
  have hn := (h.weight_smooth ((fiberBox_inside h hr hy).le.trans hr) 0).continuousAt
  exact ENNReal.Tendsto.mul (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hp.continuousWithinAt.mul (hn.comp_continuousWithinAt hc))) (Or.inr ENNReal.ofReal_ne_top)
    (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (hv'.continuousAt.comp_continuousWithinAt hc)) (Or.inr ENNReal.ofReal_ne_top)

end KS.Cube
