import KSRefinement.RowVelocity
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth parameter dependence of the weighted segment integral

For fixed volume, compactness provides a dominating bound for each
differentiation. The quantitative estimates on the resulting integrals
are separate and use weighted sums instead of compactness.
-/
noncomputable section
namespace KS.Flat
open MeasureTheory Metric Set Filter Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ → ℝ} {g : E → F} {x v : E} {a : ℝ}

def segmentIntegral (p : ℝ → ℝ) (g : E → F) (x v : E) :=
  ∫ t in (0:ℝ)..1, p t • g (x+t • v)

omit [ProperSpace E] in
theorem segment_integrable (hp : Continuous p) (hx : ‖x‖ ≤ a) (hv : ‖v‖ ≤ a)
    (hg : ∀ z, ‖z‖ ≤ 2*a → ContinuousAt g z) :
    IntervalIntegrable (fun t : ℝ => p t • g (x+t • v)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have ht' : ‖x + t • v‖ ≤ 2*a := by
    have hb : ‖t • v‖ ≤ a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
    linarith [norm_add_le x (t • v),hx]
  exact ((hp.continuousAt).smul ((hg _ ht').comp (f := fun s : ℝ => x+s • v)
    (continuousAt_const.add (continuousAt_id.smul continuousAt_const)))).continuousWithinAt

theorem segment_derivative (hp : Continuous p) (hx : ‖x‖ ≤ a) (hv : ‖v‖ < a)
    (hg : ∀ z, ‖z‖ ≤ 2*a → ContDiffAt ℝ 1 g z) :
    HasFDerivAt (segmentIntegral p g x)
      (segmentIntegral (fun t => p t*t) (fderiv ℝ g) x v) v := by
  let q (t : ℝ) := p t*t
  have hq : Continuous q := hp.mul continuous_id
  have hd (z : E) (hz : ‖z‖ ≤ 2*a) : ContinuousAt (fderiv ℝ g) z :=
    ((hg z hz).fderiv_right (m := 0) (by simp)).continuousAt
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : E) (hw : ‖w‖ ≤ a) : ‖x+t • w‖ ≤ 2*a := by
    have hb : ‖t • w‖ ≤ a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
    linarith [norm_add_le x (t • w),hx]
  let K := Icc (0:ℝ) 1 ×ˢ closedBall (0:E) a
  have hc : ContinuousOn (fun z : ℝ × E => q z.1 • fderiv ℝ g (x+z.1 • z.2)) K := by
    intro z hz
    have ht := hb z.1 hz.1 z.2 (mem_closedBall_zero_iff.mp hz.2)
    exact ((hq.continuousAt.comp continuousAt_fst).smul ((hd _ ht).comp (f := fun y : ℝ × E => x+y.1 • y.2)
      (continuousAt_const.add (continuousAt_fst.smul continuousAt_snd)))).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  have hw (w : E) (h : w ∈ ball v (a-‖v‖)) : ‖w‖ ≤ a := by
    rw [mem_ball,dist_eq_norm] at h
    linarith [norm_sub_norm_le w v]
  have hm (w : E) (h : ‖w‖ ≤ a) :=
    segment_integrable hp hx h (fun z hz => (hg z hz).continuousAt)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (μ := volume) (bound := fun _ => C)
    (F := fun w t => p t • g (x+t • w)) (F' := fun w t => q t • fderiv ℝ g (x+t • w))
    (ball_mem_nhds v (sub_pos.mpr hv)) ?_ (hm v hv.le)
    (segment_integrable hq hx hv.le hd).def'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_
  · filter_upwards [ball_mem_nhds v (sub_pos.mpr hv)] with w h
    exact (hm w (hw w h)).def'.aestronglyMeasurable
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro w h
    exact hC (t,w) ⟨Ioc_subset_Icc_self ht,mem_closedBall_zero_iff.mpr (hw w h)⟩
  · rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro w h
    have ha := ((hg _ (hb t (Ioc_subset_Icc_self ht) w (hw w h))).differentiableAt
      (by simp)).hasFDerivAt
    have hf := (ha.comp w (((hasFDerivAt_id (𝕜 := ℝ) w).fun_const_smul t).const_add x)).fun_const_smul (p t)
    convert! hf using 1
    ext u
    simp [q,smul_smul]

theorem segment_smooth (hp : Continuous p) (hx : ‖x‖ ≤ a) (hv : ‖v‖ < a)
    (hg : ∀ z, ‖z‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n g z) (n : ℕ) :
    ContDiffAt ℝ n (segmentIntegral p g x) v := by
  have hm : ball (0:E) a ∈ 𝓝 v := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)
  induction n generalizing F p with
  | zero =>
    refine contDiffAt_zero.mpr ⟨_,hm,fun w hw => ?_⟩
    exact (segment_derivative hp hx (mem_ball_zero_iff.mp hw)
      (fun z hz => hg z hz 1)).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    exact ⟨segmentIntegral (fun t => p t*t) (fderiv ℝ g) x,
      ⟨_,hm,fun w hw => segment_derivative hp hx (mem_ball_zero_iff.mp hw)
        (fun z hz => hg z hz 1)⟩,
      ih (hp.mul continuous_id) (fun z hz m => (hg z hz (m+1)).fderiv_right (by simp))⟩

end KS.Flat
