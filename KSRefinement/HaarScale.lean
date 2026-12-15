import KSRefinement.HaarPolarMass

/-!
# Exact normalization of the exponential chart for probability Haar measure
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric Real Filter Topology
open scoped Classical ENNReal
set_option synthInstance.maxSize 2048

namespace Polar
variable {d : ℝ}

private theorem center_le (h : LinkBox d) {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : ∀ {ρ a b : ℝ}, 0 < ρ → ρ ≤ d → 0 < a → a ≤ b →
      (∫ z in Ioc a b ×ˢ ball 0 ρ, f z) = ∫ z in Ioc a b ×ˢ ball 0 ρ, g z) :
    f center ≤ g center := by
  by_contra! hu
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hg hf).mem_nhds hu)
  let ρ := min d (ε/2)
  have hr : 0 < ρ := lt_min h.pos (by positivity)
  have hρ : ρ < ε := (min_le_right ..).trans_lt (half_lt_self hε)
  let S := Ioc (1:ℝ) (1+ρ) ×ˢ ball (0:Color) ρ
  have hs : MeasurableSet S := measurableSet_Ioc.prod measurableSet_ball
  have hp : ∀ x ∈ S, 0 < f x - g x := by
    intro x hx
    apply sub_pos.mpr
    apply hb
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(mem_ball.mp hx.2).trans hρ⟩
    change dist (x.1) (1:ℝ) < ε
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hx.1.1)]
    linarith only [hx.1.2,hρ]
  have hint (F : Space → ℝ) (hh : Continuous F) : IntegrableOn F S volume :=
    (hh.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hv : 0 < volume S := by
    change 0 < (volume.prod (volume : Measure Color)) S
    unfold S
    rw [Measure.prod_prod]
    refine ENNReal.mul_pos ?_ (measure_ball_pos volume _ hr).ne'
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith only [hr])
  have hi : 0 < ∫ z in S, f z - g z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hs (fun x hx => (hp x hx).le))
      ((hint f hf).sub (hint g hg))]
    exact hv.trans_le (measure_mono fun x hx => ⟨(hp x hx).ne',hx⟩)
  rw [integral_sub (hint f hf) (hint g hg)] at hi
  exact (ne_of_gt (sub_pos.mp hi)) (he hr (min_le_left ..) zero_lt_one (by
    exact le_add_of_nonneg_right hr.le))

theorem center_eq (h : LinkBox d) : jac center = density d center :=
  le_antisymm (center_le h jac_continuous (continuous_density d) (box_integrals h))
    (center_le h (continuous_density d) jac_continuous
      (fun hr hx ha hb => (box_integrals h hr hx ha hb).symm))

end Polar

/-- The volume of the group for the Casimir metric is 16π². The value
of the probability density at the center is its reciprocal in every chart. -/
theorem LinkBox.scale_exact {d : ℝ} (h : LinkBox d) :
    linkScale d = (16*π^2)⁻¹ := by
  have hs := Polar.center_eq h
  rw [Polar.jac_center,Polar.density,Polar.center] at hs
  simp only [one_pow,mul_one,haarJac_zero] at hs
  rw [← one_div,eq_div_iff (by positivity)]
  linarith only [hs]

end KS.Cube
