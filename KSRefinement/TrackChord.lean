import KSRefinement.TrackKineticGap

/-!
# Cost of the normal part of a chord

The difference of two group-valued paths need not be a tangent
variation. Its radial component is exactly quadratic in the chord.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

private theorem accel_error {q y v z : Quat} (hq : ‖q‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ ≤ 2) (hv : ‖v‖ ≤ 1/32) (hs : |s| ≤ 1/128) :
    ⟪accel s q v z,y-q⟫ + s^2*⟪z,y-q⟫ ≤ (1/64:ℝ) * ‖y-q‖^2 := by
  have hh : ⟪q,y-q⟫ = -‖y-q‖^2 / 2 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm q y,hq,hy]
    ring
  have hl : -2 ≤ ⟪z,q⟫ := by
    have hb := abs_real_inner_le_norm z q
    rw [hq,mul_one] at hb
    exact (abs_le.mp (hb.trans hz)).1
  have hc : (‖v‖^2 - s^2 * ⟪z,q⟫)/2 ≤ 1/64 := by
    have hb : s^2 ≤ (1/128:ℝ)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs _
    linarith only [hb,mul_le_mul_of_nonneg_left hl (sq_nonneg s),
      pow_le_pow_left₀ (norm_nonneg _) hv 2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [accel,project,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_left,real_inner_smul_left,real_inner_smul_left,hq,hh]
  ring

omit [NeZero N] in
theorem Unit.staple_le (h : Unit Q) (e : Link N) (t : Time) : ‖staple Q e t‖ ≤ 2 := by
  simp only [staple,Pi.add_apply,Pi.mul_apply,Pi.star_apply,comp_apply,
    ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.star_apply]
  unfold Unit at h
  exact (norm_add_le _ _).trans (by norm_num [norm_mul,norm_star,h])

theorem radial_error (hu : Unit Q) (hh : Unit H) (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128)
    (t : Time) :
    pairing (acceleration s Q P) (H-Q) t + s^2*pairing (staple Q) (H-Q) t ≤
      (1/64:ℝ) * kinetic (H-Q) t := by
  simp only [pairing_at,innerSum,kinetic_at,at_time,Pi.sub_apply,ContinuousMap.sub_apply,
    mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [acceleration_at]
  exact accel_error (hu e t) (hh e t) (hu.staple_le _ _)
    (((P e).norm_coe_le_norm t).trans ((norm_le_pi_norm _ _).trans hp)) hs

end KS.Microscopic.Path
