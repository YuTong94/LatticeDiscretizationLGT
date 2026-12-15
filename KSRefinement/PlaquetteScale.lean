import KSRefinement.GaussianFace

/-!
# Choice of patch radius, Taylor tolerance and curvature threshold

These choices occur in that order. The patch radius is a number of
coarse cells. The link bound may grow linearly with it.
-/
noncomputable section
namespace KS.Flat
open Axial Real Filter Topology
open scoped Classical

variable {D C η ε u R δ : ℝ}

theorem comparison_radius (hη : 0 < η) (C D : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 10 ≤ n ∧ ∃ t : ℝ, 0 < t ∧
      12*C*(t+exp (-η*(n:ℝ)))*(D*(4*n)) ≤ ε/2 := by
  have ht : Tendsto (fun n : ℕ => (12*C*D*4)*((n:ℝ)*exp (-η*(n:ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.rpow_one,mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 η hη).comp
        tendsto_natCast_atTop_atTop).const_mul (12*C*D*4)
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop (10:ℕ)).and
    (ht.eventually (ge_mem_nhds (by positivity : 0 < ε/4)))).exists
  obtain ⟨t,ht',ht''⟩ := small_product (by positivity : 0 < ε/4) (12*C*(D*(4*n)))
  exact ⟨n,hn,t,ht',by linarith only [h,ht'']⟩

theorem small_factor (D : ℝ) (hu : 0 < u) : ∀ᶠ δ : ℝ in 𝓝[>] 0, D*δ < u := by
  have ht : Tendsto (fun δ : ℝ => D*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul D
  exact ht.eventually (gt_mem_nhds hu)

theorem small_square (C D : ℝ) (hu : 0 < u) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, C*(D*δ)^2 ≤ u*δ := by
  filter_upwards [small_factor (C*D^2) hu,self_mem_nhdsWithin] with δ h hd
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h.le (le_of_lt hd))

structure PatchAllowance (R d δ u ε : ℝ) : Prop where
  tolerance : d ≤ u
  chart : 4*(4*d) < Chart.width/4
  chord : 8*R*δ < Chart.width/4
  angle : coordCost*(8*R*δ) < logRadius
  cost : 4*Axial.logCost*(4*(8*R*δ))^2 ≤ δ
  error : 12*Axial.logCost*(4*(4*d))^2 ≤ ε/2*δ

theorem patch_allowance (R D : ℝ) (hu : 0 < u) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, PatchAllowance R (D*R*δ) δ u ε := by
  have hw : 0 < Chart.width/4 := by have := Chart.width_pos; positivity
  filter_upwards [small_factor (D*R) hu,small_factor (4*(4*(D*R))) hw,
    small_factor (8*R) hw,small_factor (coordCost*(8*R)) logRadius_pos,
    small_square (4*Axial.logCost) (4*(8*R)) zero_lt_one,
    small_square (12*Axial.logCost) (4*(4*(D*R))) (half_pos he)] with δ ht hc hh ha h h'
  exact ⟨ht.le,by simpa only [mul_assoc] using hc,hh,by simpa only [mul_assoc] using ha,
    by simpa only [mul_assoc,one_mul] using h,by simpa only [mul_assoc] using h'⟩

end KS.Flat
