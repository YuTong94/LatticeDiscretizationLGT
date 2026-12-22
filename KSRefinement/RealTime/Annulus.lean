import KSRefinement.RealTime.Grid

/-!
# Propagation towards a tangent boundary

The inner circle is small in modulus and the outer circle has the
global bound. Divide by a power of the centered coordinate on the
annulus to interpolate the two bounds.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Set Metric Filter Topology

theorem annulus {f : ℂ → ℂ} {c w : ℂ} {s R B M : ℝ} {k : ℕ}
    (hs : 0 < s) (hm : 0 ≤ M) (hk : (R/s)^k ≤ exp B)
    (ha : DifferentiableOn ℂ f (closedBall c R)) (hb : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M)
    (hl : ∀ z ∈ closedBall c s, ‖f z‖ ≤ M * exp (-B))
    (hw : dist w c ∈ Icc s R) : ‖f w‖ ≤ M * (dist w c/R)^k := by
  have hr := hs.trans_le (hw.1.trans hw.2)
  let U := {z : ℂ | dist z c ∈ Icc s R}
  have hcont : Continuous (fun z : ℂ => dist z c) := continuous_id.dist continuous_const
  have hclosed : IsClosed U := isClosed_Icc.preimage hcont
  have sub : U ⊆ closedBall c R := fun _ h => mem_closedBall.mpr h.2
  let g := fun z => f z / (z-c)^k
  have hg : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    rw [hclosed.closure_eq]
    exact (ha.mono sub).div (d := fun z => (z-c)^k) (by fun_prop)
      (fun z h => pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp (hs.trans_le h.1))))
  have edge (z : ℂ) (hz : z ∈ frontier U) : ‖g z‖ ≤ M/R^k := by
    have hy := hclosed.frontier_subset hz
    have hy' : dist z c ∈ Icc s R := hy
    unfold g
    rw [norm_div,norm_pow,← dist_eq_norm_sub]
    rcases hy'.2.eq_or_lt with h|h
    · rw [h]
      exact div_le_div_of_nonneg_right (hb z (sub hy)) (by positivity)
    rcases hy'.1.eq_or_lt with he|he
    · have hl' := hl z (mem_closedBall.mpr he.ge)
      rw [← he,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_pow,div_le_iff₀ (by positivity)] at hk
      refine (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ R^k)).trans ?_
      rw [exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hk hm).trans_eq (by ring)
    have hn : z ∈ interior U := by
      refine mem_interior_iff_mem_nhds.mpr ?_
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds he h)]
        with x hx using Ioo_subset_Icc_self hx
    exact (hz.2 hn).elim
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset sub)
    hg edge (subset_closure (show w ∈ U from hw))
  have hw' := hs.trans_le hw.1
  unfold g at h
  rw [norm_div,norm_pow,← dist_eq_norm_sub,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by rw [div_pow]; ring)

end KS.RealTime.Sampling
