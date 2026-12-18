import KSRefinement.Rate

/-!
# Absorption of fixed loop constants on a common hierarchy

For a finite set of loops we can choose the hierarchy before the loop.
The slack in κ lets us absorb the constants into the starting level.
-/
noncomputable section
namespace KS.RealTime
open Real Filter Topology

theorem strengthen_scales {K : ℝ} (D : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, Scales x y z 1 0 → Scales x y z K D := by
  have hk : 0 < K := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100000000*D)),
    log_eventually_le (c := 1/K) (by positivity)] with x hx h hlog y z hs
  rw [one_div,inv_mul_eq_div] at hlog
  refine ⟨by linarith [hs.lower],hs.coarse,hs.fine,hs.lower,hs.upper,?_,hs.order⟩
  linarith [mul_le_mul_of_nonneg_left hs.upper hk.le,(le_div_iff₀ hk).mp hlog,hs.coarse]

theorem observable_decay {A B q : ℝ} (hA : 1 ≤ A) (hB : 0 < B) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, Scales x y z 1 0 → obsCost A B q y z ≤ modulus 1 x := by
  let c := A+3+2*(1+A*A)
  have hc := (tendsto_const_nhds (x := c)).mul (modulus_tendsto zero_lt_one)
  rw [mul_zero] at hc
  filter_upwards [eventually_ge_atTop (1:ℝ),hc.eventually (gt_mem_nhds zero_lt_one),
    scaled_power_le (A := 2) (show kappa < 1/20000000000 by norm_num [kappa]) hq,
    scaled_power_linear (A := B) (show (1/5:ℝ) < 1 by norm_num)
      (show (0:ℝ) < 1/10000 by norm_num),
    scaled_power_linear (A := 2) kappa_lt_one (show (0:ℝ) < 1/10000 by norm_num)]
    with x hx hx' hq' ha hb y z hs
  have hg := growth_le hB hx hs.coarse hs.upper ha hb
  have hr : rare q z ≤ modulus 2 x := by
    have hh : x ^ (1/20000000000:ℝ) ≤ exp (z/200) := by
      rw [rpow_def_of_pos (by linarith : 0 < x)]
      exact exp_le_exp.mpr (by linarith [hs.lower])
    exact exp_le_exp.mpr (by linarith only [hq',mul_le_mul_of_nonneg_left hh hq.le])
  calc
    obsCost A B q y z ≤ c * modulus 2 x := by
      unfold obsCost c
      linarith only [mul_le_mul_of_nonneg_left hg (show 0 ≤ A+3 by linarith),
        hr,mul_le_mul_of_nonneg_left hr (mul_self_nonneg A)]
    _ = c * modulus 1 x * modulus 1 x := by
      rw [mul_assoc,modulus,modulus,← Real.exp_add]
      congr 2
      ring
    _ ≤ modulus 1 x := mul_le_of_le_one_left (exp_pos _).le (le_of_lt hx')

theorem law_decay : ∀ᶠ x : ℝ in atTop, exp (-x/32) ≤ modulus 1 x := by
  filter_upwards [scaled_power_linear (A := 1) kappa_lt_one
    (show (0:ℝ) < 1/32 by norm_num)] with x hx
  exact exp_le_exp.mpr (by linarith)

end KS.RealTime
