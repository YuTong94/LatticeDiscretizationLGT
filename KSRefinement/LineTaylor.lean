import KSRefinement.DerivativeEnvelope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Recovering the actual second derivative from a cubic error
-/
noncomputable section
namespace KS.Smooth
open Filter Topology

variable {f : ℝ → ℝ} {a C : ℝ}

theorem quadratic_limit (h : ∀ᶠ t in 𝓝 (0:ℝ), |f t - t^2*a| ≤ C*|t|^3) :
    Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 a) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht : Tendsto (fun t : ℝ => C*|t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (s := {(0:ℝ)}ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0))).abs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  have hp : 0 < |t| := abs_pos.mpr (show t ≠ 0 from hne)
  have he : f t / t^2 - a = (f t - t^2*a) / t^2 := by
    have hn : t ≠ 0 := hne
    field_simp
  rw [Real.norm_eq_abs,he,abs_div,abs_pow, div_le_iff₀ (by positivity)]
  exact ht.trans_eq (by ring)

theorem peano_two (hf : ContDiffAt ℝ 2 f 0) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    Tendsto (fun t => f t / t^2) (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0 / 2)) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (by simp))
  let s := Metric.ball (0:ℝ) r
  have hs : (0:ℝ) ∈ s := Metric.mem_ball_self hr
  have hd : ContDiffOn ℝ ((2:ℕ) : WithTop ℕ∞) f s := fun y hy => (h hy).contDiffWithinAt
  have he := Real.taylor_tendsto (convex_ball 0 r) hs hd
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at he
  have hi (j : ℕ) : iteratedDerivWithin j f s 0 = iteratedDeriv j f 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_of_isOpen j Metric.isOpen_ball hs]
  have ht (t : ℝ) : taylorWithinEval f 2 s 0 t = t^2 * (deriv (deriv f) 0 / 2) := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hi, hi,
      iteratedDeriv_succ (n := 1), iteratedDeriv_one, h₀,h₁]
    norm_num
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero := (he.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).norm
  rw [norm_zero] at hzero
  refine hzero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  change ‖(f t - taylorWithinEval f 2 s 0 t) / (t-0)^2‖ = ‖f t / t^2 - _‖
  rw [ht,sub_zero]
  congr 1
  rw [sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]

theorem quadratic_line (hf : ContDiffAt ℝ 2 f 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), |f t - t^2*a| ≤ C*|t|^3) :
    f 0 = 0 ∧ deriv f 0 = 0 ∧ deriv (deriv f) 0 = 2*a := by
  have hz : f 0 = 0 := by simpa using h.self_of_nhds
  have hl := quadratic_limit h
  have hd : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    have he := hl.mul ht
    rw [mul_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : t ≠ 0 := ht'
    simp only [smul_eq_mul,zero_add,hz,sub_zero]
    field_simp
    ring
  refine ⟨hz,hd.deriv,?_⟩
  linarith only [tendsto_nhds_unique hl (peano_two hf hz hd.deriv)]

end KS.Smooth
