import KSRefinement.RealTime.SamplePropagation
import KSRefinement.Rate

/-!
# The two errors in the vector approximation

Round a regulator of order N^(-1/2) to the grid. Propagation produces
exponential decay in √N. The slower term comes from the one-loop time
modulus at twice the regulator.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Filter Topology
variable {r T d u₀ : ℝ}

def boundaryRate (d : ℝ) := d*(1/4:ℝ)^kappa

theorem boundaryRate_pos (hd : 0 < d) : 0 < boundaryRate d := by
  unfold boundaryRate
  positivity

theorem sample_scale (hr : 0 < r) (ht : 0 ≤ T) (hd : 0 < d) (hu₀ : 0 < u₀) :
    ∀ᶠ x : ℝ in atTop, 64 ≤ innerRate r T*x ∧
      ∀ δ : ℝ, 0 < δ → x*δ ≤ 1 → ∃ k : ℕ, let u := k*δ
        0 < u ∧ u ≤ r ∧ 2*u ≤ u₀ ∧
        exp (-(rate r T*x*u)) ≤ modulus (boundaryRate d) (log x) ∧
        modulus d (-log (2*u)) ≤ modulus (boundaryRate d) (log x) := by
  have h₀ := innerRate_pos hr ht
  have h₁ := rate_pos hr ht
  have hd' := boundaryRate_pos hd
  have hlim := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (64/innerRate r T),
    hlim.eventually (ge_mem_nhds (half_pos hr)),
    hlim.eventually (ge_mem_nhds (by positivity : 0 < u₀/4)),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4*log 4)),
    (isLittleO_log_rpow_rpow_atTop kappa (by norm_num : (0:ℝ) < 1/2)).bound
      (div_pos h₁ hd')] with x hx hn hs ht' hlog he
  refine ⟨by linarith only [(div_le_iff₀ h₀).mp hn],?_⟩
  intro δ hδ hf
  have hx' := zero_lt_one.trans_le hx
  let y := x^(-(1/2):ℝ)
  have hy : 0 < y := by unfold y; positivity
  have hδ' : δ ≤ y := by
    have h : δ ≤ x⁻¹ := by rw [← one_div,le_div_iff₀ hx',mul_comm]; exact hf
    exact h.trans (by rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hx (by norm_num))
  obtain ⟨_,⟨k,rfl⟩,_,hk,hl⟩ := grid_floor hδ (show 0 ≤ 2*y by positivity)
  have hlo : y ≤ k*δ := by linarith
  have hu := hy.trans_le hlo
  change y ≤ r/2 at hs
  change y ≤ u₀/4 at ht'
  refine ⟨k,hu,by linarith,by linarith,?_,?_⟩
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (log_nonneg hx) _),
      abs_of_nonneg (rpow_nonneg hx'.le _),div_mul_eq_mul_div,le_div_iff₀ hd'] at he
    have hxy : x^(1/2:ℝ) = x*y := by
      unfold y
      rw [show -(1/2:ℝ) = 1/2-1 by norm_num,rpow_sub_one hx'.ne',mul_div_cancel₀ _ hx'.ne']
    rw [hxy] at he
    rw [modulus,exp_le_exp]
    linarith only [he,mul_le_mul_of_nonneg_left hlo (show 0 ≤ rate r T*x by positivity)]
  have h : (1/4:ℝ)*log x ≤ -log (2*(k*δ)) := by
    have hh := log_le_log (by positivity) (show 2*(k*δ) ≤ 4*y by linarith)
    rw [log_mul (by norm_num : (4:ℝ) ≠ 0) hy.ne',show log y = _ from log_rpow hx' (-(1/2))] at hh
    linarith only [hlog,hh]
  have hb := rpow_le_rpow (mul_nonneg (by norm_num) (log_nonneg hx)) h kappa_pos.le
  rw [mul_rpow (by norm_num) (log_nonneg hx)] at hb
  unfold modulus boundaryRate
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hb hd.le])

end KS.RealTime.Sampling
