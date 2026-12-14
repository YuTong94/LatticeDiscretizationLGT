import KSRefinement.Rate

/-!
# Side conditions and the polynomial part of the comparison

The upper time cutoff in (H2) is checked uniformly over the random M.
The total variation cost alone has the stronger order (a/L)^(1/32).
-/

noncomputable section
namespace KS
open Real Filter

/-- The condition on δ=b^(1/10), with b in units of the spatial period. -/
def TimeWindow (A c y z : ℝ) (k : ℕ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → M ≤ A * exp (10*z) →
    (exp (-y))^2 ≤ exp (-y/10) ∧ exp (-y/10) * (1 + M)^k ≤ c

theorem time_window {A c K T : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, Scales x y z K T → TimeWindow A c y z k := by
  have hpos : 0 < (1:ℝ) / (1 + k) := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1280*((k:ℝ)*log (1+A) - log c)),
    log_eventually_le hpos] with x hx hlarge hlog y z hs M hlo hhi
  have hy := hs.coarse
  have hz : 0 ≤ z := (div_nonneg (log_nonneg hx) (by norm_num : (0:ℝ) ≤ 100000000)).trans hs.lower
  have hu : (k:ℝ) * log x ≤ x := by
    rw [one_div, inv_mul_eq_div] at hlog
    linarith [(le_div_iff₀ (show 0 < 1+(k:ℝ) by positivity)).mp hlog, log_nonneg hx]
  have hm : 1 + M ≤ (1 + A) * exp (10*z) := by
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_exp (by linarith)) hhi
  constructor
  · rw [sq, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · have h : 0 < 1 + M := by linarith
    apply (log_le_log_iff (by positivity) hc).mp
    rw [log_mul (exp_pos _).ne' (pow_pos h _).ne', log_exp, log_pow]
    have h₂ := Real.log_le_log h hm
    rw [Real.log_mul (by linarith : (1:ℝ)+A ≠ 0) (exp_pos _).ne', log_exp] at h₂
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_left hs.upper (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- Evaluate the three deterministic error terms in (H2) exactly. -/
theorem h2_powers (y : ℝ) :
    let b := exp (-y)
    let δ := exp (-y/10)
    δ ^ (17/100:ℝ) = exp (-17*y/1000) ∧
    b * δ ^ (-53/100:ℝ) = exp (-947*y/1000) ∧
    b^2 * δ ^ (-1265/1000:ℝ) = exp (-18735*y/10000) := by
  dsimp
  simp only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, sq, ← Real.exp_add]
  exact ⟨by congr 1; ring, by congr 1; ring, by congr 1; ring⟩

/-- The rare term at the common grid is bounded by the desired power. -/
theorem rare_polynomial {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ y, x/64 ≤ y → rare c y ≤ exp (-x/32) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (-25600*log (32*c)),
    log_eventually_le (show (0:ℝ) < 1/25600 by norm_num)] with x hx hlarge hlog y hy
  have ht : x/(32*c) ≤ exp (y/200) := by
    apply (Real.log_le_iff_le_exp (by positivity : 0 < x/(32*c))).mp
    rw [Real.log_div hx.ne' (by positivity)]
    linarith
  apply exp_le_exp.mpr
  linarith [(div_le_iff₀ (by positivity : 0 < 32*c)).mp ht]

theorem law_polynomial {A C c K T : ℝ} (hA : 1 ≤ A) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, Scales x y z K T →
      lawCost A C c x y ≤ (4*A*(1+C)+2) * exp (-x/32) := by
  filter_upwards [rare_polynomial hc, eventually_ge_atTop (0:ℝ)] with x h hx y z hs
  have h₁ : exp (-2*y) ≤ exp (-x/32) := exp_le_exp.mpr (by linarith [hs.coarse])
  have h₂ : exp (4*y-(x-y)/8) ≤ exp (-x/32) := exp_le_exp.mpr (by linarith [hs.fine])
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hC.le))
    (show 0 ≤ A by linarith)
  unfold lawCost logCost
  linarith [h y hs.coarse]

theorem terminal_divisibility (N j : ℕ) (hj : 5 ≤ j) : 32 ∣ N * 2 ^ j := by
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hj) _

end KS
