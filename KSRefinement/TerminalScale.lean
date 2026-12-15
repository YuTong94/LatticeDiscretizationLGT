import KSRefinement.Cutoffs

/-!
# A terminal scale at the endpoint allowed by (L2)

In logarithmic inverse spacings let x denote the microscopic level
and y the common level. Choose the terminal level z just below
(log x - log (10000 B)) / 10000000. The extra constant in the logarithm
keeps the stability loss below x / 10000 even after dyadic rounding.
-/
noncomputable section
namespace KS.TerminalScale
open Real Filter

variable {A B q K x y z : ℝ}

def exponent : ℝ := 1 / 2000000000

theorem exponent_pos : 0 < exponent := by norm_num [exponent]
theorem exponent_lt_one : exponent < 1 := by norm_num [exponent]

private theorem log_mul_small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, a * log x ≤ b*x := by
  filter_upwards [log_eventually_le (div_pos hb ha)] with x h
  rwa [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm (log x)] at h

/-- The early-time restriction is valid throughout the larger range
0 ≤ z ≤ log x. Its exponent need not be fixed for this calculation. -/
theorem window (hA : 1 ≤ A) (hq : 0 < q) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ y z, x/64 ≤ y → 0 ≤ z → z ≤ log x → TimeWindow A q y z k := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1280*((k:ℝ)*log (1+A) - log q)),
    log_mul_small (show 0 < 10*(1+(k:ℝ)) by positivity)
      (show (0:ℝ) < 1/1280 by norm_num)] with x hx hlarge hlog y z hy hz hu M hlo hhi
  have hm : 1 + M ≤ (1+A) * exp (10*z) := by
    rw [add_mul,one_mul]
    exact add_le_add (Real.one_le_exp (by linarith)) hhi
  constructor
  · rw [sq,← exp_add]
    exact exp_le_exp.mpr (by linarith)
  · have h : 0 < 1 + M := by linarith
    apply (log_le_log_iff (by positivity) hq).mp
    rw [log_mul (exp_pos _).ne' (pow_pos h _).ne',log_exp,log_pow]
    have h₂ := Real.log_le_log h hm
    rw [Real.log_mul (by linarith : (1:ℝ)+A ≠ 0) (exp_pos _).ne',log_exp] at h₂
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k : (0:ℝ) ≤ k),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k : (0:ℝ) ≤ k),log_nonneg hx]

def shift (B : ℝ) (k : ℕ) : ℝ :=
  log (10000*B) / 10000000 + k * log 2

def rate (q B : ℝ) (k : ℕ) : ℝ :=
  q * exp (-(shift B k) / 200)

theorem rate_pos (hq : 0 < q) (B : ℝ) (k : ℕ) : 0 < rate q B k :=
  mul_pos hq (exp_pos _)

/-- Rounding costs at most a fixed multiplicative factor in the rate. -/
theorem rare_bound (hx : 0 < x) (hq : 0 < q) (B : ℝ) (k : ℕ)
    (hz : log x / 10000000 - shift B k ≤ z) :
    rare q z ≤ exp (-rate q B k * x^exponent) := by
  apply exp_le_exp.mpr
  rw [rate,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc,Real.rpow_def_of_pos hx,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold exponent; linarith)) hq.le

theorem stability_bound (hx : 0 < x) (hB : 0 < B)
    (hz : z ≤ (log x - log (10000*B)) / 10000000) :
    B * exp (10000000*z) ≤ x/10000 := by
  have hh : exp (10000000*z) ≤ x / (10000*B) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < x / (10000*B))).mp
    rw [Real.log_div hx.ne' (by positivity)]
    linarith
  linarith [(le_div_iff₀ (by positivity : 0 < 10000*B)).mp hh]

/-- Choose the terminal grid on the hierarchy through any sufficiently
fine common level. Both the lower and upper bounds survive rounding. -/
theorem rounded (N k : ℕ) (hk : 0 < k) (D : ℝ) (hK : 1 ≤ K) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ i, x/64 ≤ level N i →
      ∃ j, Grouped k i j ∧ D ≤ level N j ∧ K * level N j ≤ level N i ∧
        0 ≤ level N j ∧ level N j ≤ log x ∧
        log x / 10000000 - shift B k ≤ level N j ∧
        level N j ≤ (log x - log (10000*B)) / 10000000 := by
  have hp : 0 < K := zero_lt_one.trans_le hK
  filter_upwards [eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually
      (eventually_ge_atTop (10000000 * (max (log N) (max 0 D) + shift B k))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (-log (10000*B))),
    log_mul_small hp (show (0:ℝ) < 1/64 by norm_num)] with x hx hlarge hlog hKx i hi
  let u := log x / 10000000 - shift B k
  have hu : max (log N) (max 0 D) ≤ u := by unfold u; linarith
  have hl : (log x - log (10000*B)) / 10000000 ≤ log x := by
    linarith only [hlog,log_nonneg hx]
  have h₀ : log x ≤ level N i := by
    linarith only [hKx,hi,mul_le_mul_of_nonneg_right hK (log_nonneg hx)]
  have h₁ : u ≤ level N i := by
    unfold u shift
    linarith only [hl,h₀,mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  obtain ⟨j,hj,hlo,hhi⟩ := round_level N i k hk ((le_max_left ..).trans hu) h₁
  have hz : level N j ≤ (log x - log (10000*B)) / 10000000 := by
    unfold u shift at hhi
    linarith only [hhi]
  obtain ⟨hn,hD⟩ := max_le_iff.mp ((le_max_right ..).trans (hu.trans hlo))
  refine ⟨j,hj,hD,?_,hn,hz.trans hl,hlo,hz⟩
  exact (mul_le_mul_of_nonneg_left (hz.trans hl) hp.le).trans (by linarith)

/-- Uniform bounds for both terms of (L2) with the endpoint exponent. -/
theorem estimate (N k : ℕ) (hk : 0 < k) (D : ℝ) (hK : 1 ≤ K)
    (hA : 1 ≤ A) (hB : 0 < B) (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, ∀ i, x/64 ≤ level N i →
      ∃ j, Grouped k i j ∧ D ≤ level N j ∧ K * level N j ≤ level N i ∧
        TimeWindow A q (level N i) (level N j) 1000000 ∧
        exp (-x/32) ≤ exp (-rate q B k * x^exponent) ∧
        obsCost A B q (level N i) (level N j) ≤
          (A+3+2*(1+A*A)) * exp (-rate q B k * x^exponent) := by
  filter_upwards [rounded N k hk D hK B,window hA hq 1000000,
    eventually_gt_atTop (0:ℝ),scaled_power_linear (A := rate q B k)
      exponent_lt_one (show (0:ℝ) < 1/10000 by norm_num)] with x h hwin hx ha i hi
  obtain ⟨j,hj,hD,hs,hz,hu,hlo,hhi⟩ := h i hi
  have hr := rare_bound hx hq B k hlo
  have hg : growth B (level N i) (level N j) ≤ exp (-rate q B k * x^exponent) :=
    exp_le_exp.mpr (by linarith only [stability_bound hx hB hhi,hi,ha,hx])
  refine ⟨j,hj,hD,hs,hwin _ _ hi hz hu,exp_le_exp.mpr (by linarith only [ha,hx]),?_⟩
  unfold obsCost
  linarith only [hr,mul_le_mul_of_nonneg_left hg (show 0 ≤ A+3 by linarith),
    mul_le_mul_of_nonneg_left hr (mul_self_nonneg A)]

end KS.TerminalScale
