import KSRefinement.Scales
import KSRefinement.Tilt

/-!
# The rounded absolute response estimate (Q1)

Rounding upwards in logarithmic scale makes b at most a^(1/64). This
improves the error b^493. The derivative term loses at most s^5, where
s = 2^k is the fixed grouping ratio.
-/

noncomputable section
namespace KS.Response
open Filter Set MeasureTheory Real

theorem grid_bounds {x y : ℝ} {k : ℕ} (hx : log 2 ≤ x) (hl : x/64 ≤ y)
    (hu : y < x/64 + k * log 2) :
    (exp (-x))^(1/64:ℝ) / 2^k ≤ exp (-y) ∧
      exp (-y) ≤ (exp (-x))^(1/64:ℝ) ∧ exp (-x) ≤ 1/2 := by
  rw [← Real.exp_mul, show (2:ℝ)^k = exp (k * log 2) by
    rw [Real.exp_natCast_mul, exp_log (by norm_num)], ← exp_sub]
  refine ⟨exp_le_exp.mpr (by linarith), exp_le_exp.mpr (by linarith), ?_⟩
  rw [exp_neg, one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by norm_num)
    ((log_le_iff_le_exp (by norm_num)).mp hx)

/-- At every sufficiently fine starting level one can round on its own
congruence class, uniformly in the second microscopic cutoff. -/
theorem response_grid (N k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ i, Grouped k n i ∧
      let a := exp (-(level N n))
      let b := exp (-(level N i))
      a^(1/64:ℝ) / 2^k ≤ b ∧ b ≤ a^(1/64:ℝ) ∧ a ≤ 1/2 := by
  filter_upwards [(level_top N).eventually (eventually_ge_atTop (64 * log N)),
    (level_top N).eventually (eventually_ge_atTop (log 2))] with n hn hx
  have hpos : 0 ≤ level N n := (log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hx
  obtain ⟨i,hi,hl,hu⟩ := round_level N n k hk (u := level N n / 64)
    (by linarith) (by linarith)
  refine ⟨i,hi,?_⟩
  exact grid_bounds hx hl hu

variable {a b C s M E D : ℝ}

theorem rounded_power (ha : 0 < a) (ha₁ : a ≤ 1) (hs : 1 ≤ s)
    (hl : a ^ (1 / 64 : ℝ) / s ≤ b) (hu : b ≤ a ^ (1 / 64 : ℝ))
    (hC : 0 ≤ C) (hM : M ≤ C * ((a / b) ^ (1 / 8 : ℝ) / b ^ 4))
    (hE : E ≤ C * b ^ 493) (hD : D ≤ C / a ^ 4) :
    2*M + 4*E/a^5 + 8*a^5*D ≤ 14 * (C*s^5) * a^(31/512:ℝ) := by
  let r := a ^ (1 / 64 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hb := (div_pos hr hs').trans_le hl
  have hc : C ≤ C * s^5 := le_mul_of_one_le_right hC (one_le_pow₀ hs)
  apply power_bound (b := r) ha ha₁ rfl (hC.trans hc)
  · have h₁ : a / b ≤ s * (a / r) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hb hr]
      have e : r ≤ b * s := (div_le_iff₀ hs').mp hl
      nlinarith only [mul_le_mul_of_nonneg_left e ha.le]
    have h₂ : (a / b) ^ (1/8:ℝ) ≤ s * (a / r) ^ (1/8:ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) h₁ (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_
      rw [Real.mul_rpow hs'.le (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1/8:ℝ) ≤ 1))
        (by positivity)
    have h₃ : r^4 ≤ b^4 * s^4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr.le ((div_le_iff₀ hs').mp hl) _
    refine hM.trans ?_
    rw [mul_assoc C, ← mul_div_assoc (s^5)]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul h₂ h₃ (by positivity) (by positivity)).trans_eq (by ring)
  · exact hE.trans (mul_le_mul hc (pow_le_pow_left₀ hb.le hu _) (by positivity) (hC.trans hc))
  · exact hD.trans (div_le_div_of_nonneg_right hc (by positivity))

/-- (Q1) from the trial log approximation and slope estimate on the rounded grid. -/
theorem q1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : ℝ → Measure α}
    {G Φ : α → ℝ → ℝ} {z c : ℝ → ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1/2) (hs : 1 ≤ s)
    (hl : a ^ (1 / 64 : ℝ) / s ≤ b) (hu : b ≤ a ^ (1 / 64 : ℝ))
    (hC : 0 ≤ C) (hM : M ≤ C * ((a / b) ^ (1 / 8 : ℝ) / b ^ 4))
    (hE : E ≤ C * b ^ 493) (hD : D ≤ C / a ^ 4) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hz : Tilt z D) (hg : ∀ᵐ u ∂μ, Tilt (G u) D)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ν x ≠ 0)
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ν x ≪ μ ∧ μ ≪ ν x)
    (hint : ∀ x ∈ Icc (0:ℝ) 1, Integrable (fun u => exp (G u x)) μ)
    (hnorm : ∀ x ∈ Icc (0:ℝ) 1, exp (z x) = ∫ u, exp (G u x) ∂μ)
    (happ : ∀ᵐ u ∂μ, Approximation (G u) c (Φ u) M E) :
    (∫ x in (0:ℝ)..1, responseNorm ν G z x) ≤ 14 * (C*s^5) * a^(31/512:ℝ) := by
  have ha' : a ≤ 1 := by linarith
  have hv : a^5 ≤ 1 - a^5 := by
    have := pow_le_of_le_one ha.le ha' (by decide : (5:ℕ) ≠ 0)
    linarith
  exact (q5 (by positivity) hv hm he hz hg hn hac hint hnorm happ).trans
    (rounded_power ha ha' hs hl hu hC hM hE hD)

end KS.Response
