import KSRefinement.TrialAction

/-!
# Absorbing the logarithmic loss in equation (4)

A factor of (1 + |log t|)² is permitted for each argument of the
Taylor remainder. The estimate is uniform over the six loop orders.
-/
noncomputable section
namespace KS.Trial
open Real
variable {t : ℝ} {ℓ : ℕ}

def displacement (t : ℝ) := (1 + |log t|)^2 * t^(49/100:ℝ)

def loopFactor (t : ℝ) (ℓ : ℕ) := t^ℓ / t

theorem displacement_nonneg (ht : 0 < t) : 0 ≤ displacement t := by
  unfold displacement
  positivity

theorem displacement_bound (ht : 0 < t) (hu : t ≤ 1) :
    displacement t ≤ 10000 * t^(47/100:ℝ) := by
  have hlog : 1 + |log t| ≤ 100 * t^(-(1/100):ℝ) := by
    rw [abs_of_nonpos (log_nonpos ht.le hu),rpow_def_of_pos ht]
    linarith [add_one_le_exp (log t * -(1/100))]
  unfold displacement
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlog 2)
    (rpow_nonneg ht.le _)).trans_eq ?_
  rw [mul_pow,mul_assoc,← rpow_mul_natCast ht.le,← rpow_add ht]
  norm_num

theorem first_omission (ht : 0 < t) (hu : t ≤ 1) (he : ℓ ≤ 5) :
    loopFactor t ℓ * (displacement t)^(13 - 2*ℓ) ≤ (10000:ℝ)^13 * t^5 := by
  have h₁ : (2:ℕ)*ℓ ≤ 13 := by omega
  have h₂ : 5 ≤ (ℓ:ℝ) - 1 + 47/100 * ((13 - 2*ℓ : ℕ):ℝ) := by
    rw [Nat.cast_sub h₁]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  unfold loopFactor
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (displacement_nonneg ht) (displacement_bound ht hu) _)
    (by positivity : 0 ≤ t^ℓ / t)).trans ?_
  rw [mul_pow,mul_left_comm,← rpow_mul_natCast ht.le,← rpow_natCast t ℓ,
    ← rpow_sub_one ht.ne',← rpow_add ht,← rpow_natCast t 5]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (rpow_le_rpow_of_exponent_ge ht hu (by norm_num; exact h₂)) (by positivity) (by positivity)

theorem priced_tail (ht : 0 < t) (hu : t ≤ 1) (ℓ : ℕ) : loopFactor t ℓ * t^6 ≤ t^5 := by
  unfold loopFactor
  rw [div_mul_eq_mul_div,div_le_iff₀ ht,← pow_succ]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le hu)

theorem exponential_tail {μ R : ℝ} (ht : 0 < t) (h : 6*|log t| ≤ μ*R) :
    exp (-μ*R) ≤ t^6 := by
  rw [← exp_log (pow_pos ht 6),exp_le_exp,log_pow]
  push_cast
  linarith [neg_le_abs (log t)]

end KS.Trial
