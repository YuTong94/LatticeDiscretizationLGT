import KSRefinement.ShellDomain

/-!
# The cost of restricting the shell to regular fields

For the manuscript exponent 1/100, a normal deviation of order
t^(-1/100) corresponds to a box of radius comparable to t^(49/100).
The estimate is valid at any expansion order.
-/
noncomputable section
namespace KS.Shell
open Real Set MeasureTheory
open scoped NNReal

def radius (c t : ℝ) := c*t^(49/100:ℝ)

def cutoff (c t : ℝ) := c/2*t^(-1/100:ℝ)

def tailCost (c : ℝ) (k : ℕ) :=
  2 * ((50*k).factorial:ℝ) / (c^2/8)^(50*k)

variable {c t D : ℝ}

theorem tailCost_pos (hc : 0 < c) (k : ℕ) : 0 < tailCost c k := by
  have hp : 0 < ((50*k).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold tailCost
  positivity

theorem exit_cutoff (ht : 0 < t) (c : ℝ) :
    exit (cutoff c t) = 2 * exp (-(c^2/8 * t^(-1/50:ℝ))) := by
  unfold exit cutoff
  congr 2
  rw [mul_pow,← rpow_mul_natCast ht.le]
  norm_num
  ring

theorem exit_order (hc : 0 < c) (ht : 0 < t) (k : ℕ) :
    exit (cutoff c t) ≤ tailCost c k * t^k := by
  let a := c^2/8
  have ha : 0 < a := by unfold a; positivity
  let n := 50*k
  have hp : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := pow_div_factorial_le_exp (a * t^(-1/50:ℝ)) (by positivity) n
  have ht' : (t^(-1/50:ℝ))^n = (t^k)⁻¹ := by
    rw [← rpow_mul_natCast ht.le,← Real.rpow_natCast,← Real.rpow_neg ht.le]
    congr 1
    unfold n
    push_cast
    ring
  rw [mul_pow,ht'] at hb
  rw [exit_cutoff ht,exp_neg]
  change 2 * _ ≤ 2 * (n.factorial:ℝ) / a^n * t^k
  rw [mul_div_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (n.factorial:ℝ) / a^n * t^k by positivity))
  field_simp
  exact mul_comm ..

theorem radius_bound (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c)
    (hs : D * √t ≤ c/2) :
    √t * cutoff c t + D*t ≤ radius c t ∧ √t * cutoff c t ≤ c := by
  have h₁ : √t * cutoff c t = c/2 * t^(49/100:ℝ) := by
    rw [cutoff,sqrt_eq_rpow,mul_left_comm,← rpow_add ht]
    norm_num
  have h₂ : D*t ≤ c/2 * t^(49/100:ℝ) := by
    rw [← mul_self_sqrt ht.le,← mul_assoc,mul_self_sqrt ht.le]
    exact mul_le_mul hs (by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)) (by positivity) (by positivity)
  have h₃ := mul_le_of_le_one_right (show 0 ≤ c/2 by positivity)
    (rpow_le_one ht.le ht' (by norm_num : (0:ℝ) ≤ 49/100))
  rw [h₁,radius]
  constructor <;> linarith

theorem small_variance (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
      D * √t ≤ c/2 ∧ exit (cutoff c t) ≤ 1/2 := by
  let A := tailCost c 1
  have ha : 0 < A := tailCost_pos hc 1
  have h : 0 < D+1 := by positivity
  refine ⟨min 1 (min ((c/2/(D+1))^2) (1/2/A)),by positivity,min_le_left ..,fun t ht ht' => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp ht').2
  constructor
  · have he := (sqrt_le_iff.mpr ⟨by positivity,h₁⟩ : √t ≤ c/2/(D+1))
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : D ≤ D+1) (sqrt_nonneg t)) ?_
    rw [mul_comm]
    exact (le_div_iff₀ h).mp he
  · refine (exit_order hc ht 1).trans ?_
    rw [pow_one,mul_comm]
    exact (le_div_iff₀ ha).mp h₂

end KS.Shell
