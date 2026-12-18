import KSRefinement.WalkWeights

/-!
# Exponential moments of centered Poisson steps

The centering cancels the drift of opposite walks. The bound is uniform
at all times when the exponential weight is on the diffusive scale.
-/
noncomputable section
namespace KS.Reconstruction.Walk
open Real
variable {u a C v : ℝ}

theorem tilt_sum (u a : ℝ) :
    HasSum (fun n : ℕ => weight u n * exp (a * (n-u))) (exp (u*(exp a - 1 - a))) := by
  have h := (weight_sum (u * exp a)).mul_left (exp (u*(exp a - 1 - a)))
  rw [mul_one] at h
  convert h using 1
  funext n
  rw [weight,weight,mul_pow,← Real.exp_natCast_mul]
  calc
    _ = ((n.factorial:ℝ)⁻¹*u^n) * (exp (-u) * exp (a*(n-u))) := by ring
    _ = ((n.factorial:ℝ)⁻¹*u^n) * (exp (u*(exp a-1-a)) * exp (-(u*exp a)) *
        exp (n*a)) := by
      simp only [← exp_add]
      congr 2
      ring
    _ = _ := by ring

/-- A weighted sum estimate that can also be applied to signed
translations of a lattice function. -/
theorem exponential_bound {f : ℕ → ℝ} (hf : HasSum f v)
    (hu : 0 ≤ u) (ha : |a| ≤ 1) (hvar : u * a^2 ≤ 1) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |f n| ≤ C * (weight u n * exp (a * |(n:ℝ)-u|))) :
    |v| ≤ C * (2 * exp 1) := by
  have hb (t : ℝ) (ht : |t| ≤ 1) (hh : u*t^2 ≤ 1) :
      exp (u*(exp t - 1 - t)) ≤ exp 1 :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le ht)) hu).trans hh)
  rw [← Real.norm_eq_abs]
  refine (hf.norm_le_of_bounded (((tilt_sum u a).add (tilt_sum u (-a))).mul_left C) ?_).trans ?_
  · intro n
    rw [Real.norm_eq_abs]
    apply (h n).trans
    apply mul_le_mul_of_nonneg_left _ hC
    by_cases hn : 0 ≤ (n:ℝ)-u
    · rw [abs_of_nonneg hn]
      exact le_add_of_nonneg_right (mul_nonneg (weight_nonneg hu n) (exp_pos _).le)
    rw [abs_of_neg (lt_of_not_ge hn),mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (mul_nonneg (weight_nonneg hu n) (exp_pos _).le)
  · rw [two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb a ha hvar)
      (hb (-a) (by rwa [abs_neg]) (by rwa [neg_sq]))) hC

end KS.Reconstruction.Walk
