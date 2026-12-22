import KSRefinement.QuadraticMoments

/-!
# Exponential probability bounds from the even moments

The integer m can be chosen separately at each resolution. Both
linear and quadratic estimates have the same exponential tail after
normalization by the corresponding coefficient norm.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J] {p m : ℕ} {a b c D V : ℝ}

theorem exp_one_le_four : exp 1 ≤ 4 := by
  have h : exp (1/2) ≤ 2 :=
    (exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)).trans
      (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add]
  exact (mul_le_mul h h (exp_pos _).le zero_le_two).trans_eq (by norm_num)

theorem moment_tail {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hi : Integrable (fun x => f x ^ (2*m)) μ)
    (ha : 0 < a) (h : (∫ x, f x ^ (2*m) ∂μ) ≤ (a^2/4)^m) :
    μ.real {x | a ≤ |f x|} ≤ exp (-(m:ℝ)) := by
  have he : {x | a ≤ |f x|} ⊆ {x | a^(2*m) ≤ f x ^ (2*m)} := by
    intro x hx
    have hh := pow_le_pow_left₀ ha.le (show a ≤ |f x| from hx) (2*m)
    rwa [pow_mul |f x|,sq_abs,← pow_mul] at hh
  apply (measureReal_mono he).trans
  apply le_of_mul_le_mul_left _ (pow_pos ha (2*m))
  have hf : 0 ≤ᵐ[μ] fun x => f x^(2*m) :=
    ae_of_all _ fun x => by change 0 ≤ f x^(2*m); rw [pow_mul]; positivity
  apply ((mul_meas_ge_le_integral_of_nonneg hf hi (a^(2*m))).trans h).trans
  rw [exp_neg,← mul_one (m:ℝ),exp_natCast_mul,← div_eq_mul_inv,div_pow,← pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le exp_one_le_four _)

theorem linear_tail (w : Row J) (m : ℕ) (ha : 0 < a)
    (hv : 8*(m:ℝ) * squares w ≤ a^2) :
    (law J 1).real {x | a ≤ |pair w x|} ≤ exp (-(m:ℝ)) := by
  apply moment_tail (moments_pair 1 w _) ha
  exact (linear_even w m).trans (pow_le_pow_left₀
    (mul_nonneg (by positivity) (squares_nonneg _)) (by linarith only [hv]) _)

theorem quadratic_tail (A : J → Row J) (hA : ∀ i, A i i = 0) (m : ℕ) (ha : 0 < a)
    (hv : 128*(m:ℝ)^2 * mass A ≤ a^2) :
    (law J 1).real {x | a ≤ |form A x|} ≤ exp (-(m:ℝ)) := by
  apply moment_tail (form_moments A _) ha
  exact (quadratic_even A hA m).trans (pow_le_pow_left₀
    (mul_nonneg (by positivity) (mass_nonneg _)) (by linarith only [hv]) _)

end KS.Shell.Chaos
