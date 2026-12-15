import KSRefinement.GaussianMoments
import KSRefinement.YMStein

/-!
# Even moments of a linear Gaussian form

Apply the adapted Yang–Mills Stein identity to powers of the
linear functional. The only dimensional information retained is
the sum of squares of its coefficients.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J] {p m : ℕ} {a b c D V : ℝ}

theorem moments_pow {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : Moments μ f) (p : ℕ) : Moments μ (fun x => f x ^ p) := by
  intro m
  simpa only [pow_mul] using h (p*m)

theorem power_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {L : E →L[ℝ] ℝ} (h : HasFDerivAt f L x) (m : ℕ) :
    HasFDerivAt (fun z => f z ^ (m+1)) ((((m:ℝ)+1) * f x ^ m) • L) x := by
  simpa only [Nat.cast_succ,Nat.add_sub_cancel,Function.comp_def] using
    (hasDerivAt_pow (m+1) (f x)).comp_hasFDerivAt x h

theorem squares_nonneg (w : Row J) : 0 ≤ squares w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem pair_self (w : Row J) : pair w w = squares w := by simp only [pair,squares,sq]

theorem pair_moment (w : Row J) (p : ℕ) :
    (∫ x, pair w x ^ (p+2) ∂law J 1) =
      ((p:ℝ)+1) * squares w * ∫ x, pair w x ^ p ∂law J 1 := by
  let g (x : Row J) := pair w x ^ (p+1)
  have hg := moments_pair 1 w
  have he (x) : fderiv ℝ g x w = ((p:ℝ)+1) * squares w * pair w x ^ p := by
    rw [(power_deriv (pair_deriv w x) p).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,
      plane_read,pair_self]
    ring
  have hd : Integrable (fun x => fderiv ℝ g x w) (law J 1) := by
    simp_rw [he]
    exact (hg p).const_mul _
  have h := weighted_stein (t := 1) one_ne_zero w g
    (fun x => (power_deriv (pair_deriv w x) p).differentiableAt)
    (hg _) (hg.mul (moments_pow hg _)).integrable hd
  simp_rw [he] at h
  rw [NNReal.coe_one,one_mul,integral_const_mul] at h
  simpa only [g,show p+2=p+1+1 from rfl,pow_succ' _ (p+1)] using h

theorem linear_even (w : Row J) (m : ℕ) :
    (∫ x, pair w x ^ (2*m) ∂law J 1) ≤ (2*(m:ℝ) * squares w) ^ m := by
  have hs := squares_nonneg w
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,pair_moment,pow_succ']
    push_cast
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith) hs)
      (ih.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hs) _))
      (integral_nonneg fun x => by rw [pow_mul]; positivity)
      (by positivity)

end KS.Shell.Chaos
