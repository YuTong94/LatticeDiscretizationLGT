import KSRefinement.QuadraticStein
import KSRefinement.YMWick

/-!
# Wick pairings for two arbitrary quadratic forms on the same normal vector

No symmetry or zero-diagonal assumption is made. The internal
contraction is kept until subtraction of the product of the means.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J]

theorem wick_two (a b : Row J) :
    (∫ x, pair a x * pair b x ∂law J 1) = pair a b := by
  simp_rw [mul_comm (pair a _)]
  simpa [Wick.product] using
    (Wick.recursion (fun _ : Unit => a) {()} (one_ne_zero : (1:ℝ≥0) ≠ 0) b)

theorem form_expectation (A : J → Row J) :
    (∫ x, form A x ∂law J 1) = ∑ i, A i i := by
  unfold form
  rw [integral_finset_sum _ (fun i _ => ((moments_coord 1 i).mul
    (moments_pair 1 (A i))).integrable)]
  refine sum_congr rfl fun i _ => ?_
  have h := wick_two (Pi.single i 1) (A i)
  have he (x : Row J) : pair (Pi.single i 1) x = x i := by simp [pair,Pi.single_apply]
  simpa only [he] using h

theorem form_mixed_coord (w : Row J) (B : J → Row J) (x : Row J) (i : J) :
    fderiv ℝ (fun z => pair w z * form B z) x (Pi.single i 1) =
      w i * form B x + pair w x * (pair (col B i) x + pair (B i) x) := by
  have h := (pair_deriv w x).mul (form_deriv B x).differentiableAt.hasFDerivAt
  rw [h.fderiv,ContinuousLinearMap.add_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,plane_coord,form_coord]
  ring

theorem form_mixed_pair (w : Row J) (B : J → Row J) (i : J) :
    (∫ x, x i * (pair w x * form B x) ∂law J 1) =
      w i * (∫ x, form B x ∂law J 1) + ∑ j, w j * (B j i + B i j) := by
  let g := fun x => pair w x * form B x
  have hg : Moments (law J 1) g := (moments_pair _ w).mul (form_moments B)
  have hd : Differentiable ℝ g := fun x =>
    (pair_deriv w x).differentiableAt.mul (form_deriv B x).differentiableAt
  have h₀ := (form_moments B).integrable.const_mul (w i)
  have h₁ := ((moments_pair 1 w).mul (moments_pair 1 (col B i))).integrable
  have h₂ := ((moments_pair 1 w).mul (moments_pair 1 (B i))).integrable
  have h₃ : Integrable (fun x => pair w x * pair (col B i) x + pair w x * pair (B i) x)
      (law J 1) := h₁.add h₂
  have he (x : Row J) : fderiv ℝ g x (Pi.single i 1) =
      w i * form B x + (pair w x * pair (col B i) x + pair w x * pair (B i) x) := by
    rw [← mul_add]
    exact form_mixed_coord w B x i
  have hi : Integrable (fun x => fderiv ℝ g x (Pi.single i 1)) (law J 1) := by
    simp_rw [he]
    exact h₀.add h₃
  rw [ibp_free (t := 1) one_ne_zero i g hd hg.integrable
    ((moments_coord 1 i).mul hg).integrable hi]
  simp_rw [he]
  rw [NNReal.coe_one,one_mul,integral_add h₀ h₃,integral_const_mul,integral_add h₁ h₂,
    wick_two,wick_two]
  simp only [pair,col,mul_add,sum_add_distrib]

theorem form_covariance (A B : J → Row J) :
    (∫ x, form A x * form B x ∂law J 1) -
      (∫ x, form A x ∂law J 1) * (∫ x, form B x ∂law J 1) =
    ∑ i, ∑ j, A i j * (B j i + B i j) := by
  have he (x : Row J) : form A x * form B x =
      ∑ i, x i * (pair (A i) x * form B x) := by
    rw [form,sum_mul]
    simp only [mul_assoc]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => ((moments_coord 1 i).mul
    ((moments_pair 1 (A i)).mul (form_moments B))).integrable)]
  simp_rw [form_mixed_pair]
  rw [sum_add_distrib,← sum_mul,← form_expectation,add_sub_cancel_left]

theorem form_covariance_twice (A B : J → Row J) :
    2 * ((∫ x, form A x * form B x ∂law J 1) -
      (∫ x, form A x ∂law J 1) * (∫ x, form B x ∂law J 1)) =
    ∑ z : J × J, (A z.1 z.2 + A z.2 z.1) * (B z.1 z.2 + B z.2 z.1) := by
  rw [form_covariance,two_mul,Fintype.sum_prod_type]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

end KS.Shell.Chaos
