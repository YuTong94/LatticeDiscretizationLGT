import KSRefinement.MixedMoments

/-!
# A dimension-independent Gaussian quadratic moment bound

The squared Frobenius norm is the only size parameter. In particular
the estimate remains uniform as the number of shells increases.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J] {p m : ℕ} {a b c D V : ℝ}

theorem cross_integral (A : J → Row J) (i : J) (p : ℕ) :
    (∫ x, cross A i x * form A x ^ (2*p) ∂law J 1) ≤
      2 * (mixed A p (A i) + mixed A p (col A i)) := by
  have h := mixed_integrable A p (A i)
  have g := mixed_integrable A p (col A i)
  unfold mixed
  rw [← integral_add h g,← integral_const_mul]
  apply integral_mono ((cross_moments A i).mul (moments_pow (form_moments A) _)).integrable
    ((h.add g).const_mul _)
  intro x
  simp only [Pi.add_apply]
  rw [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by rw [pow_mul]; positivity)
  unfold cross
  nlinarith only [sq_nonneg (pair (A i) x - pair (col A i) x),
    sq_nonneg (pair (A i) x),sq_nonneg (pair (col A i) x)]

theorem row_sum (A B : J → Row J) (p : ℕ) (hd : 0 ≤ D) :
    D * (∑ i, mixed A p (B i)) ≤
      (2*((p+1:ℕ):ℝ) * mass B) * (moment A (p+1) + D^(p+1)) := by
  rw [mass,mul_sum,mul_sum,sum_mul]
  exact sum_le_sum fun i _ => mixed_bound A p (B i) hd

theorem cross_sum (A : J → Row J) (p : ℕ) (hd : 0 ≤ D) :
    D * (∑ i, ∫ x, cross A i x * form A x ^ (2*p) ∂law J 1) ≤
      4 * (2*((p+1:ℕ):ℝ) * mass A) * (moment A (p+1) + D^(p+1)) := by
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun i _ => cross_integral A i p)) hd).trans
  have h₁ := row_sum A A p hd
  have h₂ := row_sum A (col A) p hd
  rw [col_mass] at h₂
  rw [← mul_sum,sum_add_distrib,mul_left_comm D,mul_add D]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem moment_ineq (A : J → Row J) (ha : ∀ i, A i i = 0) (p : ℕ) (hd : 0 ≤ D) :
    D * moment A (p+1) ≤
      16 * ((p+1:ℕ):ℝ)^2 * mass A * (moment A (p+1) + D^(p+1)) := by
  have hm : moment A (p+1) =
      (((2*p:ℕ):ℝ)+1) * ∑ i, ∫ x, cross A i x * form A x ^ (2*p) ∂law J 1 := by
    rw [moment,Nat.mul_succ,form_stein A ha]
  nth_rw 1 [hm]
  rw [mul_left_comm D]
  apply (mul_le_mul_of_nonneg_left (cross_sum A p hd) (by positivity :
    (0:ℝ) ≤ ((2*p:ℕ):ℝ)+1)).trans
  have hs := mass_nonneg A
  have hv := moment_nonneg A (p+1)
  apply (mul_le_mul_of_nonneg_right (show ((2*p:ℕ):ℝ)+1 ≤ 2*((p+1:ℕ):ℝ) by
    push_cast; linarith) (by positivity)).trans_eq
  ring

theorem mass_zero {A : J → Row J} (ha : mass A = 0) (x : Row J) : form A x = 0 := by
  have h (i : J) : A i = 0 := by
    apply squares_zero
    have hi : squares (A i) ≤ mass A :=
      single_le_sum (f := fun j => squares (A j)) (fun j _ => squares_nonneg _) (mem_univ i)
    exact le_antisymm (hi.trans_eq ha) (squares_nonneg _)
  simp [form,h,pair]

theorem quadratic_even (A : J → Row J) (ha : ∀ i, A i i = 0) (m : ℕ) :
    (∫ x, form A x ^ (2*m) ∂law J 1) ≤ (32 * (m:ℝ)^2 * mass A) ^ m := by
  cases m with
  | zero => simp
  | succ p =>
    rcases (mass_nonneg A).eq_or_lt with h|h
    · simp [mass_zero h.symm,← h]
    let D := 32 * ((p+1:ℕ):ℝ)^2 * mass A
    have hd : 0 < D := by unfold D; positivity
    have hh := moment_ineq A ha p hd.le
    change moment A (p+1) ≤ D^(p+1)
    apply le_of_mul_le_mul_left _ hd
    unfold D at *
    linarith only [hh]

end KS.Shell.Chaos
