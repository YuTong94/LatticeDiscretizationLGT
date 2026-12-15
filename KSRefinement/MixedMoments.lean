import KSRefinement.QuadraticStein

/-!
# A mixed-moment estimate for a linear row and the quadratic form

Scale the square of the row so that its (p+1)-st moment is at most
D^(p+1). Splitting at the square of the quadratic form then bounds
the integral by the sum of two pure moments.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J] {p m : ℕ} {a b c D V : ℝ}

theorem split_power (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    a * b^p ≤ b^(p+1) + a^(p+1) := by
  rcases le_total a b with h|h
  · apply le_add_of_le_of_nonneg _ (pow_nonneg ha _)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hb _)
  apply le_add_of_nonneg_of_le (pow_nonneg hb _)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h _) ha

def moment (A : J → Row J) (m : ℕ) := ∫ x, form A x ^ (2*m) ∂law J 1

theorem moment_nonneg (A : J → Row J) (m : ℕ) : 0 ≤ moment A m :=
  integral_nonneg fun x => by rw [pow_mul]; positivity

def mixed (A : J → Row J) (p : ℕ) (w : Row J) :=
  ∫ x, pair w x ^ 2 * form A x ^ (2*p) ∂law J 1

theorem mixed_integrable (A : J → Row J) (p : ℕ) (w : Row J) :
    Integrable (fun x => pair w x ^ 2 * form A x ^ (2*p)) (law J 1) :=
  ((moments_pow (moments_pair _ w) 2).mul (moments_pow (form_moments A) _)).integrable

theorem mixed_scaled (A : J → Row J) (p : ℕ) (w : Row J) (ha : 0 ≤ a) :
    a * mixed A p w ≤ moment A (p+1) +
      a^(p+1) * (2*((p+1:ℕ):ℝ) * squares w) ^ (p+1) := by
  have hi := mixed_integrable A p w
  have hf := form_moments A (2*(p+1))
  have hg := moments_pair 1 w (2*(p+1))
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (linear_even w (p+1))
    (pow_nonneg ha _)))
  unfold mixed moment
  rw [← integral_const_mul,← integral_const_mul,← integral_add hf (hg.const_mul _)]
  apply integral_mono (hi.const_mul _) (hf.add (hg.const_mul _))
  intro x
  have h := split_power (mul_nonneg ha (sq_nonneg (pair w x))) (sq_nonneg (form A x)) p
  rw [mul_pow a,← pow_mul,← pow_mul,← pow_mul,mul_assoc] at h
  exact h

theorem squares_zero {w : Row J} (h : squares w = 0) : w = 0 := by
  funext i
  have he : w i ^ 2 ≤ squares w := single_le_sum (f := fun j => w j ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [h] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem mixed_bound (A : J → Row J) (p : ℕ) (w : Row J) (hd : 0 ≤ D) :
    D * mixed A p w ≤
      (2*((p+1:ℕ):ℝ) * squares w) * (moment A (p+1) + D^(p+1)) := by
  have hs := squares_nonneg w
  rcases hs.eq_or_lt with h|h
  · have he := squares_zero h.symm
    rw [← h,he]
    simp [mixed,pair]
  let v := 2*((p+1:ℕ):ℝ) * squares w
  have hv : 0 < v := by unfold v; positivity
  have he := mixed_scaled A p w (div_nonneg hd hv.le)
  change D/v * mixed A p w ≤ moment A (p+1) + (D/v)^(p+1) * v^(p+1) at he
  rw [← mul_pow,div_mul_cancel₀ _ hv.ne',div_mul_eq_mul_div,div_le_iff₀ hv,mul_comm _ v] at he
  exact he

end KS.Shell.Chaos
