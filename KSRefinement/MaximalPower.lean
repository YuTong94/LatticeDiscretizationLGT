import KSRefinement.MaximalBudget

/-!
# Elementary inequalities for powers in the maximal estimates
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}

theorem mixed_pow (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) :
    a ^ (k-1) * b ≤ a^k + b^k := by
  rcases le_total b a with h|h
  · refine (mul_le_mul_of_nonneg_left h (pow_nonneg ha _)).trans ?_
    rw [← pow_succ,Nat.sub_add_cancel hk]
    exact le_add_of_nonneg_right (pow_nonneg hb _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h _) hb).trans ?_
  rw [← pow_succ,Nat.sub_add_cancel hk]
  exact le_add_of_nonneg_left (pow_nonneg ha _)

private theorem pow_span (hb : 0 ≤ b) (hab : b ≤ a) (k : ℕ) :
    a^(k+1) - b^(k+1) ≤ (k+1:ℝ) * a^k * (a-b) := by
  have ha := hb.trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih ha
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hab (k+1))
      (sub_nonneg.mpr hab)
    push_cast
    simp only [pow_succ] at h h' ⊢
    linarith only [h,h']

theorem power_rise (hk : 0 < k) (a b : ℝ) :
    |a|^k - |b|^k ≤ k * |a|^(k-1) * |a-b| := by
  rcases le_total |a| |b| with h|h
  · exact (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _)).trans (by positivity)
  refine le_trans (b := k * |a|^(k-1) * (|a|-|b|)) ?_
    (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub ..) (by positivity))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using pow_span (abs_nonneg _) h j

theorem power_step (hk : 0 < k) (hr : 0 < r) (hc : 0 ≤ c) (a b : ℝ) :
    c * (|a|^k - |b|^k) ≤ k/r * (|a|^k + |r * (c * (a-b))|^k) := by
  refine (mul_le_mul_of_nonneg_left (power_rise hk a b) hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mixed_pow (abs_nonneg _) (abs_nonneg _) hk) (by positivity))
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_nonneg hc]
  apply le_of_eq
  field_simp
  ring

end KS.Maximal
