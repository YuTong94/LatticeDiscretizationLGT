import KSRefinement.ShellWord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Taylor integration along each radius

Order zero is evaluation. At positive order the radial integral
contains the power of one minus the integration variable. Integration
by parts exposes one coordinate without increasing the weight.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset Set

variable {J : Type} [Fintype J] [DecidableEq J] {F : Row J → ℝ} {C : ℝ}

def radial : ℕ → (Row J → ℝ) → Row J → ℝ
  | 0, F, x => F x
  | m+1, F, x => ∫ s in (0:ℝ)..1, (1-s)^m * F (s • x)

def divisor : ℕ → ℝ
  | 0 => 1
  | m+1 => (m:ℝ)+1

theorem divisor_le (m : ℕ) : |(divisor m)⁻¹| ≤ 1 := by
  have h : 1 ≤ divisor m := by cases m <;> simp [divisor]
  rw [abs_of_nonneg (by have : 0 < divisor m := zero_lt_one.trans_le h; positivity)]
  exact inv_le_one_of_one_le₀ h

omit [Fintype J] [DecidableEq J] in
theorem radial_bound (hb : ∀ x, |F x| ≤ C) (m : ℕ) (x : Row J) :
    |radial m F x| ≤ C := by
  cases m with
  | zero => exact hb x
  | succ m =>
    have he (s : ℝ) (hs : s ∈ uIoc (0:ℝ) 1) : ‖(1-s)^m * F (s • x)‖ ≤ C := by
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1.le))).trans (hb _)
    simpa [Real.norm_eq_abs,radial] using
      intervalIntegral.norm_integral_le_of_norm_le_const he

omit [DecidableEq J] in
theorem radial_measurable (hf : Measurable F) (m : ℕ) : Measurable (radial m F) := by
  cases m with
  | zero => exact hf
  | succ m =>
    have hm : Measurable (fun z : Row J × ℝ => (1-z.2)^m * F (z.2 • z.1)) := by fun_prop
    change Measurable (fun x : Row J => ∫ s in (0:ℝ)..1, (1-s)^m * F (s • x))
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (0:ℝ) 1))).measurable

def along (F : Row J → ℝ) (x : Row J) (s : ℝ) :=
  ∑ i, x i * partialD i F (s • x)

theorem along_deriv (hv : Differentiable ℝ F) (x : Row J) (s : ℝ) :
    HasDerivAt (fun s : ℝ => F (s • x)) (along F x s) s := by
  have hs : HasDerivAt (fun r : ℝ => r • x) x s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const x
  have hd := (hv (s • x)).hasFDerivAt.comp_hasDerivAt s hs
  rw [basis_sum] at hd
  exact hd

theorem along_cont (h : ∀ i, Continuous (partialD i F)) (x : Row J) :
    Continuous (along F x) := by
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((h i).comp (by fun_prop))

theorem along_integral (h : ∀ i, Continuous (partialD i F)) (x : Row J) (m : ℕ) :
    (∫ s in (0:ℝ)..1, (1-s)^m * along F x s) =
    ∑ i, x i * radial (m+1) (partialD i F) x := by
  have he (s : ℝ) : (1-s)^m * along F x s =
      ∑ i, x i * ((1-s)^m * partialD i F (s • x)) := by
    rw [along,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  simp_rw [he,radial]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul]
  · intro i _
    exact (show Continuous (fun s : ℝ => x i * ((1-s)^m * partialD i F (s • x))) from
      continuous_const.mul ((by fun_prop : Continuous (fun s : ℝ => (1-s)^m)).mul
      ((h i).comp (by fun_prop)))).intervalIntegrable _ _

theorem radial_step (hv : Differentiable ℝ F) (h : ∀ i, Continuous (partialD i F))
    (x : Row J) (m : ℕ) :
    radial m F x = (divisor m)⁻¹ * (F 0 + ∑ i, x i * radial (m+1) (partialD i F) x) := by
  rw [← along_integral h x m]
  have hi : IntervalIntegrable (along F x) volume 0 1 :=
    (along_cont h x).intervalIntegrable (0:ℝ) 1
  cases m with
  | zero =>
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => along_deriv hv x s) hi
    simp [radial,divisor,he]
  | succ m =>
    have hg (s : ℝ) : HasDerivAt (fun a : ℝ => (1-a)^(m+1))
        (-((m:ℝ)+1) * (1-s)^m) s := by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_neg,neg_mul,mul_one] using ((hasDerivAt_id' s).const_sub 1).pow (m+1)
    have hc : Continuous (fun s : ℝ => -((m:ℝ)+1) * (1-s)^m) := by fun_prop
    have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun s _ => hg s) (fun s _ => along_deriv hv x s) (hc.intervalIntegrable _ _) hi
    simp only [sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,sub_zero,one_pow,zero_smul,
      one_mul,mul_assoc,intervalIntegral.integral_const_mul] at he
    rw [he,radial,divisor]
    have hn : (m:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

end KS.Shell
