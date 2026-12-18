import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Short-slab transport and survival estimates

The analytic inputs are the Hamilton–Jacobi and transport equations, bounds
on the derivatives of the transported coefficients, and the two comparisons
for the killed kernel. This file proves the coefficient cancellation (K6),
integrates the residual bound, and derives the logarithmic comparison (K1)
from the survival inequalities. It does not construct a kernel or diffusion.
-/

noncomputable section
open Finset MeasureTheory

namespace KS.Slab

/-! ## Finite convolution in the transport equations -/

/-- Sum the square of indices by diagonals of degree less than `J` and a tail. -/
theorem convolution_split (J : ℕ) (F : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1), F i k) =
    (∑ n ∈ range J, ∑ i ∈ range (n + 1), F i (n - i)) +
    ∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1), if J ≤ i + k then F i k else 0 := by
  have diag (n : ℕ) (hn : n ∈ range J) :
      (∑ i ∈ range (n + 1), F i (n - i)) =
      ∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1), if i + k = n then F i k else 0 := by
    have hn' := mem_range.mp hn
    calc
      _ = ∑ i ∈ range (n + 1), ∑ k ∈ range (J + 1), if i + k = n then F i k else 0 := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [sum_eq_single (n - i), ite_eq_left (by omega)]
        · intro k _ hk
          exact ite_eq_right (by omega)
        · intro hk
          exact False.elim (hk (mem_range.mpr (by omega)))
      _ = _ := by
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        have hi' : ¬ i < n + 1 := fun h => hi (mem_range.mpr h)
        apply sum_eq_zero
        intro k _
        exact ite_eq_right (by omega)
  rw [sum_congr rfl diag, sum_comm (s := range J), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := range J), ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [sum_ite_eq, mem_range]
  by_cases h : i + k < J
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (le_of_not_gt h), zero_add]

/-- Values of the derivatives at a single endpoint pair and slab time.
`T j` denotes the full transport derivative of the coefficient `u j`.
`G i k` denotes the inner product of the two coefficient gradients. -/
structure Jet where
  potential : ℝ
  timeE : ℝ
  gradESq : ℝ
  lapE : ℝ
  T : ℕ → ℝ
  lap : ℕ → ℝ
  G : ℕ → ℕ → ℝ

/-- The phase and transport equations through order `J` for `M` spatial links. -/
structure Transport (A : Jet) (J M : ℕ) (s : ℝ) : Prop where
  phase : A.timeE + A.gradESq / 2 = A.potential
  initial : A.T 0 = (3 * (M : ℝ) / s - A.lapE) / 2
  step : ∀ n < J, A.T (n + 1) =
    (A.lap n + ∑ i ∈ range (n + 1), A.G i (n - i)) / 2

/-- The residual divided by the parametrix after the exponential product rule. -/
def residual (A : Jet) (J M : ℕ) (h s : ℝ) : ℝ :=
  (A.potential - (A.timeE + A.gradESq / 2)) / h -
    (3 * (M : ℝ) / s - A.lapE) / 2 +
    (∑ j ∈ range (J + 1), h ^ j * A.T j) -
    (∑ j ∈ range (J + 1), h ^ (j + 1) * A.lap j) / 2 -
    (∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1), h ^ (i + k + 1) * A.G i k) / 2

/-- Only coefficient pairs with `i + k ≥ J` survive the transport equations. -/
def tail (A : Jet) (J : ℕ) (h : ℝ) : ℝ :=
  ∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1),
    if J ≤ i + k then h ^ (i + k + 1) * A.G i k else 0

variable {A : Jet} {J M : ℕ} {h s C : ℝ}

/-- Equation (K6), for every truncation order including `J = 0`. -/
theorem residual_eq (H : Transport A J M s) (h : ℝ) :
    residual A J M h s = -(h ^ (J + 1) * A.lap J) / 2 - tail A J h / 2 := by
  have hsum : (∑ n ∈ range J, h ^ (n + 1) * A.T (n + 1)) =
      ((∑ n ∈ range J, h ^ (n + 1) * A.lap n) +
       ∑ n ∈ range J, ∑ i ∈ range (n + 1), h ^ (i + (n - i) + 1) * A.G i (n - i)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro n hn
    rw [H.step n (mem_range.mp hn), ← mul_div_assoc, mul_add, mul_sum]
    congr 2
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.add_sub_of_le (by omega : i ≤ n)]
  unfold residual tail
  rw [H.phase, sub_self, zero_div, sum_range_succ' (fun j => h ^ j * A.T j), hsum,
      H.initial, pow_zero, one_mul, sum_range_succ (fun j => h ^ (j + 1) * A.lap j),
      convolution_split J (fun i k => h ^ (i + k + 1) * A.G i k)]
  ring

/-! ## Uniform and integrated estimates -/

/-- The coefficient estimates used below are extensive in the number of links.
In the manuscript these come from the local bounds in (K2). -/
structure LocalBounds (A : Jet) (J M : ℕ) (C s : ℝ) : Prop where
  lap : |A.lap J| ≤ C * M * s ^ J
  grad : ∀ i ≤ J, ∀ k ≤ J, |A.G i k| ≤ C * M * s ^ (i + k)

/-- Bound one possible summand by the first retained power of `h s`. -/
private theorem term_bound {B f : ℝ} {n : ℕ} (hh : 0 ≤ h) (hs : 0 ≤ s) (hhs : h * s ≤ 1)
    (hB : 0 ≤ B) (hn : J ≤ n) (hf : |f| ≤ B * s ^ n) :
    |h ^ (n + 1) * f| ≤ B * h ^ (J + 1) * s ^ J := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh _)]
  calc
    _ ≤ h ^ (n + 1) * (B * s ^ n) := mul_le_mul_of_nonneg_left hf (pow_nonneg hh _)
    _ = B * h * (h * s) ^ n := by rw [pow_succ, mul_pow]; ring
    _ ≤ B * h * (h * s) ^ J := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (mul_nonneg hh hs) hhs hn) (mul_nonneg hB hh)
    _ = _ := by rw [pow_succ, mul_pow]; ring

private theorem square_bound (F : ℕ → ℕ → ℝ) {B : ℝ}
    (H : ∀ i ≤ J, ∀ k ≤ J, |F i k| ≤ B) :
    |∑ i ∈ range (J + 1), ∑ k ∈ range (J + 1), F i k| ≤ ((J : ℝ) + 1) ^ 2 * B := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range (J + 1), ∑ _k ∈ range (J + 1), B := by
      apply sum_le_sum
      intro i hi
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k hk
      exact H i (Nat.le_of_lt_succ (mem_range.mp hi)) k (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Count one Laplacian and at most `(J+1)^2` pairs of gradients. -/
def residualConstant (J : ℕ) (C : ℝ) : ℝ := (1 + ((J : ℝ) + 1) ^ 2) * C / 2

/-- The coefficient cancellation gains the power `h^(J+1)` without any loss
quadratic in the number of links. -/
theorem residual_bound (H : Transport A J M s) (L : LocalBounds A J M C s)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (hs : 0 ≤ s) (hhs : h * s ≤ 1) :
    |residual A J M h s| ≤ residualConstant J C * M * h ^ (J + 1) * s ^ J := by
  have hB : 0 ≤ C * M := mul_nonneg hC (Nat.cast_nonneg M)
  have h₁ := term_bound hh hs hhs hB (le_refl J) L.lap
  have h₂ : |tail A J h| ≤ ((J : ℝ) + 1) ^ 2 * (C * M * h ^ (J + 1) * s ^ J) := by
    unfold tail
    apply square_bound
    intro i hi k hk
    by_cases hij : J ≤ i + k
    · rw [ite_eq_left hij]
      exact term_bound hh hs hhs hB hij (L.grad i hi k hk)
    · rw [ite_eq_right hij, abs_zero]
      exact mul_nonneg (mul_nonneg hB (pow_nonneg hh _)) (pow_nonneg hs _)
  rw [residual_eq H]
  apply (abs_sub _ _).trans
  rw [abs_div, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold residualConstant
  linarith only [h₁, h₂]

/-- An arbitrary integrable residual obeying the pointwise bound on the open
interval costs one extra power of `s`. No regularity at time zero is required. -/
theorem integrate_residual {R : ℝ → ℝ} (hs : 0 ≤ s) (hi : IntervalIntegrable R volume 0 s)
    (hr : ∀ t ∈ Set.Ioo (0 : ℝ) s, |R t| ≤ C * M * h ^ (J + 1) * t ^ J) :
    |∫ t in (0 : ℝ)..s, R t| ≤ C * M * (h * s) ^ (J + 1) / ((J : ℝ) + 1) := by
  have hu : IntervalIntegrable (fun t => C * M * h ^ (J + 1) * t ^ J) volume 0 s :=
    (continuous_const.mul (continuous_id.pow J)).intervalIntegrable _ _
  apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
  apply (intervalIntegral.integral_mono_on_of_le_Ioo hs hi.abs hu hr).trans_eq
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, mul_pow, ← mul_div_assoc, mul_assoc (C * M)]

/-- Apply the integrated estimate along any path for which (K4) and the
coefficient bounds hold and the residual is integrable. -/
theorem integrated_K6 {P : ℝ → Jet} (hs : 0 ≤ s) (hh : 0 ≤ h) (hhs : h * s ≤ 1)
    (hC : 0 ≤ C) (hi : IntervalIntegrable (fun t => residual (P t) J M h t) volume 0 s)
    (H : ∀ t ∈ Set.Ioo (0 : ℝ) s, Transport (P t) J M t ∧ LocalBounds (P t) J M C t) :
    |∫ t in (0 : ℝ)..s, residual (P t) J M h t| ≤
      residualConstant J C * M * (h * s) ^ (J + 1) / ((J : ℝ) + 1) := by
  apply integrate_residual hs hi
  intro t ht
  exact residual_bound (H t ht).1 (H t ht).2 hC hh ht.1.le
    ((mul_le_mul_of_nonneg_left ht.2.le hh).trans hhs)

/-! ## Comparing the killed kernel to the parametrix and the true kernel -/

variable {p q η γ Kd K P : ℝ}

/-- The loss for surviving one coordinate is at most twice its exit bound. -/
theorem log_survival (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    -(2 * p) ≤ Real.log (1 - p) := by
  have h : 0 < 1 - p := by linarith
  have hi : (1 - p)⁻¹ ≤ 1 + 2 * p := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hp')]
  linarith only [hi, Real.one_sub_inv_le_log_of_pos h]

/-- The two survival comparisons at the end of Section 2. The per-coordinate
exit bounds for the reverse diffusion and the interacting bridge may differ. -/
structure Survival (M : ℕ) (η p q Kd K P : ℝ) : Prop where
  killed_pos : 0 < Kd
  kernel_pos : 0 < K
  trial_pos : 0 < P
  reverse_exit : p ∈ Set.Icc (0 : ℝ) (1 / 2)
  bridge_exit : q ∈ Set.Icc (0 : ℝ) (1 / 2)
  reverse_lo : Real.exp (-(M : ℝ) * η) * (1 - p) ^ M ≤ Kd / P
  reverse_hi : Kd / P ≤ Real.exp ((M : ℝ) * η)
  bridge_lo : (1 - q) ^ M ≤ Kd / K
  bridge_hi : Kd / K ≤ 1

/-- The logarithm turns product survival into a linear volume loss. This step
does not require either exit bound times the volume to be small. -/
theorem survival_to_log (H : Survival M η p q Kd K P) :
    |Real.log (K / P)| ≤ (M : ℝ) * (η + 2 * max p q) := by
  have hp : 0 < (1 - p) ^ M := pow_pos (by linarith [H.reverse_exit.2]) _
  have hq : 0 < (1 - q) ^ M := pow_pos (by linarith [H.bridge_exit.2]) _
  have h₁ := Real.log_le_log (mul_pos (Real.exp_pos _) hp) H.reverse_lo
  have h₂ := Real.log_le_log (div_pos H.killed_pos H.trial_pos) H.reverse_hi
  have h₃ := Real.log_le_log hq H.bridge_lo
  have h₄ := Real.log_le_log (div_pos H.killed_pos H.kernel_pos) H.bridge_hi
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_pow] at h₁
  rw [Real.log_exp] at h₂
  rw [Real.log_pow] at h₃
  rw [Real.log_one] at h₄
  rw [Real.log_div H.killed_pos.ne' H.trial_pos.ne'] at h₁ h₂
  rw [Real.log_div H.killed_pos.ne' H.kernel_pos.ne'] at h₃ h₄
  have hl := mul_le_mul_of_nonneg_left (log_survival H.reverse_exit.1 H.reverse_exit.2)
    (Nat.cast_nonneg M)
  have hu := mul_le_mul_of_nonneg_left (log_survival H.bridge_exit.1 H.bridge_exit.2)
    (Nat.cast_nonneg M)
  rw [Real.log_div H.kernel_pos.ne' H.trial_pos.ne']
  apply abs_le.mpr
  constructor
  · linarith only [h₁, h₄, hl, mul_le_mul_of_nonneg_left (le_max_left p q) (Nat.cast_nonneg M)]
  · linarith only [h₂, h₃, hu, mul_le_mul_of_nonneg_left (le_max_right p q) (Nat.cast_nonneg M)]

/-- Equation (K1) under the survival inequalities, with one constant majorizing
the polynomial residual and both exponential exit prefactors. -/
theorem K1 (H : Survival M η p q Kd K P) (hC : 0 ≤ C) (hhs : 0 < h * s)
    (hη : η ≤ C * (h * s) ^ (J + 1))
    (hp : p ≤ C * Real.exp (-γ / (h * s))) (hq : q ≤ C * Real.exp (-γ / (h * s))) :
    |Real.log (K / P)| ≤ 2 * C * M * ((h * s) ^ (J + 1) + Real.exp (-γ / (h * s))) := by
  apply (survival_to_log H).trans
  have hmax := max_le hp hq
  have hnon := mul_nonneg hC (pow_nonneg hhs.le (J + 1))
  rw [mul_comm (2 * C) (M : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
  linarith only [hη, hmax, hnon]

end KS.Slab
