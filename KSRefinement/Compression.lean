import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential weights under compression in Section 4.5

The geometry enters through an output diameter at most 2D/s + C. A
polynomial factor covers derivatives and the choice of the old root after
fixing an input location. The new weight may use any exponent up to 2μ.
-/

noncomputable section
namespace KS.Compression

/-- The spare exponent is λ = μ - 4μ/s. One term in the exponential
series absorbs the entire polynomial loss, giving an explicit constant. -/
theorem reserve (k : ℕ) {μ s : ℝ} (hμ : 0 < μ) (hs : 4 < s) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 0 ≤ D →
      (1 + D) ^ k * Real.exp (2 * μ * (2 * D / s + C)) ≤ A * Real.exp (μ * D) := by
  let r := μ - 4 * μ / s
  have hs₀ : 0 < s := by linarith
  have hr : 0 < r := sub_pos.mpr ((div_lt_iff₀ hs₀).mpr (by nlinarith))
  have hk : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  refine ⟨(k.factorial : ℝ) / r ^ k * Real.exp (r + 2 * μ * C),
    mul_pos (div_pos hk (pow_pos hr _)) (Real.exp_pos _), ?_⟩
  intro D hD
  have hb := (div_le_iff₀ hk).mp (Real.pow_div_factorial_le_exp (r * (1 + D))
    (mul_nonneg hr.le (add_nonneg zero_le_one hD)) k)
  rw [mul_pow] at hb
  have hpoly : (1 + D) ^ k ≤ (k.factorial : ℝ) / r ^ k * Real.exp (r * (1 + D)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr k)]
    simpa only [mul_comm] using hb
  refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_assoc _ (Real.exp (r + 2 * μ * C)) _, ← Real.exp_add]
  have heq : r * (1 + D) + 2 * μ * (2 * D / s + C) = r + 2 * μ * C + μ * D := by
    unfold r
    ring
  rw [heq]

/-- The comparison constant is independent of the index type, the
coefficients, and the chosen output exponent ν ∈ [0,2μ]. In particular
ν = μ keeps the original exponent and ν = 2μ gives the diameter reserve. -/
theorem weighted_sum {I : Type*} (k : ℕ) {μ s : ℝ}
    (hμ : 0 < μ) (hs : 4 < s) (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 2 * μ →
      ∀ (D diam f g : I → ℝ),
      (∀ i, 0 ≤ D i) → (∀ i, 0 ≤ diam i) → (∀ i, diam i ≤ 2 * D i / s + C) →
      (∀ i, 0 ≤ f i) → (∀ i, 0 ≤ g i) → (∀ i, g i ≤ (1 + D i) ^ k * f i) →
      Summable (fun i => f i * Real.exp (μ * D i)) →
      Summable (fun i => g i * Real.exp (ν * diam i)) ∧
      ∑' i, g i * Real.exp (ν * diam i) ≤ A * ∑' i, f i * Real.exp (μ * D i) := by
  obtain ⟨A, hA, hb⟩ := reserve k hμ hs C
  refine ⟨A, hA, ?_⟩
  intro ν hν hν' D diam f g hD hd hdiam hf hg hgf hsum
  have hpoint (i : I) :
      g i * Real.exp (ν * diam i) ≤ A * (f i * Real.exp (μ * D i)) := by
    have harg : ν * diam i ≤ 2 * μ * (2 * D i / s + C) :=
      (mul_le_mul_of_nonneg_left (hdiam i) hν).trans
        (mul_le_mul_of_nonneg_right hν' ((hd i).trans (hdiam i)))
    calc
      _ ≤ g i * Real.exp (2 * μ * (2 * D i / s + C)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (hg i)
      _ ≤ (1 + D i) ^ k * f i * Real.exp (2 * μ * (2 * D i / s + C)) :=
        mul_le_mul_of_nonneg_right (hgf i) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_right_comm, mul_comm (f i), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb _ (hD i)) (hf i)
  have hmajor := hsum.mul_left A
  have hout := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hg i) (Real.exp_pos _).le) hpoint hmajor
  refine ⟨hout, ?_⟩
  rw [← tsum_mul_left]
  exact hout.tsum_le_tsum hpoint hmajor

end KS.Compression
