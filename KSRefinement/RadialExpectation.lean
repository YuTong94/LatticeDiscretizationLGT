import KSRefinement.DerivativeRows

/-!
# Integrating the exact radial recursion against the tilted law
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset Set
open scoped NNReal

variable {J : Type} [Fintype J] [DecidableEq J] {V : Family J} {n r k : ℕ}
  {F : Row J → ℝ} {C D : ℝ} {t : ℝ≥0}

structure Admissible (V : Family J) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  smooth : ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 →
    Bounded (V t) ∧ Differentiable ℝ (V t) ∧ Slope (V t) D

theorem insert_radial (h : Bounded (V t)) (hf : Rows (k+1) F C)
    (w : Fin n → J) (m : ℕ) (u : ℝ) :
    insertTest V w (radial m F) u t = (divisor m)⁻¹ *
      (F 0 * expect V (entry w) u t +
        ∑ i, insertTest V (Fin.cons i w) (radial (m+1) (partialD i F)) u t) := by
  obtain ⟨b,_,hb⟩ := hf.2.2
  let μ := tilt (law J t) (V t) u
  have hi : Integrable (entry w) μ := h.integrable_tilt _ (entry_moments _ _).integrable
  have hj (i : J) (_ : i ∈ Finset.univ) :
      Integrable (fun x => entry (Fin.cons i w) x * radial (m+1) (partialD i F) x) μ :=
    entry_mul (h.integrable_tilt _ (entry_moments _ _).integrable) ((hb i).radial_bounded _)
  have he (x : Row J) :
      entry w x * radial m F x = (divisor m)⁻¹ *
        (F 0 * entry w x + ∑ i, entry (Fin.cons i w) x * radial (m+1) (partialD i F) x) := by
    rw [radial_step hf.1 (fun i => (hb i).continuous),mul_left_comm,mul_add,mul_sum,
      mul_comm (entry w x) (F 0)]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [entry_cons]
    ring
  simp only [insertTest,expect,he]
  rw [integral_const_mul,integral_add (hi.const_mul _) (integrable_finset_sum univ hj),
    integral_const_mul,integral_finset_sum _ hj]

def price (D : ℝ) (n : ℕ) := 1 + (n:ℝ) * constant D n

theorem price_nonneg (h : 0 ≤ D) (n : ℕ) : 0 ≤ price D n :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (constant_nonneg h _))

theorem Admissible.entry_abs (h : Admissible V D) (w : Fin n → J)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : t ≠ 0) (ht' : (t:ℝ) ≤ 1) :
    (∫ x, |entry w x| ∂tilt (law J t) (V t) u) ≤ √(t:ℝ)^n * price D n := by
  obtain ⟨hm,hv,hs⟩ := h.smooth t ht ht'
  simpa [entry,price] using mixed_moment hm hv hs h.nonneg ht ht' hu univ w

theorem sqrt_power_le (ht : (t:ℝ) ≤ 1) (hk : 2*k ≤ n) : √(t:ℝ)^n ≤ (t:ℝ)^k := by
  have ha : √(t:ℝ) ≤ 1 := Real.sqrt_le_one.mpr ht
  apply (pow_le_pow_of_le_one (Real.sqrt_nonneg _) ha hk).trans_eq
  rw [pow_mul, Real.sq_sqrt (by positivity)]

theorem Admissible.entry_error (h : Admissible V D) (w : Fin n → J) (hk : 2*k ≤ n) :
    Approx k (price D n) (expect V (entry w)) := by
  apply Approx.error (price_nonneg h.nonneg _)
  intro u hu t ht ht'
  rw [expect,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  rw [mul_comm (price D n)]
  exact (h.entry_abs w hu ht ht').trans
    (mul_le_mul_of_nonneg_right (sqrt_power_le ht' hk) (price_nonneg h.nonneg _))

theorem Admissible.radial_error (h : Admissible V D) (w : Fin n → J)
    (hf : Rows r F C) (m : ℕ) (hk : 2*k ≤ n) :
    Approx k (C * price D n) (insertTest V w (radial m F)) := by
  apply Approx.error (mul_nonneg hf.nonneg (price_nonneg h.nonneg _))
  intro u hu t ht ht'
  have hm := (h.smooth t ht ht').1
  have hi := (hm.integrable_tilt u (entry_moments t w).integrable).abs
  rw [insertTest,expect,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (radial_bound hf.bound m x) (abs_nonneg _)
  · rw [integral_const_mul,mul_assoc,mul_comm (price D n)]
    exact mul_le_mul_of_nonneg_left ((h.entry_abs w hu ht ht').trans
      (mul_le_mul_of_nonneg_right (sqrt_power_le ht' hk) (price_nonneg h.nonneg _))) hf.nonneg

end KS.Shell
