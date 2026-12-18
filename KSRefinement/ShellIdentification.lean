import KSRefinement.ContractionWord

/-!
# Identifying prescribed coefficients of a shell expectation

The constants here may depend on the finite volume. Uniqueness with
respect to positive variances transfers the resulting formulas to the
separate volume-uniform expansion.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Finset
open scoped NNReal

/-- Approximation with specified coefficients, uniformly in the interpolation
parameter over the unit interval. -/
def CoefficientSeries (k : ℕ) (f : Test) (a : ℕ → ℝ → ℝ) :=
  (∀ j, Continuous (a j)) ∧ ∃ C : ℝ, ∀ u ∈ Set.Icc (0:ℝ) 1,
    ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 →
      |f u t - partialSum a k u t| ≤ C * (t:ℝ)^k

namespace CoefficientSeries
variable {k : ℕ} {f g : Test} {a b : ℕ → ℝ → ℝ}

theorem congr (h : CoefficientSeries k f a) (he : ∀ u, ∀ t : ℝ≥0, t ≠ 0 → f u t = g u t) :
    CoefficientSeries k g a := by
  obtain ⟨hc,C,hC⟩ := h
  refine ⟨hc,C,fun u hu t ht ht' => ?_⟩
  rw [← he u t ht]
  exact hC u hu t ht ht'

theorem small {C : ℝ} (h : ∀ u ∈ Set.Icc (0:ℝ) 1,
    ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 → |f u t| ≤ C * (t:ℝ)^k) :
    CoefficientSeries k f (fun _ _ => 0) :=
  ⟨fun _ => continuous_const,C,by simpa [partialSum] using h⟩

theorem add (hf : CoefficientSeries k f a) (hg : CoefficientSeries k g b) :
    CoefficientSeries k (fun u t => f u t + g u t) (fun j u => a j u + b j u) := by
  obtain ⟨ha,A,hA⟩ := hf
  obtain ⟨hb,B,hB⟩ := hg
  refine ⟨fun j => (ha j).add (hb j),A+B,fun u hu t ht ht' => ?_⟩
  simp only [partialSum,mul_add,sum_add_distrib,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA u hu t ht ht') (hB u hu t ht ht'))

theorem sum {ι : Type} (s : Finset ι) {f : ι → Test} {a : ι → ℕ → ℝ → ℝ}
    (h : ∀ i ∈ s, CoefficientSeries k (f i) (a i)) :
    CoefficientSeries k (fun u t => ∑ i ∈ s, f i u t) (fun j u => ∑ i ∈ s, a i j u) := by
  classical
  choose! C hC using fun i hi => (h i hi).2
  refine ⟨fun j => continuous_finsetSum _ fun i hi => (h i hi).1 j,
    ∑ i ∈ s, C i,fun u hu t ht ht' => ?_⟩
  unfold partialSum
  simp only [mul_sum]
  rw [sum_comm (s := range k),← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hC i hi u hu t ht ht')

theorem monoTerm (k m : ℕ) {z : ℝ → ℝ} (hz : Continuous z) :
    CoefficientSeries k (fun u t => (t:ℝ)^m * z u) (fun j u => if j = m then z u else 0) := by
  have hc (j : ℕ) : Continuous (fun u => if j = m then z u else 0) := by
    by_cases h : j = m <;> simp [h,hz,continuous_const]
  by_cases hm : m < k
  · refine ⟨hc,0,fun u _ t _ _ => ?_⟩
    simp [partialSum,mul_ite,hm]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz.continuousOn (s := Set.Icc (0:ℝ) 1))
  refine ⟨hc,C,fun u hu t _ ht => ?_⟩
  simp only [partialSum,mul_ite,mul_zero,sum_ite_eq',mem_range,ite_eq_right hm,sub_zero,
    abs_mul,abs_of_nonneg (pow_nonneg t.coe_nonneg m)]
  rw [mul_comm]
  exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans (hC u hu))
    (pow_le_pow_of_le_one t.coe_nonneg ht (not_lt.mp hm)) (by positivity)
    ((norm_nonneg _).trans (hC u hu))

theorem identify (h : CoefficientSeries (k+1) f a)
    (hc : ∀ t : ℝ≥0, t ≠ 0 → Continuous fun u => f u t)
    {E : ℝ≥0 → ℝ} (he : ∀ t, E t = ∫ u in (0:ℝ)..1, f u t) (j : ℕ) (hj : j ≤ k) :
    coefficient k E j = ∫ u in (0:ℝ)..1, a j u := by
  obtain ⟨ha,C,hC⟩ := h
  apply coefficient_eq (a := fun i => ∫ u in (0:ℝ)..1, a i u) _ j hj
  refine expansion_of_bound (C := C) zero_lt_one fun t ht ht' => ?_
  have hz (i : ℕ) : Continuous fun u => (t:ℝ)^i * a i u := continuous_const.mul (ha i)
  have hp : Continuous fun u => partialSum a (k+1) u t :=
    continuous_finsetSum _ fun i _ => hz i
  have hh := interval_bound (f := fun u => f u t - partialSum a (k+1) u t)
    (fun u hu => hC u hu t ht ht')
  rw [intervalIntegral.integral_sub ((hc t ht).intervalIntegrable _ _)
    (hp.intervalIntegrable _ _),← he] at hh
  unfold partialSum at hh
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hz i).intervalIntegrable _ _)] at hh
  simp_rw [intervalIntegral.integral_const_mul] at hh
  exact hh

end CoefficientSeries
end KS.Shell
