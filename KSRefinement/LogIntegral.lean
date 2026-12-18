import KSRefinement.DecayBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral representation of the logarithm on the unit interval

Interpolate between the identity and the positive operator. The scalar formula
on each eigenvalue and an estimate on the integrated rows let us pass a uniform
resolvent bound to the matrix logarithm.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Real Finset

/-- The interpolation is strictly positive even at the two endpoints. -/
theorem log_integral {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => (a-1) * ((1-t)+t*a)⁻¹) (Set.Icc 0 1) ∧
    (∫ t in (0:ℝ)..1, (a-1) * ((1-t)+t*a)⁻¹) = Real.log a := by
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < 1 - t + t*a := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h ha)
  have hc : ContinuousOn (fun t : ℝ => (a-1) * ((1-t)+t*a)⁻¹) (Set.Icc 0 1) :=
    continuousOn_const.mul (((continuousOn_const.sub continuousOn_id).add
      (continuousOn_id.mul continuousOn_const)).inv₀ fun x hx => (hp x hx).ne')
  refine ⟨hc, ?_⟩
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => log (1-x+x*a)) ((a-1) * ((1-t)+t*a)⁻¹) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h := (((hasDerivAt_id' t).const_sub 1).add ((hasDerivAt_id' t).mul_const a)).log
      (hp t ht).ne'
    convert h using 1
    simp only [div_eq_mul_inv, Pi.add_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le zero_le_one])]
  simp

variable {X : Type} [Fintype X] [PseudoMetricSpace X] {η C : ℝ}

/-- Taking an average on a unit interval preserves the bound on each weighted row. -/
theorem integrated_rows (F : ℝ → Matrix X X ℝ)
    (hc : ∀ i j, ContinuousOn (fun t => F t i j) (Set.Icc 0 1))
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Rows η C (F t)) :
    Rows η C (Matrix.of fun i j => ∫ t in (0:ℝ)..1, F t i j) := by
  intro i
  let f (j : X) (t : ℝ) := exp (η * dist i j) * |F t i j|
  have hf (j : X) (_hj : j ∈ univ) : ContinuousOn (f j) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (hc i j).abs
  calc
    ∑ j, exp (η * dist i j) * |∫ t in (0:ℝ)..1, F t i j| ≤
        ∑ j, ∫ t in (0:ℝ)..1, f j t := by
      refine sum_le_sum fun j _ => ?_
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (exp_pos _).le
    _ = ∫ t in (0:ℝ)..1, ∑ j, f j t :=
      (intervalIntegral.integral_finsetSum (f := f)
        (fun j hj => (hf j hj).intervalIntegrable)).symm
    _ ≤ ∫ _t in (0:ℝ)..1, C := intervalIntegral.integral_mono_on zero_le_one
      (continuousOn_finsetSum univ hf).intervalIntegrable intervalIntegrable_const
      (fun t ht => hr t ht i)
    _ = C := by simp [intervalIntegral.integral_const]

end KS.Decay
