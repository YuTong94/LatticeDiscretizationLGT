import KSRefinement.MorseSlots

/-!
# The exact forward derivative in (8)
-/
noncomputable section
namespace KS.Flat
open Decay Metric Real Finset MeasureTheory
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {a η U D ρ G W V : ℝ}

def morseCorrection (f : (I → ℝ) → ℝ) (x v : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i k => (matrixVelocity (morseRoot f x) v (unit k) *ᵥ v) i

omit [Fintype I] in
theorem morseMatrix_zero (f : (I → ℝ) → ℝ) (x : I → ℝ) :
    morseMatrix f x 0 = hessian f x := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable _ _
  ext i j
  simp only [morseMatrix,morseAverage,Matrix.of_apply,smul_zero,add_zero]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    integral_id,smul_eq_mul]
  norm_num

theorem morseMap_zero (f : (I → ℝ) → ℝ) (x : I → ℝ) : morseMap f x 0 = 0 :=
  Matrix.mulVec_zero _

variable [PseudoMetricSpace I]
namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
include h

theorem forward_smooth (hv : ‖v‖ < a) (n : ℕ) :
    ContDiffAt ℝ n (morseMap f x) v := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [morseMap,Matrix.mulVec,dotProduct]
  apply ContDiffAt.sum
  intro j _
  exact (contDiffAt_pi.mp (h.root_smooth hv n) (i,j)).mul
    (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (x := v) (n := n)) j)

theorem forward_derivative (hv : ‖v‖ < a) (u : I → ℝ) :
    fderiv ℝ (morseMap f x) v u =
      morseRoot f x v *ᵥ u + matrixVelocity (morseRoot f x) v u *ᵥ v := by
  have hd := ((h.forward_smooth hv 1).differentiableAt (by simp)).hasFDerivAt
  have hs := ((h.root_smooth hv 1).differentiableAt (by simp)).hasFDerivAt
  ext i
  have ha := HasFDerivAt.sum (u := univ) (fun j (_ : j ∈ univ) =>
    (hasFDerivAt_pi'.mp hs (i,j)).mul (hasFDerivAt_apply j v))
  have he := DFunLike.congr_fun ((hasFDerivAt_pi'.mp hd i).unique ha) u
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    smul_eq_mul,sum_add_distrib] at he
  rw [he,Pi.add_apply,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ => mul_comm _ _)

theorem jacobian_eq (hv : ‖v‖ < a) :
    jacobian (morseMap f x) v = morseRoot f x v + morseCorrection f x v := by
  ext i k
  rw [jacobian,h.forward_derivative hv,Pi.add_apply,Matrix.add_apply]
  simp [unit,Matrix.mulVec_single,morseCorrection]

theorem at_center :
    jacobian (morseMap f x) 0 = positiveRoot (hessian f x) := by
  rw [h.jacobian_eq (by simp [h.radius])]
  have hz : morseCorrection f x 0 = 0 := by ext; simp [morseCorrection]
  rw [hz,add_zero,morseRoot,morseMatrix_zero]

theorem correction_entry (hv : ‖v‖ < a) (i k : I) :
    exp (2*ρ*dist i k)*|morseCorrection f x v i k| ≤ G*(W*V*‖v‖) := by
  have hc := mul_nonneg (mul_nonneg h.control.cost.le h.slope) (norm_nonneg v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.control.growth i) hc)
  rw [sum_mul,morseCorrection,Matrix.of_apply,Matrix.mulVec,dotProduct]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hj : |v j| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j
  rw [abs_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (h.derivative_slot hv i j k) hj (abs_nonneg _) (mul_nonneg
      h.control.cost.le h.slope)) (exp_pos _).le)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← exp_add]
  rw [show -ρ*dist i j + (ρ*dist i j + 2*ρ*dist i k) = 2*ρ*dist i k by ring]

theorem correction_rows (hv : ‖v‖ < a) :
    Rows ρ (G*(G*(W*V*‖v‖))) (morseCorrection f x v) ∧
    Rows ρ (G*(G*(W*V*‖v‖))) (morseCorrection f x v)ᵀ := by
  have hc := mul_nonneg h.control.volume.le
    (mul_nonneg (mul_nonneg h.control.cost.le h.slope) (norm_nonneg v))
  refine ⟨Decay.rows_of_entries h.control.growth hc (h.correction_entry hv),
    Decay.rows_of_entries h.control.growth hc ?_⟩
  intro i j
  rw [Matrix.transpose_apply,dist_comm]
  exact h.correction_entry hv j i

end MorseData
end KS.Flat
