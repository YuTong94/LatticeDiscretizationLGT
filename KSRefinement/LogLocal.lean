import KSRefinement.LogRows
import KSRefinement.LocalChange

/-!
# Perturbations of the logarithm on a common domain

The difference of the two integrands has one inverse on each side of
the difference of the input matrices. There is no singular scalar factor
at the identity endpoint, and the matrices need not commute.
-/
noncomputable section
namespace KS.Decay
open Matrix Real Set MeasureTheory
variable {X : Type} [Fintype X] [DecidableEq X]
  {A B : Matrix X X ℝ} {η C D E F M : ℝ} {t : ℝ}

theorem logKernel_compare (ha : PencilRegular A) (hb : PencilRegular B)
    (ht : t ∈ Icc (0:ℝ) 1) :
    logKernel A t - logKernel B t = (unitPencil A t)⁻¹ * (A-B) * (unitPencil B t)⁻¹ := by
  have hi := isUnit_iff_ne_zero.mpr (ha _ ht)
  have hj := isUnit_iff_ne_zero.mpr (hb _ ht)
  have hc : unitPencil A t * (A-1) = (A-1) * unitPencil A t := by
    simp only [unitPencil,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul]
  have he : (A-1) * unitPencil B t - unitPencil A t * (B-1) = A-B := by
    simp only [unitPencil,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul]
    abel
  have hf : unitPencil A t * (logKernel A t - logKernel B t) * unitPencil B t = A-B := by
    rw [Matrix.mul_sub,Matrix.sub_mul,logKernel,logKernel,← Matrix.mul_assoc,hc,
      Matrix.mul_assoc (A-1),mul_nonsing_inv _ hi,Matrix.mul_one,
      Matrix.mul_assoc (unitPencil A t),Matrix.mul_assoc (B-1),nonsing_inv_mul _ hj,
      Matrix.mul_one,he]
  rw [← hf,← Matrix.mul_assoc,← Matrix.mul_assoc,nonsing_inv_mul _ hi,Matrix.one_mul,
    Matrix.mul_assoc,mul_nonsing_inv _ hj,Matrix.mul_one]

theorem matrixLog_sub (ha : PencilRegular A) (hb : PencilRegular B) :
    matrixLog A - matrixLog B =
      Matrix.of (fun i j => ∫ t in (0:ℝ)..1, (logKernel A t - logKernel B t) i j) := by
  ext i j
  simp only [matrixLog,Matrix.of_apply,Matrix.sub_apply]
  rw [intervalIntegral.integral_sub]
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact ha.continuous i j)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hb.continuous i j)

variable [PseudoMetricSpace X]

theorem LogBounds.difference (h : LogBounds η C D A) (k : LogBounds η E F B)
    (hm : 0 ≤ M) (hd : Rows η M (A-B)) :
    Rows η (D*M*F) (matrixLog A - matrixLog B) := by
  rw [matrixLog_sub h.regular k.regular]
  refine integrated_rows (fun t => logKernel A t - logKernel B t)
    (fun i j => (h.regular.continuous i j).sub (k.regular.continuous i j)) ?_
  intro t ht
  dsimp only
  rw [logKernel_compare h.regular k.regular ht]
  exact ((h.inverse t ht).product hd h.rate h.cost hm).product (k.inverse t ht)
    h.rate (mul_nonneg h.cost hm) k.cost

theorem LogBounds.diagonal_local (h : LogBounds η C D A) (k : LogBounds η E F B)
    (a : X) (hl : ∀ i j, dist i a < M → dist j a < M → A i j = B i j) :
    |matrixLog A a a - matrixLog B a a| ≤ D*(C+E)*F*exp (-(η*M)) := by
  have he : Rows η (C+E) (A-B) := by
    simpa only [sub_sub_sub_cancel_right] using h.rows.difference k.rows
  have hz (i j : X) (hi : dist i a < M) (hj : dist j a < M) : (A-B) i j = 0 := by
    rw [Matrix.sub_apply,hl i j hi hj,sub_self]
  have hc : ContinuousOn (fun t => (logKernel A t - logKernel B t) a a) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (h.regular.continuous a a).sub (k.regular.continuous a a)
  rw [← Matrix.sub_apply,matrixLog_sub h.regular k.regular,Matrix.of_apply]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |(logKernel A t - logKernel B t) a a| ≤ D*(C+E)*F*exp (-(η*M)) := by
    rw [logKernel_compare h.regular k.regular ht]
    refine le_trans (Finset.single_le_sum
      (f := fun j => |((unitPencil A t)⁻¹*(A-B)*(unitPencil B t)⁻¹) a j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      ((h.inverse t ht).exterior_product he (k.inverse t ht) h.rate h.cost
        (add_nonneg h.size k.size) k.cost a M hz)
  have hi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    hc.abs.intervalIntegrable intervalIntegrable_const ht
  rw [intervalIntegral.integral_const] at hi
  simpa using hi

end KS.Decay
