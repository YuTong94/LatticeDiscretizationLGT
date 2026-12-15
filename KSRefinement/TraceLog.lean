import KSRefinement.DeterminantSlope
import KSRefinement.LogIntegral
import KSRefinement.LogPencil

/-!
# Trace of the logarithm along the line from identity

The integral also works for nonsymmetric matrices provided the segment
stays invertible. In particular this covers the second factor in (8).
-/
noncomputable section
namespace KS.Decay
open Matrix Real Finset Set MeasureTheory

variable {X : Type} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}

def unitPencil (H : Matrix X X ℝ) (t : ℝ) := 1 + t • (H-1)

def logKernel (H : Matrix X X ℝ) (t : ℝ) := (H-1) * (unitPencil H t)⁻¹

def matrixLog (H : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => ∫ t in (0:ℝ)..1, logKernel H t i j

def PencilRegular (H : Matrix X X ℝ) := ∀ t ∈ Icc (0:ℝ) 1, (unitPencil H t).det ≠ 0

omit [Fintype X] in
theorem unitPencil_eq (H : Matrix X X ℝ) (t : ℝ) :
    unitPencil H t = (1-t) • (1 : Matrix X X ℝ) + t • H := by
  rw [unitPencil,smul_sub,sub_smul,one_smul]
  abel

namespace PencilRegular
variable (h : PencilRegular H)
include h

theorem continuous (i j : X) : ContinuousOn (fun t => logKernel H t i j) (Icc (0:ℝ) 1) := by
  have ha : Continuous (unitPencil H) :=
    continuous_const.add (continuous_id.smul continuous_const)
  intro t ht
  have hi : ContinuousAt Ring.inverse (unitPencil H t).det := by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ (h t ht)
  have hx : ContinuousAt (fun s => (unitPencil H s)⁻¹) t :=
    (continuousAt_matrix_inv _ hi).comp ha.continuousAt
  have hk : ContinuousAt (logKernel H) t := continuousAt_const.mul hx
  have he : Continuous (fun M : Matrix X X ℝ => M i j) := continuous_id.matrix_elem i j
  exact (he.continuousAt.comp hk).continuousWithinAt

theorem derivative {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => log (unitPencil H s).det) (trace (logKernel H t)) t := by
  rw [logKernel,trace_mul_comm]
  refine log_det_derivative (h t ht) ?_
  intro i j
  simp only [unitPencil,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  simpa using ((hasDerivAt_id' t).mul_const ((H-1) i j)).const_add ((1 : Matrix X X ℝ) i j)

theorem trace_log : trace (matrixLog H) = log H.det := by
  have hc (i : X) (_ : i ∈ Finset.univ) :
      ContinuousOn (fun t => logKernel H t i i) (uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact h.continuous i i
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => log (unitPencil H t).det) (f' := fun t => trace (logKernel H t))
    (a := 0) (b := 1) (fun t ht => h.derivative (by rwa [Set.uIcc_of_le zero_le_one] at ht))
    (continuousOn_finset_sum _ hc).intervalIntegrable
  change (∫ t in (0:ℝ)..1, ∑ i, logKernel H t i i) = _ at hf
  rw [intervalIntegral.integral_finset_sum (fun i hi => (hc i hi).intervalIntegrable)] at hf
  simpa only [unitPencil,one_smul,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,zero_smul,add_zero,det_one,log_one,
    sub_zero] using hf

theorem rows [PseudoMetricSpace X] {η C : ℝ}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Rows η C (logKernel H t)) :
    Rows η C (matrixLog H) := integrated_rows _ h.continuous hb

end PencilRegular
end KS.Decay
