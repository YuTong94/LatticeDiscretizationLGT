import KSRefinement.MatrixSensitivity

/-!
# First derivative of the logarithm along the real pencil

The inverse pencil occurs on both sides of the differentiated matrix.
Its row and column bounds preserve decay in the perturbation location.
-/
noncomputable section
namespace KS.Decay
open Smooth Flat Real Set
open scoped Matrix

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype I] [DecidableEq I]

theorem matDir_logKernel {H : E → Matrix I I ℝ} {x : E}
    (hs : ∀ i j, ContDiffAt ℝ (↑(1:ℕ)) (fun y => H y i j) x)
    (hr : PencilRegular (H x)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (u : E) :
    matDir (fun y => logKernel (H y) t) u x =
      (unitPencil (H x) t)⁻¹ * matDir H u x * (unitPencil (H x) t)⁻¹ := by
  let F (y : E) := H y - 1
  let P (y : E) := unitPencil (H y) t
  have hf (i j) : ContDiffAt ℝ (↑(1:ℕ)) (fun y => F y i j) x :=
    (hs i j).sub contDiffAt_const
  have hp (i j) : ContDiffAt ℝ (↑(1:ℕ)) (fun y => P y i j) x :=
    contDiffAt_const.add ((hf i j).const_smul t)
  have hd : (P x).det ≠ 0 := hr t ht
  have ha : matDir F u x = matDir H u x := by
    ext i j
    have hh := ((hs i j).differentiableAt (by simp)).hasFDerivAt.sub_const
      ((1 : Matrix I I ℝ) i j)
    exact DFunLike.congr_fun hh.fderiv u
  have hb : matDir P u x = t • matDir H u x := by
    rw [← ha]
    ext i j
    have hh := (((hf i j).differentiableAt (by simp)).hasFDerivAt.const_smul t).const_add
      ((1 : Matrix I I ℝ) i j)
    exact DFunLike.congr_fun hh.fderiv u
  have he : 1 - t • (F x * (P x)⁻¹) = (P x)⁻¹ := by
    have hh := Matrix.mul_nonsing_inv (P x) (isUnit_iff_ne_zero.mpr hd)
    change (1 + t • F x) * (P x)⁻¹ = 1 at hh
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at hh
    exact sub_eq_of_eq_add hh.symm
  change matDir (fun y => F y * (P y)⁻¹) u x = (P x)⁻¹ * matDir H u x * (P x)⁻¹
  rw [matDir_mul (fun i j => (hf i j).differentiableAt (by simp))
    (fun i j => (inv_smooth_entry hp hd i j).differentiableAt (by simp)),matDir_inv hp hd,hb,ha]
  calc
    _ = (1 - t • (F x * (P x)⁻¹)) * matDir H u x * (P x)⁻¹ := by
      simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_assoc,sub_eq_add_neg,Matrix.add_mul,Matrix.neg_mul,add_comm]
    _ = _ := by rw [he]

variable [PseudoMetricSpace I] {x : I → ℝ} {a b : KernelCost}
    {H : (I → ℝ) → Matrix I I ℝ} {C : ℝ}

def KernelCost.resolvent (a b : KernelCost) := (a.chain b).chain b

theorem RowResponse.log (h : RowResponse a H x)
    (hs : ∀ i j, ContDiffAt ℝ (↑(1:ℕ)) (fun y => H y i j) x)
    (hb : LogBounds b.rate C b.size (H x)) :
    RowResponse (a.resolvent b) (fun y => matrixLog (H y)) x := by
  intro k i j
  let f (q : (I → ℝ) × ℝ) := logKernel (H q.1) q.2 i j
  have hf : OnFiber 1 f x := log_kernel_smooth hs hb.regular i j
  change |fixedDir (intervalMean f) (unit k) x| ≤ _
  rw [hf.integral_dir,← Real.norm_eq_abs]
  have hh (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
      ‖OnFiber.fiberDir f (unit k) (x,t)‖ ≤ (a.resolvent b).weight i k := by
    rw [uIoc_of_le zero_le_one] at ht
    have ht' := Ioc_subset_Icc_self ht
    have he := (hf.dir_eq (unit k) t ht').eq_of_nhds
    rw [he,Real.norm_eq_abs]
    change |matDir (fun y => logKernel (H y) t) (unit k) x i j| ≤ _
    rw [matDir_logKernel hs hb.regular ht']
    exact ((h k).left (b := b) (hb.inverse t ht')).right (b := b) (hb.transpose t ht') i j
  simpa only [intervalMean,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hh

end KS.Decay
