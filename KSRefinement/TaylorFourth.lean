import KSRefinement.TaylorBall

/-!
# Cubic residuals on normed spaces

The residual after degree two has a quadratic Lipschitz constant
on a ball of radius M. Its cubic part leaves a fourth-order error,
proved by differentiating on a ray and using the preceding cubic bound.
-/
noncomputable section
namespace KS.Smooth
open Metric Set
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {r C M : ℝ}

def residual (f : E → F) (x : E) := f x - f 0 - fderiv ℝ f 0 x - secondTerm f x

theorem residual_deriv (hf : DifferentiableAt ℝ f x) (hs : IsSymmSndFDerivAt ℝ f 0) :
    HasFDerivAt (residual f) (fderiv ℝ f x - fderiv ℝ f 0 - fderiv ℝ (fderiv ℝ f) 0 x) x :=
  (((hf.hasFDerivAt.sub_const (f 0)).sub (fderiv ℝ f 0).hasFDerivAt).sub
    (secondTerm_derivative hs x))

theorem residual_lipschitz (h : ∀ z, ‖z‖ < r → AtBound 3 f z C)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hm : M < r) :
    ‖residual f y - residual f x‖ ≤ C * M^2 * ‖y-x‖ := by
  have hh := h 0 (by rw [norm_zero]; exact ((norm_nonneg _).trans hx).trans_lt hm)
  have hs := (hh.lower (show 2 ≤ 3 by norm_num)).smooth.isSymmSndFDerivAt (by norm_num)
  have hd (z : E) (hz : z ∈ closedBall 0 M) :=
    (residual_deriv ((h z ((mem_closedBall_zero_iff.mp hz).trans_lt hm)).smooth.differentiableAt
      (by norm_num)) hs).hasFDerivWithinAt (s := closedBall 0 M)
  refine (convex_closedBall 0 M).norm_image_sub_le_of_norm_hasFDerivWithin_le hd ?_
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  intro z hz
  have hu := mem_closedBall_zero_iff.mp hz
  exact (ball_quadratic (fun z hz => (h z hz).fderiv_le) (hu.trans_lt hm)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) hh.nonneg)

def thirdTerm (f : E → F) (x : E) :=
  (3:ℝ)⁻¹ • (secondTerm (fderiv ℝ f) x) x

theorem secondTerm_scale (f : E → F) (x : E) (t : ℝ) :
    secondTerm f (t • x) = t^2 • secondTerm f x := by
  simp only [secondTerm,map_smul,ContinuousLinearMap.smul_apply,smul_smul,sq]
  congr 1
  ring

theorem thirdTerm_scale (f : E → F) (x : E) (t : ℝ) :
    thirdTerm f (t • x) = t^3 • thirdTerm f x := by
  simp only [thirdTerm,secondTerm_scale,ContinuousLinearMap.smul_apply,map_smul,smul_smul]
  congr 1
  ring

theorem fourth_ray {t : ℝ} (hf : DifferentiableAt ℝ f (t • x)) (hs : IsSymmSndFDerivAt ℝ f 0) :
    HasDerivAt (fun u : ℝ => residual f (u • x) - u^3 • thirdTerm f x)
      ((residual (fderiv ℝ f) (t • x)) x) t := by
  have hv := (hasDerivAt_id' t).smul_const x
  rw [one_smul] at hv
  have hd := ((residual_deriv hf hs).comp_hasDerivAt t hv).sub
    (((hasDerivAt_id' t).pow 3).smul_const (thirdTerm f x))
  convert hd using 1
  simp only [residual,secondTerm_scale,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    thirdTerm,smul_smul]
  norm_num
  ring_nf

theorem ball_fourth (h : ∀ z, ‖z‖ < r → AtBound 4 f z C) (hx : ‖x‖ < r) :
    ‖residual f x - thirdTerm f x‖ ≤ C * ‖x‖^4 := by
  have hh := h 0 (by rw [norm_zero]; exact (norm_nonneg x).trans_lt hx)
  have hs := (hh.lower (show 2 ≤ 4 by norm_num)).smooth.isSymmSndFDerivAt (by norm_num)
  have ht (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have hd (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) :=
    (fourth_ray (t := t) (x := x)
      ((h _ ((ht t hu).trans_lt hx)).smooth.differentiableAt (by norm_num))
      hs).hasDerivWithinAt (s := Icc (0:ℝ) 1)
  have hb (t : ℝ) (hu : t ∈ Icc (0:ℝ) 1) :
      ‖residual (fderiv ℝ f) (t • x) x‖ ≤ C * ‖x‖^4 := by
    have he := ball_cubic (fun z hz => (h z hz).fderiv_le) ((ht t hu).trans_lt hx)
    refine ((residual (fderiv ℝ f) (t • x)).le_opNorm x).trans ?_
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht t hu) _) hh.nonneg))
      (norm_nonneg _)
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hz : residual f 0 = 0 := by simp [residual,secondTerm]
  simpa only [one_smul,zero_smul,one_pow,zero_pow (by decide : 3 ≠ 0),hz,sub_zero,norm_one,
    mul_one] using he

end KS.Smooth
