import KSRefinement.AtBound
import KSRefinement.EulerTaylor

/-!
# A dimension-independent second-order expansion in the maximum norm

A mean value estimate for the Hessian bounds the quadratic remainder
of the first derivative. Integrating the remainder once more gives
a cubic bound without any dimension factors.
-/
noncomputable section
namespace KS.Smooth
open Metric Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : E → F} {x y : E} {r C : ℝ}

theorem AtBound.fderiv_le (h : AtBound (n+1) f x C) :
    AtBound n (fderiv ℝ f) x C := by
  refine ⟨h.nonneg,h.smooth.fderiv_right (by simp),fun j hj => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.estimate _ (Nat.succ_le_succ hj)

theorem ball_lipschitz (h : ∀ z, ‖z‖ < r → AtBound 1 f z C)
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖f y - f x‖ ≤ C * ‖y-x‖ :=
  (convex_ball (0:E) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (h z (mem_ball_zero_iff.mp hz)).smooth.differentiableAt (by simp))
    (fun z hz => (h z (mem_ball_zero_iff.mp hz)).fderiv_le.value)
    (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)

theorem ball_quadratic (h : ∀ z, ‖z‖ < r → AtBound 2 f z C) (hx : ‖x‖ < r) :
    ‖f x - f 0 - fderiv ℝ f 0 x‖ ≤ C * ‖x‖^2 := by
  have h₀ : ‖(0:E)‖ < r := by rw [norm_zero]; exact (norm_nonneg x).trans_lt hx
  have hd (z) (hz : ‖z‖ ≤ ‖x‖) :=
    ((h z (hz.trans_lt hx)).smooth.differentiableAt (by norm_num)).hasFDerivAt.sub_const (f 0)
  apply Flat.quadratic_remainder (f := fun z => f z - f 0) _ (h x hx).nonneg (sub_self _)
    (fun z hz => (hd z hz).differentiableAt)
  intro z hz v
  rw [(hd z hz).fderiv]
  have hh := ball_lipschitz (fun z hz => (h z hz).fderiv_le) h₀ (hz.trans_lt hx)
  rw [sub_zero] at hh
  exact ((fderiv ℝ f z - fderiv ℝ f 0).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

def secondTerm (f : E → F) (x : E) :=
  (2:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ f) 0 x x

theorem secondTerm_derivative (h : IsSymmSndFDerivAt ℝ f 0) (x : E) :
    HasFDerivAt (secondTerm f) (fderiv ℝ (fderiv ℝ f) 0 x) x := by
  let B := fderiv ℝ (fderiv ℝ f) 0
  have he := (B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).const_smul (2:ℝ)⁻¹
  convert! he using 1
  ext v
  change B x v = (2:ℝ)⁻¹ • (B x v + B v x)
  rw [show B v x = B x v from h.eq v x,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem ball_cubic (h : ∀ z, ‖z‖ < r → AtBound 3 f z C) (hx : ‖x‖ < r) :
    ‖f x - f 0 - fderiv ℝ f 0 x - secondTerm f x‖ ≤ C * ‖x‖^3 := by
  let R := fun z => f z - f 0 - fderiv ℝ f 0 z - secondTerm f z
  have h₀ : ‖(0:E)‖ < r := by rw [norm_zero]; exact (norm_nonneg x).trans_lt hx
  have hs := ((h 0 h₀).lower (show 2 ≤ 3 by norm_num)).smooth.isSymmSndFDerivAt (by norm_num)
  have hd (z) (hz : z ∈ closedBall 0 ‖x‖) :
      HasFDerivAt R (fderiv ℝ f z - fderiv ℝ f 0 - fderiv ℝ (fderiv ℝ f) 0 z) z :=
    ((((h z ((mem_closedBall_zero_iff.mp hz).trans_lt hx)).smooth.differentiableAt
      (by norm_num)).hasFDerivAt.sub_const (f 0)).sub
        (fderiv ℝ f 0).hasFDerivAt).sub (secondTerm_derivative hs z)
  have hb (z) (hz : z ∈ closedBall 0 ‖x‖) : ‖fderiv ℝ R z‖ ≤ C * ‖x‖^2 := by
    rw [(hd z hz).fderiv]
    have hu := mem_closedBall_zero_iff.mp hz
    exact (ball_quadratic (fun z hz => (h z hz).fderiv_le) (hu.trans_lt hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (h x hx).nonneg)
  have he := (convex_closedBall 0 ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).differentiableAt) hb (mem_closedBall_self (norm_nonneg x))
    (mem_closedBall_zero_iff.mpr le_rfl)
  have hr : R 0 = 0 := by simp [R,secondTerm]
  rw [hr,sub_zero,sub_zero,mul_assoc,← pow_succ] at he
  exact he

end KS.Smooth
