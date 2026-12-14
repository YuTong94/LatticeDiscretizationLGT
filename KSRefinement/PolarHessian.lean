import KSRefinement.LineTaylor
import KSRefinement.PolarMatrix

/-!
# Identification of the Hessian by polarization

First restrict the Fréchet derivatives to lines. A symmetric second
derivative is determined by the diagonal values of its bilinear form.
-/
noncomputable section
namespace KS
open Filter Topology

namespace Smooth
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem along {f : E → F} {t : ℝ} {x : E} (h : DifferentiableAt ℝ f (t • x)) :
    HasDerivAt (fun s : ℝ => f (s • x)) (fderiv ℝ f (t • x) x) t := by
  have hl := (hasDerivAt_id' t).smul_const x
  rw [one_smul] at hl
  exact h.hasFDerivAt.comp_hasDerivAt t hl

theorem line_derivatives {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (x : E) :
    let g := fun t : ℝ => f (t • x)
    ContDiffAt ℝ 2 g 0 ∧ deriv g 0 = fderiv ℝ f 0 x ∧
      deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) 0 x x := by
  have hl : ContDiffAt ℝ 2 (fun t : ℝ => t • x) 0 := contDiffAt_id.smul contDiffAt_const
  have hc : ContDiffAt ℝ 2 f ((0:ℝ) • x) := by rwa [zero_smul]
  have he : deriv (fun t : ℝ => f (t • x)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (t • x) x := by
    filter_upwards [hl.continuousAt.eventually (hc.eventually (by simp))] with t ht
    exact (along (ht.differentiableAt (by norm_num))).deriv
  refine ⟨hc.comp 0 hl, he.eq_of_nhds.trans (by rw [zero_smul]), ?_⟩
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) ((0:ℝ) • x) := hc.fderiv_right (by norm_num)
  have hj := (along (hd.differentiableAt le_rfl)).clm_apply (hasDerivAt_const (0:ℝ) x)
  rw [map_zero,add_zero,zero_smul] at hj
  exact (hj.congr_of_eventuallyEq he).deriv

end Smooth
namespace Flat
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {f Q : (I → ℝ) → ℝ} {C : ℝ}

def hessian (f : (I → ℝ) → ℝ) (x : I → ℝ) : Matrix I I ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) x (unit i) (unit j)

theorem Quadratic.scale (hq : Quadratic Q) (x : I → ℝ) (t : ℝ) :
    Q (t • x) = t^2 * Q x := by
  suffices 2 * Q (t • x) = t^2 * (2 * Q x) by linarith only [this]
  rw [← hq, ← hq,Decay.quad,Decay.quad,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem hessian_diagonal (hf : ContDiffAt ℝ 2 f 0) (hq : Quadratic Q)
    (h : ∀ᶠ x in 𝓝 0, |f x - Q x| ≤ C*‖x‖^3) (x : I → ℝ) :
    f 0 = 0 ∧ fderiv ℝ f 0 x = 0 ∧ fderiv ℝ (fderiv ℝ f) 0 x x = 2*Q x := by
  obtain ⟨hg,hd,he⟩ := Smooth.line_derivatives hf x
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      (show Continuous (fun t : ℝ => t • x) from continuous_id.smul continuous_const).tendsto 0
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), |f (t • x) - t^2 * Q x| ≤ C*‖x‖^3*|t|^3 := by
    filter_upwards [ht.eventually h] with t h'
    rw [← hq.scale]
    exact h'.trans_eq (by rw [norm_smul,Real.norm_eq_abs]; ring)
  have hq' := Smooth.quadratic_line hg hh
  simpa only [zero_smul, hd, he] using hq'

theorem hessian_of_cubic (hf : ContDiffAt ℝ 2 f 0) (hq : Quadratic Q)
    (h : ∀ᶠ x in 𝓝 0, |f x - Q x| ≤ C*‖x‖^3) :
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ hessian f 0 = polar Q := by
  have hd := hessian_diagonal hf hq h
  refine ⟨(hd 0).1, ContinuousLinearMap.ext fun x => (hd x).2.1, ?_⟩
  have hs := hf.isSymmSndFDerivAt (by norm_num)
  ext i j
  have hp := (hd (unit i + unit j)).2.2
  simp only [map_add,ContinuousLinearMap.add_apply,hs (unit j) (unit i)] at hp
  rw [hessian,polar]
  linarith only [hp,(hd (unit i)).2.2,(hd (unit j)).2.2]

end Flat
end KS
