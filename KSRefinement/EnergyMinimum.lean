import KSRefinement.MinimumScale

/-!
# Minimization in the full Gaussian chart
-/
noncomputable section
namespace KS.Flat
open Decay Metric Axial Block Filter
open scoped Matrix Classical Topology

variable {I : Type} [Fintype I] [DecidableEq I]
  {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {A : Interaction S} {m : ℕ} {t δ d r θ U V D M b a c η W : ℝ}

theorem gradient_pairing {f : (I → ℝ) → ℝ} {x : I → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∃ L : (I → ℝ) →L[ℝ] ℝ, HasFDerivAt f L x ∧ ∀ v, L v = ∑ i, v i * gradVec f x i :=
  ⟨_,(hf.differentiableAt (by norm_num)).hasFDerivAt,fderiv_grad _ _⟩

structure InteriorMinimum (f : (I → ℝ) → ℝ) (a b K : ℝ) (x : I → ℝ) : Prop where
  interior : ‖x‖ < a
  size : ‖x‖ ≤ K
  stationary : gradVec f x = 0
  unique : ∀ y, ‖y‖ ≤ 2*a → gradVec f y = 0 → y = x
  growth : ∀ y, ‖y‖ ≤ 2*a → f x + b * mass (y-x)/2 ≤ f y
  strict : ∀ y, ‖y‖ ≤ 2*a → y ≠ x → f x < f y
  iteration : Tendsto (fun n : ℕ => (Decay.correction (hessian f 0) (gradVec f))^[n] 0) atTop (𝓝 x)

theorem minimum_of_critical {f : (I → ℝ) → ℝ} (hb : 0 < b)
    (hs : ∀ z, ‖z‖ ≤ 2*a → ContDiffAt ℝ 2 f z)
    (hg : ∀ z, ‖z‖ ≤ 2*a → Gap b (hessian f z))
    {x : I → ℝ} (hx : ‖x‖ < a) (hz : gradVec f x = 0)
    (hk : ‖x‖ ≤ U)
    (hi : Tendsto (fun n : ℕ => (Decay.correction (hessian f 0) (gradVec f))^[n] 0) atTop (𝓝 x)) :
    InteriorMinimum f a b U x := by
  have h₂ : ‖x‖ ≤ 2*a := by linarith [norm_nonneg x]
  have hl (z) (h : z ∈ closedBall (0 : I → ℝ) (2*a)) := hs z (mem_closedBall_zero_iff.mp h)
  have growth (u v) (hu : ‖u‖ ≤ 2*a) (hv : ‖v‖ ≤ 2*a) (he : gradVec f u = 0) :=
    critical_growth f (gradVec f) (hessian f) (fun z h => gradient_pairing (hl z h))
      (fun z h => gradVec_derivative (hl z h))
      (fun z h => hg z (mem_closedBall_zero_iff.mp h))
      (mem_closedBall_zero_iff.mpr hu) (mem_closedBall_zero_iff.mpr hv) he
  have strict (y) (hy : ‖y‖ ≤ 2*a) (hne : y ≠ x) : f x < f y := by
    obtain ⟨i,he⟩ := Function.ne_iff.mp hne
    have hp : 0 < mass (y-x) := (sq_pos_of_ne_zero
      (show (y-x) i ≠ 0 from sub_ne_zero.mpr he)).trans_le
      (Finset.single_le_sum (f := fun j => ((y-x) j)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
    exact (lt_add_of_pos_right _ (half_pos (mul_pos hb hp))).trans_le (growth x y h₂ hy hz)
  refine ⟨hx,hk,hz,?_,fun y hy => growth x y h₂ hy hz,strict,hi⟩
  intro y hy he
  by_contra hn
  exact (not_le_of_gt (strict y hy hn)) ((le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hb.le (mass_nonneg (x-y))) zero_le_two)).trans (growth y x hy h₂ he))

namespace MinimumScale
variable (h : MinimumScale k d θ U V D M b a c η W)
include h

theorem minimize (he : EnergyBounds N T k B A m t δ r d θ U V D M)
    (hA : A.Regular) (ht : |t| ≤ 1) (hδ : δ ≤ c)
    (hf : Gap b (referenceHessian N T k B (freeEnergy A m t B))) :
    ∃ x : Source N T k → ℝ,
      InteriorMinimum (constrainedEnergy A m t B r) a (b/4) (2*(W/(b/4/2))*M*δ) x ∧
      flatProjection (baseMatrix N T k B) *ᵥ x = 0 := by
  letI := fineMetric N T k
  let f := (constrainedEnergy A m t B r : (Source N T k → ℝ) → ℝ)
  have hb : 0 < b/4 := div_pos h.lower (by norm_num)
  have hw := h.numerator
  have hu : a ≤ d := by linarith only [h.radius,h.inside]
  have hz : ‖(0 : Source N T k → ℝ)‖ ≤ 2*a := by rw [norm_zero]; linarith only [h.radius]
  have ho : Functions η W (b/4) (U+b/4) (hessian f 0) := h.at_point he hA ht hδ hf hz
  have hn := mul_le_mul_of_nonneg_left
    (he.gradient.trans (mul_le_mul_of_nonneg_left hδ h.cost))
    (show 0 ≤ W/(b/4/2) by positivity)
  have hd := remainder_of_rows (r := a) (H := hessian f 0) (gradVec f) (hessian f)
    h.rate.le (mul_nonneg h.lip h.radius.le)
    (fun z h' => gradVec_derivative (he.regular z ((mem_closedBall_zero_iff.mp h').trans hu) 2))
    (fun z h' => by
      have hv := mem_closedBall_zero_iff.mp h'
      have he' := he.rows.change 0 (mem_closedBall_self (h.radius.le.trans hu))
        z (mem_closedBall_zero_iff.mpr (hv.trans hu))
      rw [sub_zero] at he'
      exact he'.mono (mul_le_mul_of_nonneg_left hv h.lip))
  obtain ⟨x,hx,hz',_,hk,hi⟩ := ho.2.1.critical h.decay.le hw hb h.radius (gradVec f)
    h.contraction (hn.trans_lt h.gradient) hd
  refine ⟨x,minimum_of_critical hb (fun z h' => he.regular z (h'.trans h.inside.le) 2)
    (fun z h' => (h.at_point he hA ht hδ hf h').1) hx hz' ?_ hi, he.stationary x (hx.le.trans hu) hz'⟩
  exact hk.trans ((mul_le_mul_of_nonneg_left he.gradient (by positivity)).trans_eq (by ring))

end MinimumScale
end KS.Flat
