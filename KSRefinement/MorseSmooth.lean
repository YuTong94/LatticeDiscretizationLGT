import KSRefinement.SegmentIntegral
import KSRefinement.EnergyWell
import KSRefinement.RootSmooth

/-!
# Smoothness and third-derivative symmetry of the Morse average

The derivative in a coordinate direction can be interchanged with a
Hessian index. This supplies spatial decay in the differentiation slot.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Set Filter Topology MeasureTheory
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {x v : I → ℝ}
  {f : (I → ℝ) → ℝ} {a : ℝ}

theorem hessian_smooth (hf : ∀ n : ℕ, ContDiffAt ℝ n f x) (i j : I) (n : ℕ) :
    ContDiffAt ℝ n (fun y => hessian f y i j) x := by
  have hd := ((hf (n+1+1)).fderiv_right (m := n+1) (by simp)).fderiv_right
    (m := n) (by simp)
  exact (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem hessian_slot (hf : ContDiffAt ℝ 3 f x) (i j k : I) :
    fderiv ℝ (fun y => hessian f y i j) x (unit k) =
      fderiv ℝ (fun y => hessian f y k j) x (unit i) := by
  let G := fderiv ℝ f
  have hg : ContDiffAt ℝ 2 G x := hf.fderiv_right (by norm_num)
  have he (l : I) (u : I → ℝ) : fderiv ℝ (fun y => hessian f y l j) x u =
      fderiv ℝ (fderiv ℝ G) x u (unit l) (unit j) := by
    have hh := (ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp x
      ((ContinuousLinearMap.apply ℝ ((I → ℝ) →L[ℝ] ℝ) (unit l)).hasFDerivAt.comp x
        (twice hg).hasFDerivAt)
    exact DFunLike.congr_fun hh.fderiv u
  rw [he,he,hg.isSymmSndFDerivAt (by norm_num) (unit k) (unit i)]

def morseWeight (t : ℝ) := 2*(1-t)

theorem continuous_morseWeight : Continuous morseWeight :=
  continuous_const.mul (continuous_const.sub continuous_id)

variable (hf : ∀ y, ‖y‖ ≤ 2*a → ∀ n : ℕ, ContDiffAt ℝ n f y)
  (hx : ‖x‖ ≤ a) (hv : ‖v‖ < a)
include hf hx hv

theorem morse_smooth (n : ℕ) :
    ContDiffAt ℝ n (entries ∘ morseMatrix f x) v := by
  apply contDiffAt_pi.mpr
  rintro ⟨i,j⟩
  exact segment_smooth continuous_morseWeight hx hv
    (g := fun y => hessian f y i j) (fun y hy => hessian_smooth (hf y hy) i j) n

theorem morse_velocity (i j : I) (u : I → ℝ) :
    fderiv ℝ (entries ∘ morseMatrix f x) v u (i,j) =
      ∫ t in (0:ℝ)..1, morseWeight t*t *
        fderiv ℝ (fun y => hessian f y i j) (x+t • v) u := by
  let g := fun y => hessian f y i j
  have hg (y : I → ℝ) (hy : ‖y‖ ≤ 2*a) : ContDiffAt ℝ 1 g y :=
    hessian_smooth (hf y hy) i j 1
  have ha := hasFDerivAt_pi'.mp
    (((morse_smooth hf hx hv 1).differentiableAt (by simp)).hasFDerivAt) (i,j)
  have hd := segment_derivative continuous_morseWeight hx hv hg
  have he := ha.unique hd
  have hi := segment_integrable (continuous_morseWeight.mul continuous_id) hx hv.le
    (g := fderiv ℝ g) (fun y hy => ((hg y hy).fderiv_right (m := 0) (by simp)).continuousAt)
  exact (DFunLike.congr_fun he u).trans (ContinuousLinearMap.intervalIntegral_apply hi u)

theorem morse_slot (i j k : I) :
    fderiv ℝ (entries ∘ morseMatrix f x) v (unit k) (i,j) =
      fderiv ℝ (entries ∘ morseMatrix f x) v (unit i) (k,j) := by
  rw [morse_velocity hf hx hv,morse_velocity hf hx hv]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (_ * ·) (hessian_slot (hf _ (within_twice hx hv.le ht) 3) i j k)

end KS.Flat
