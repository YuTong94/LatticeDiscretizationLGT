import KSRefinement.SiteRotation

/-!
# Linear combinations of finite shell insertions

A fixed contraction is linear in the current insertion, including
its radial average. The coefficients can record the power, number
of attachments and location of the first contracted pair.
-/
noncomputable section
namespace KS.Shell
open Decay Finset Filter Topology
open scoped Classical Matrix
variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
  {L n k : ℕ} {C D : ℝ} {v v' : ℕ → Row J → ℝ} {F G : Row J → ℝ}

namespace RegularTest

def mix (a : I → ℝ) (f : I → Row J → ℝ) (x : Row J) := ∑ i, a i * f i x

variable {f : I → Row J → ℝ} (a : I → ℝ)

theorem mix_deriv (hf : ∀ i, RegularTest (k+1) (f i)) (x : Row J) :
    HasFDerivAt (mix a f) (∑ i, a i • fderiv ℝ (f i) x) x :=
  HasFDerivAt.sum fun i _ => ((hf i).diff x).hasFDerivAt.const_mul _

theorem mix_part (hf : ∀ i, RegularTest (k+1) (f i)) (j : J) :
    partialD j (mix a f) = mix a (fun i => partialD j (f i)) := by
  funext x
  rw [partialD,(mix_deriv a hf x).fderiv,ContinuousLinearMap.sum_apply]
  simp only [mix,partialD,ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem mix_test (hf : ∀ i, RegularTest k (f i)) : RegularTest k (mix a f) := by
  induction k generalizing f with
  | zero =>
    refine ⟨∑ i, |a i| * (hf i).choose,continuous_finset_sum _ (fun i _ =>
      continuous_const.mul (hf i).continuous),fun x => ?_⟩
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((hf i).choose_spec.bound x)
        (abs_nonneg _)))
  | succ k ih =>
    refine succ (fun x => (mix_deriv a hf x).differentiableAt)
      ⟨∑ i, |a i| * (hf i).choose,fun x => ?_⟩ ?_
    · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((hf i).choose_spec.bound x)
          (abs_nonneg _)))
    intro j
    rw [mix_part a hf]
    exact ih (fun i => (hf i).part j)

theorem ray_mix (hf : ∀ i, RegularTest k (f i)) :
    ray 0 (mix a f) = mix a (fun i => ray 0 (f i)) := by
  funext x
  simp only [ray,mix,pow_zero,one_mul]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul]
  intro i _
  exact (show Continuous (fun t : ℝ => a i * f i (t • x)) from
    continuous_const.mul ((hf i).continuous.comp (by fun_prop))).intervalIntegrable _ _

theorem act_mix (hf : ∀ i, RegularTest 2 (f i)) (b : Contraction J L) :
    Contraction.act v b (mix a f) = mix a (fun i => Contraction.act v b (f i)) := by
  rcases b with ⟨j,_|l⟩
  · simp only [Contraction.act,Contraction.expose,mix_part a hf,
      ray_mix a (fun i => (hf i).part j),mix_part a (fun i => ((hf i).part j).average 0)]
  funext x
  simp only [Contraction.act,Contraction.expose,mix_part a hf,
    ray_mix a (fun i => (hf i).part j),mix,sum_mul,mul_assoc]

end RegularTest
end KS.Shell
