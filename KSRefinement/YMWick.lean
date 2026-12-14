/-
Adapted from yang-mills-group/OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/PertExtension/GaussianIBP.lean.
Apache-2.0. See third_party/OpenAI-YM-20261028/{LICENSE,NOTICE}.
The product, erased-factor differentiation and recursion correspond
to GaussianScore.Law.product, diffSum, diffSum_on and recursion.
Here the rows are on the KS independent coordinates, possibly with
singular joint covariance. The proof uses the shell integration by parts
and the Fréchet product rule in Mathlib 4.19.
-/
import KSRefinement.GaussianMoments
import KSRefinement.ShellParts

/-!
# The Gaussian pairing recursion for linear images of a shell

The labels index occurrences, so coinciding rows still contribute once
for each occurrence.
-/
noncomputable section
namespace KS.Shell.Wick
open MeasureTheory Finset
open scoped NNReal

variable {I J : Type} [Fintype J] {t : ℝ≥0}

def product (q : I → Row J) (s : Finset I) (x : Row J) := ∏ i ∈ s, pair (q i) x

theorem moments (q : I → Row J) (s : Finset I) (t : ℝ≥0) :
    Moments (law J t) (product q s) :=
  Moments.prod s fun i => moments_pair t (q i)

variable [DecidableEq I] (q : I → Row J) (s : Finset I)

theorem deriv (x : Row J) : HasFDerivAt (product q s)
    (∑ i ∈ s, product q (s.erase i) x • plane (q i)) x :=
  HasFDerivAt.finset_prod (g := fun i => pair (q i)) (g' := fun i => plane (q i))
    (u := s) (fun _ _ => pair_deriv _ _)

theorem diffSum (w x : Row J) :
    fderiv ℝ (product q s) x w = ∑ i ∈ s, product q (s.erase i) x * pair (q i) w := by
  rw [(deriv q s x).fderiv,ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, plane_read]

theorem deriv_integrable (t : ℝ≥0) (w : Row J) :
    Integrable (fun x => fderiv ℝ (product q s) x w) (law J t) := by
  simp_rw [diffSum]
  exact integrable_finset_sum s (fun i _ =>
    (moments q (s.erase i) t).integrable.mul_const _)

theorem deriv_mean {μ : Measure (Row J)} (w : Row J)
    (hi : ∀ r, Integrable (product q r) μ) :
    (∫ x, fderiv ℝ (product q s) x w ∂μ) =
    ∑ i ∈ s, (∫ x, product q (s.erase i) x ∂μ) * pair (q i) w := by
  simp_rw [diffSum]
  rw [integral_finset_sum s (fun i _ => (hi (s.erase i)).mul_const _)]
  simp_rw [integral_mul_const]

theorem recursion (ht : t ≠ 0) (w : Row J) :
    (∫ x, pair w x * product q s x ∂law J t) =
    (t : ℝ) * ∑ i ∈ s, (∫ x, product q (s.erase i) x ∂law J t) * pair (q i) w := by
  rw [weighted_stein ht w (product q s) (fun x => (deriv q s x).differentiableAt)
    (moments q s t).integrable ((moments_pair t w).mul (moments q s t)).integrable
    (deriv_integrable q s t w), deriv_mean q s w (fun r => (moments q r t).integrable)]

end KS.Shell.Wick
