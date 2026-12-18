/-
Adapted from yang-mills-group/OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/Primitives/CONNECTED_GAUSSIAN_CUMULANTS/Stein.lean.
Apache-2.0. See third_party/OpenAI-YM-20261028/{LICENSE,NOTICE}.
The row calculus, density conversion and integration-by-parts arguments
are ported to 4.19. This version uses independent coordinates of variance t,
derives the density via KS.ProductLaw.piDensity and includes the variance
factor needed in the conditional integration formula.
-/
import KSRefinement.YMGaussian

/-!
# Gaussian integration by parts at general positive variance

The hypotheses on the three integrals here can be checked for each
finite volume. No such integral is estimated by a dimension dependent
constant in the identity.
-/

noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {J : Type} [Fintype J] {t : ℝ≥0}

lemma density_transfer (ht : t ≠ 0) (g : Row J → ℝ) :
    (Integrable g (law J t) ↔ Integrable (fun x => density t x * g x)) ∧
    (∫ x, g x ∂law J t) = ∫ x, density t x * g x := by
  have hf : Measurable fun x : Row J => ENNReal.ofReal (density t x) :=
    (show Differentiable ℝ (density (J := J) t) from fun x =>
      (density_deriv t x).differentiableAt).continuous.measurable.ennreal_ofReal
  have hb : ∀ᵐ x ∂(volume : Measure (Row J)), ENNReal.ofReal (density t x) < ⊤ :=
    Filter.Eventually.of_forall fun x => by simp
  rw [law_density ht, integrable_withDensity_iff_integrable_smul' hf hb,
    integral_withDensity_eq_integral_toReal_smul hf hb]
  simp [ENNReal.toReal_ofReal (density_pos ht _).le]

theorem weighted_stein (ht : t ≠ 0) (w : Row J) (g : Row J → ℝ) (h : Differentiable ℝ g)
    (hg : Integrable g (law J t))
    (hi : Integrable (fun x => pair w x * g x) (law J t))
    (hd : Integrable (fun x => fderiv ℝ g x w) (law J t)) :
    (∫ x, pair w x * g x ∂law J t) = (t : ℝ) * ∫ x, fderiv ℝ g x w ∂law J t := by
  have he (x : Row J) : fderiv ℝ (density t) x w * g x =
      -(t : ℝ)⁻¹ * (density t x * (pair w x * g x)) := by
    rw [(density_deriv t x).fderiv, _root_.smul_apply, plane_read,
      pair_comm x w, smul_eq_mul]
    ring
  have hp : Integrable (fun x => fderiv ℝ (density t) x w * g x) := by
    simp_rw [he]
    exact ((density_transfer ht _).1.mp hi).const_mul _
  have hk := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hp
    ((density_transfer ht _).1.mp hd) ((density_transfer ht _).1.mp hg)
    (fun x _ => (density_deriv t x).differentiableAt) (fun x _ => h x)
  rw [(density_transfer ht _).2, (density_transfer ht _).2, hk]
  simp_rw [he, integral_const_mul]
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  field_simp

theorem ibp_free (ht : t ≠ 0) (i : J) (g : Row J → ℝ) (h : Differentiable ℝ g)
    (hg : Integrable g (law J t))
    (hi : Integrable (fun x => x i * g x) (law J t))
    [DecidableEq J]
    (hd : Integrable (fun x => fderiv ℝ g x (Pi.single i 1)) (law J t)) :
    (∫ x, x i * g x ∂law J t) = (t : ℝ) * ∫ x, fderiv ℝ g x (Pi.single i 1) ∂law J t := by
  have he (x : Row J) : pair (Pi.single i 1) x = x i := by
    simp [pair, Pi.single_apply]
  simp_rw [← he] at hi ⊢
  exact weighted_stein ht _ g h hg hi hd

end KS.Shell
