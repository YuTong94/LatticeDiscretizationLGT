import KSRefinement.ShellTilt

/-!
# The exact tilted integration-by-parts step (11)

Both terms have a positive power of the variance. The second term
differentiates the perturbation only at the contracted coordinate.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Real
open scoped NNReal

variable {J : Type} [Fintype J] {t : ℝ≥0} {V f : Row J → ℝ}

theorem weight_deriv (hV : Differentiable ℝ V) (u : ℝ) (x : Row J) :
    HasFDerivAt (weight V u)
      (weight V u x • (u • -fderiv ℝ V x)) x :=
  (((hV x).hasFDerivAt.neg.const_mul u).exp)

theorem tilted_stein (ht : t ≠ 0) (hv : Bounded V) (hV : Differentiable ℝ V) (u : ℝ)
    (w : Row J) (hf : Differentiable ℝ f) (h₀ : Integrable f (law J t))
    (h₁ : Integrable (fun x => pair w x * f x) (law J t))
    (h₂ : Integrable (fun x => fderiv ℝ f x w) (law J t))
    (h₃ : Integrable (fun x => f x * fderiv ℝ V x w) (law J t)) :
    (∫ x, pair w x * f x ∂tilt (law J t) V u) =
      (t : ℝ) * (∫ x, fderiv ℝ f x w ∂tilt (law J t) V u) -
      (t : ℝ) * u * ∫ x, f x * fderiv ℝ V x w ∂tilt (law J t) V u := by
  let g := fun x => weight V u x * f x
  have hg : Differentiable ℝ g := fun x =>
    ((weight_deriv hV u x).mul (hf x).hasFDerivAt).differentiableAt
  have hd (x : Row J) : fderiv ℝ g x w =
      weight V u x * fderiv ℝ f x w - u * (weight V u x * (f x * fderiv ℝ V x w)) := by
    rw [show fderiv ℝ g x = _ from ((weight_deriv hV u x).mul (hf x).hasFDerivAt).fderiv]
    simp
    ring
  have he (x : Row J) : pair w x * g x = weight V u x * (pair w x * f x) := by
    unfold g
    ring
  have hi : Integrable (fun x => pair w x * g x) (law J t) := by
    simp_rw [he]
    exact hv.integrable_weight_mul u h₁
  have hp := hv.integrable_weight_mul u h₂
  have hq := (hv.integrable_weight_mul u h₃).const_mul u
  have hj : Integrable (fun x => fderiv ℝ g x w) (law J t) := by
    simp_rw [hd]
    exact hp.sub hq
  have eq := weighted_stein ht w g hg (hv.integrable_weight_mul u h₀) hi hj
  simp_rw [hd,he] at eq
  rw [integral_sub hp hq, integral_const_mul] at eq
  rw [hv.tilt_integral, hv.tilt_integral, hv.tilt_integral, eq]
  ring

theorem ibp [DecidableEq J] (ht : t ≠ 0) (hv : Bounded V) (hV : Differentiable ℝ V)
    (u : ℝ) (i : J) (hf : Differentiable ℝ f) (h₀ : Integrable f (law J t))
    (h₁ : Integrable (fun x => x i * f x) (law J t))
    (h₂ : Integrable (fun x => fderiv ℝ f x (Pi.single i 1)) (law J t))
    (h₃ : Integrable (fun x => f x * fderiv ℝ V x (Pi.single i 1)) (law J t)) :
    (∫ x, x i * f x ∂tilt (law J t) V u) =
      (t : ℝ) * (∫ x, fderiv ℝ f x (Pi.single i 1) ∂tilt (law J t) V u) -
      (t : ℝ) * u * ∫ x, f x * fderiv ℝ V x (Pi.single i 1) ∂tilt (law J t) V u := by
  have he (x : Row J) : pair (Pi.single i 1) x = x i := by
    simp [pair, Pi.single_apply]
  simp_rw [← he] at h₁ ⊢
  exact tilted_stein ht hv hV u _ hf h₀ h₁ h₂ h₃

end KS.Shell
