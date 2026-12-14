import KSRefinement.ShiftOrder

/-!
# A shift of Dt bounds the change of every scalar quantile

A ratio inequality suffices, so no derivative is required after taking
marginals. It also covers measurable parameters with no smooth dependence.
-/
noncomputable section
namespace KS.Quantile
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

def RatioBound (p : ℝ → ℝ) (D : ℝ) :=
  ∀ x y, p x ≤ exp (D * |x-y|) * p y

variable {t : ℝ≥0} {D : ℝ} {p : ℝ → ℝ}

theorem RatioBound.cross (h : RatioBound p D) (ht : t ≠ 0)
    (x y : ℝ) (hx : x ≤ y) :
    gaussianPDFReal (D*t) t x * (p y * gaussianPDFReal 0 t y) ≤
    p x * gaussianPDFReal 0 t x * gaussianPDFReal (D*t) t y := by
  have h₁ := h y x
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at h₁
  have he : exp (D*x - D^2*t/2) * exp (D*(y-x)) = exp (D*y - D^2*t/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (gaussianPDFReal_nonneg _ _ _))
    (gaussianPDFReal_nonneg _ _ _)).trans
  rw [shift_density ht, shift_density ht D y, ← he]
  exact le_of_eq (by ring)

theorem RatioBound.reverse_cross (h : RatioBound p D) (ht : t ≠ 0)
    (x y : ℝ) (hx : x ≤ y) :
    p x * gaussianPDFReal 0 t x * gaussianPDFReal (-D*t) t y ≤
    gaussianPDFReal (-D*t) t x * (p y * gaussianPDFReal 0 t y) := by
  have h₁ := h x y
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h₁
  have he : exp (-D*y - (-D)^2*t/2) * exp (D* -(x-y)) = exp (-D*x - (-D)^2*t/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (gaussianPDFReal_nonneg _ _ _))
    (gaussianPDFReal_nonneg _ _ _)).trans
  rw [shift_density ht (-D) y, shift_density ht (-D) x, ← he]
  exact le_of_eq (by ring)

theorem sandwich (hp : Positive p) (h : RatioBound p D) (ht : t ≠ 0) (r : ℝ) :
    mass (gaussianReal 0 t) (r - D*t) ≤ mass (weighted (gaussianReal 0 t) p) r ∧
    mass (weighted (gaussianReal 0 t) p) r ≤ mass (gaussianReal 0 t) (r + D*t) := by
  have h₁ := density_order (integrable_gaussianPDFReal (D*t) t)
    (hp.gaussian_integrable 0 t) (h.cross ht) r
  have h₂ := density_order (hp.gaussian_integrable 0 t)
    (integrable_gaussianPDFReal (-D*t) t) (h.reverse_cross ht) r
  rw [integral_gaussianPDFReal_eq_one _ ht,mul_one] at h₁ h₂
  rw [mass_shift,show r+D*t = r-(-D*t) by ring,mass_shift,gaussian_mass ht,gaussian_mass ht]
  unfold mass
  rw [hp.event _ measurableSet_Iic,le_div_iff₀ (hp.total _),div_le_iff₀ (hp.total _),
    set_integral_gaussian ht,integral_gaussian ht]
  exact ⟨h₁,h₂⟩

theorem scalar {A : Type} [MeasurableSpace A] {q : A → ℝ → ℝ}
    (hp : Positive (Function.uncurry q)) (h : ∀ a, RatioBound (q a) D)
    (ht : t ≠ 0) (hd : 0 ≤ D) :
    Between (gaussianReal 0 t) (fun a => weighted (gaussianReal 0 t) (q a)) (D*t) := by
  have he (a : A) : Positive (q a) := hp.comp (measurable_const.prodMk measurable_id)
  exact ⟨gaussian_full ht _, fun a => (he a).full (gaussian_full ht _),
    hp.measurable_mass _, by positivity, fun a => sandwich (he a) (h a) ht⟩

end KS.Quantile
