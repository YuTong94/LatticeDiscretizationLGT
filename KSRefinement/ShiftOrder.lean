import KSRefinement.PositiveWeight

/-!
# Monotone density ratios and shifted Gaussian laws
-/
noncomputable section
namespace KS.Quantile
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

theorem density_order {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h : ∀ x y, x ≤ y → f x * g y ≤ g x * f y) (r : ℝ) :
    (∫ x in Iic r, f x) * (∫ x, g x) ≤ (∫ x in Iic r, g x) * (∫ x, f x) := by
  rw [← integral_add_compl (s := Iic r) measurableSet_Iic hg,
    ← integral_add_compl (s := Iic r) measurableSet_Iic hf,
    mul_add, mul_add, mul_comm (∫ x in Iic r, f x) (∫ x in Iic r, g x)]
  apply add_le_add le_rfl
  rw [← integral_mul_const,← integral_mul_const]
  refine setIntegral_mono_on (hf.mul_const _).integrableOn (hg.mul_const _).integrableOn
    measurableSet_Iic (fun x hx => ?_)
  rw [← integral_const_mul,← integral_const_mul]
  exact setIntegral_mono_on (hg.const_mul _).integrableOn (hf.const_mul _).integrableOn
    measurableSet_Iic.compl fun y hy => h x y
      ((show x ≤ r from hx).trans (le_of_not_ge hy))

variable {t : ℝ≥0}

theorem gaussian_full (ht : t ≠ 0) (m : ℝ) : Full (gaussianReal m t) :=
  ⟨gaussianReal_absolutelyContinuous m ht,gaussianReal_absolutelyContinuous' m ht⟩

theorem mass_shift (t : ℝ≥0) (r d : ℝ) :
    mass (gaussianReal 0 t) (r - d) = mass (gaussianReal d t) r := by
  have he : (fun x : ℝ => x + d) ⁻¹' Iic r = Iic (r - d) := by
    ext x
    change x + d ≤ r ↔ x ≤ r - d
    rw [le_sub_iff_add_le]
  have h := gaussianReal_map_add_const (μ := 0) (v := t) d
  rw [zero_add] at h
  rw [mass,mass,← h,Measure.real_def,Measure.real_def,Measure.map_apply (by fun_prop)
    measurableSet_Iic,he]

theorem gaussian_mass (ht : t ≠ 0) (r m : ℝ) :
    mass (gaussianReal m t) r = ∫ x in Iic r, gaussianPDFReal m t x := by
  rw [mass,Measure.real_def,gaussianReal_apply_eq_integral m ht,ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg m t)

theorem set_integral_gaussian (ht : t ≠ 0) (m : ℝ) (p : ℝ → ℝ) (r : ℝ) :
    (∫ x in Iic r, p x ∂gaussianReal m t) = ∫ x in Iic r, p x * gaussianPDFReal m t x := by
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul ht,
    ← integral_indicator measurableSet_Iic]
  exact integral_congr_ae (ae_of_all _ fun x => by
    by_cases hx : x ∈ Iic r <;> simp [hx,mul_comm])

theorem shift_density (ht : t ≠ 0) (D x : ℝ) :
    gaussianPDFReal (D*t) t x = gaussianPDFReal 0 t x * exp (D*x-D^2*t/2) := by
  have h : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [gaussianPDFReal,gaussianPDFReal,mul_assoc _ (exp _) (exp _),← Real.exp_add]
  congr 2
  field_simp
  ring

theorem Positive.gaussian_integrable {p : ℝ → ℝ} (hp : Positive p) (m : ℝ) (t : ℝ≥0) :
    Integrable (fun x => p x * gaussianPDFReal m t x) := by
  obtain ⟨C,hC⟩ := hp.bound
  exact (integrable_gaussianPDFReal m t).bdd_mul (c := C) hp.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hC x)

theorem integral_gaussian (ht : t ≠ 0) (m : ℝ) (p : ℝ → ℝ) :
    (∫ x, p x ∂gaussianReal m t) = ∫ x, p x * gaussianPDFReal m t x := by
  rw [integral_gaussianReal_eq_integral_smul ht]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal _ _ _)]

end KS.Quantile
