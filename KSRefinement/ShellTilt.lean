import KSRefinement.YMStein
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The normalized perturbation and thermodynamic integration (10)

The cutoff may give a different bound on V in each volume. This bound
is used here only to justify integrability and differentiability.
-/

noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {V : X → ℝ} {u : ℝ}

structure Bounded (V : X → ℝ) : Prop where
  meas : Measurable V
  bound : ∃ b, ∀ x, |V x| ≤ b

def weight (V : X → ℝ) (u : ℝ) (x : X) : ℝ := exp (u * -V x)

def Z (μ : Measure X) (V : X → ℝ) (u : ℝ) : ℝ := ∫ x, weight V u x ∂μ

def tilt (μ : Measure X) (V : X → ℝ) (u : ℝ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (weight V u x / Z μ V u))

theorem Bounded.weight_meas (h : Bounded V) (u : ℝ) :
    Measurable (weight V u) := (measurable_const.mul h.meas.neg).exp

omit [MeasurableSpace X] in
theorem weight_pos (V : X → ℝ) (u : ℝ) (x : X) : 0 < weight V u x := exp_pos _

theorem Bounded.weight_bdd (h : Bounded V) (u : ℝ) :
    ∃ C, ∀ x, ‖weight V u x‖ ≤ C := by
  obtain ⟨b,hb⟩ := h.bound
  refine ⟨exp (|u| * b),fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _ _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)))

omit [IsProbabilityMeasure μ] in
theorem Bounded.integrable_weight_mul (h : Bounded V) (u : ℝ) {f : X → ℝ}
    (hf : Integrable f μ) : Integrable (fun x => weight V u x * f x) μ := by
  obtain ⟨C,hC⟩ := h.weight_bdd u
  exact hf.bdd_mul (c := C) (h.weight_meas u).aestronglyMeasurable (ae_of_all _ hC)

theorem Bounded.integrable_weight (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ]
    (u : ℝ) : Integrable (weight V u) μ := by
  simpa using h.integrable_weight_mul u (integrable_const (μ := μ) (1 : ℝ))

theorem Bounded.Z_pos (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ] (u : ℝ) :
    0 < Z μ V u := mgf_pos' (X := fun x => -V x) (t := u)
      (NeZero.ne μ) (h.integrable_weight μ u)

theorem Bounded.prob (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ] (u : ℝ) :
    IsProbabilityMeasure (tilt μ V u) := by
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((h.integrable_weight μ u).div_const _)
      (ae_of_all _ fun x => div_nonneg (weight_pos _ _ x).le (h.Z_pos μ u).le),
    integral_div]
  exact (congrArg ENNReal.ofReal (div_self (h.Z_pos μ u).ne')).trans ENNReal.ofReal_one

theorem Bounded.tilt_integral (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ]
    (u : ℝ) (f : X → ℝ) :
    (∫ x, f x ∂tilt μ V u) = (∫ x, weight V u x * f x ∂μ) / Z μ V u := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    ((h.weight_meas u).div_const _).ennreal_ofReal (ae_of_all _ fun _ => by simp), ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (weight_pos V u x).le (h.Z_pos μ u).le), smul_eq_mul]
  ring

theorem Bounded.integrable_tilt (h : Bounded V) (u : ℝ) {f : X → ℝ}
    (hf : Integrable f μ) : Integrable f (tilt μ V u) := by
  rw [tilt, integrable_withDensity_iff_integrable_smul'
    ((h.weight_meas u).div_const _).ennreal_ofReal (ae_of_all _ fun _ => by simp)]
  refine ((h.integrable_weight_mul u hf).div_const (Z μ V u)).congr (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal
    (div_nonneg (weight_pos V u x).le (h.Z_pos μ u).le), smul_eq_mul]
  ring

theorem thermodynamic (h : Bounded V) (μ : Measure X) [IsProbabilityMeasure μ] :
    -log (Z μ V 1) = ∫ u in (0:ℝ)..1, ∫ x, V x ∂tilt μ V u := by
  let Y := fun x => -V x
  have hi (u : ℝ) : u ∈ interior (integrableExpSet Y μ) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (h.integrable_weight μ))
  have hd (u : ℝ) : deriv (cgf Y μ) u = -(∫ x, V x ∂tilt μ V u) := by
    rw [deriv_cgf (hi u),h.tilt_integral]
    change (∫ x, -V x * weight V u x ∂μ) / Z μ V u = _
    simp_rw [neg_mul, integral_neg, neg_div, mul_comm (V _)]
  have hc : Continuous (deriv (cgf Y μ)) :=
    continuous_iff_continuousAt.mpr fun u => (analyticAt_cgf (hi u)).deriv.continuousAt
  have eq := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := 1) (cgf Y μ) rfl
    (fun u _ => (analyticAt_cgf (hi u)).differentiableAt) hc.continuousOn
  simp_rw [hd, intervalIntegral.integral_neg] at eq
  have hz : cgf Y μ 0 = 0 := by simp [cgf, mgf]
  rw [hz,sub_zero] at eq
  exact (congrArg Neg.neg eq.symm).trans (neg_neg _)

end KS.Shell
