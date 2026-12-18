import KSRefinement.MeasureRatio
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Recovering pointwise densities from event comparisons

Use a version of the stopped density which agrees with a scaled trial
density on the exceptional null set. The resulting pointwise inequalities
hold everywhere, including off the regular support.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory Real Filter
open scoped Classical

variable {X : Type} [MeasurableSpace X] {μ ν ρ : Measure X} {f g : X → ℝ} {ε : ℝ}

structure Density (μ ρ : Measure X) (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f ρ
  event : ∀ s, MeasurableSet s → μ.real s = ∫ x in s, f x ∂ρ

theorem Density.total (h : Density μ ρ f) : μ.real Set.univ = ∫ x, f x ∂ρ := by
  simpa only [Measure.restrict_univ] using h.event _ MeasurableSet.univ

theorem Density.congr (h : Density μ ρ f) (he : f =ᵐ[ρ] g) (hn : ∀ x, 0 ≤ g x) :
    Density μ ρ g :=
  ⟨hn,h.integrable.congr he,fun s hs => (h.event s hs).trans
    (integral_congr_ae (ae_restrict_of_ae he))⟩

theorem Density.ac [IsFiniteMeasure μ] (h : Density μ ρ f) : μ ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz =>
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_
  rw [h.event s hs,Measure.restrict_eq_zero.mpr hz,integral_zero_measure]

theorem Density.radon [IsFiniteMeasure μ] [IsFiniteMeasure ρ] (h : μ ≪ ρ) :
    Density μ ρ (fun x => (μ.rnDeriv ρ x).toReal) :=
  ⟨fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top _ _).ne,
    fun s _ => (Measure.setIntegral_toReal_rnDeriv h s).symm⟩

theorem Ratio.ae_bounds (h : Ratio ε μ ν) (hf : Density μ ρ f) (hg : Density ν ρ g) :
    ∃ a : ℝ, ∀ᵐ x ∂ρ, exp (a-ε)*g x ≤ f x ∧ f x ≤ exp (a+ε)*g x := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,Filter.Eventually.and ?_ ?_⟩
  · refine ae_le_of_forall_setIntegral_le (hg.integrable.const_mul _) hf.integrable
      (fun s hs _ => ?_)
    rw [integral_const_mul,← hg.event s hs,← hf.event s hs]
    exact (h s hs).1
  refine ae_le_of_forall_setIntegral_le hf.integrable (hg.integrable.const_mul _)
    (fun s hs _ => ?_)
  rw [integral_const_mul,← hg.event s hs,← hf.event s hs]
  exact (h s hs).2

theorem Ratio.version (he : 0 ≤ ε) (h : Ratio ε μ ν) (hf : Density μ ρ f)
    (hg : Density ν ρ g) : ∃ u : X → ℝ, Density μ ρ u ∧ LogError ε u g := by
  obtain ⟨a,ha⟩ := h.ae_bounds hf hg
  let ok := fun x => exp (a-ε)*g x ≤ f x ∧ f x ≤ exp (a+ε)*g x
  let u := fun x => if ok x then f x else exp a * g x
  have hu : f =ᵐ[ρ] u := ha.mono fun x hx => (ite_eq_left (show ok x from hx)).symm
  have hn (x) : 0 ≤ u x := by
    unfold u
    split
    · exact hf.nonneg x
    exact mul_nonneg (exp_pos _).le (hg.nonneg x)
  have hb (x) : exp (a-ε) * g x ≤ u x ∧ u x ≤ exp (a+ε) * g x := by
    unfold u
    split
    · assumption
    exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_self _ he)) (hg.nonneg _),
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_right he)) (hg.nonneg _)⟩
  refine ⟨u,hf.congr hu hn,exp a,exp_pos _,fun x => ?_,fun x => ?_⟩
  · rw [← mul_assoc,← exp_add,add_comm ε]
    exact (hb x).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb x).1 (exp_pos ε).le)
  rw [← mul_assoc,← exp_add,add_sub_cancel]

theorem Ratio.density [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (h : Ratio ε μ ν) (he : 0 ≤ ε) (hg : Density ν ρ g) :
    ∃ u : X → ℝ, Density μ ρ u ∧ LogError ε u g :=
  h.version he (Density.radon (h.ac.trans hg.ac)) hg

end KS.Transport
