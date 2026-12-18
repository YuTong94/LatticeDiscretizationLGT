import KSRefinement.MeasureRatio
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Likelihood bounds propagated through arbitrary kernels
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν ζ : Measure X} {ε δ : ℝ}

def Dom (ε : ℝ) (μ ν : Measure X) := μ ≤ ENNReal.ofReal (exp ε) • ν

theorem Dom.refl (μ : Measure X) : Dom 0 μ μ := by simp [Dom]

theorem Dom.weaken (h : Dom δ μ ν) (hd : δ ≤ ε) : Dom ε μ ν := by
  refine le_trans h (Measure.le_iff'.mpr (fun s => ?_))
  simp only [_root_.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hd)) bot_le

theorem Dom.trans (h : Dom δ μ ν) (g : Dom ε ν ζ) : Dom (δ+ε) μ ζ := by
  refine le_trans h (Measure.le_iff'.mpr (fun s => ?_))
  rw [exp_add,ENNReal.ofReal_mul (exp_pos _).le,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp g s) bot_le

theorem Dom.map (h : Dom δ μ ν) {p : X → Y} (hp : Measurable p) :
    Dom δ (μ.map p) (ν.map p) := by
  unfold Dom
  rw [← Measure.map_smul]
  exact Measure.map_mono h hp
  exact hp.aemeasurable

theorem Dom.smul (h : Dom δ μ ν) (c : ℝ≥0∞) : Dom δ (c • μ) (c • ν) := by
  refine Measure.le_iff'.mpr fun s => ?_
  rw [_root_.smul_apply,_root_.smul_apply,_root_.smul_apply,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp h s) bot_le

theorem Dom.comp (h : Dom δ μ ν) (K : ProbabilityTheory.Kernel X Y) :
    Dom δ (K ∘ₘ μ) (K ∘ₘ ν) := by
  unfold Dom
  rw [← Measure.comp_smul]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.bind_apply hs K.aemeasurable,Measure.bind_apply hs K.aemeasurable]
  exact lintegral_mono' h (fun _ => le_rfl)

theorem Dom.real [IsFiniteMeasure ν] (h : Dom δ μ ν) (s : Set X) :
    μ.real s ≤ exp δ * ν.real s := by
  have he := Measure.le_iff'.mp h s
  rw [_root_.smul_apply,smul_eq_mul] at he
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at hr
  exact hr

theorem Dom.of_real [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ s, MeasurableSet s →
    μ.real s ≤ exp δ * ν.real s) : Dom δ μ ν := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have he := ENNReal.ofReal_le_ofReal (h s hs)
  rwa [measureReal_def,measureReal_def,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at he

theorem Ratio.dom [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Ratio ε μ ν) :
    ∃ a : ℝ, Dom (a+ε) μ ν ∧ Dom (ε-a) ν μ := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,Dom.of_real (fun s hs => (h s hs).2),Dom.of_real (fun s hs => ?_)⟩
  rw [← neg_sub a ε,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact (h s hs).1

end KS.Transport
