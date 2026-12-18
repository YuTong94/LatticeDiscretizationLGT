import KSRefinement.LikelihoodMoment

/-!
# Multiplicative comparisons of restricted measures

A common scalar is kept in logarithmic form. These comparisons can be
composed through an actual measurable block map before normalizing,
including at endpoints of mass zero.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory Real

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν ζ : Measure X} {δ ε a : ℝ}

def Ratio (ε : ℝ) (μ ν : Measure X) :=
  ∃ a : ℝ, ∀ s, MeasurableSet s →
    exp (a-ε) * ν.real s ≤ μ.real s ∧ μ.real s ≤ exp (a+ε) * ν.real s

theorem Ratio.refl (μ : Measure X) : Ratio 0 μ μ := by
  exact ⟨0,by simp⟩

theorem Ratio.weaken (h : Ratio δ μ ν) (he : δ ≤ ε) : Ratio ε μ ν := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun s hs => ⟨le_trans ?_ (h s hs).1,(h s hs).2.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (sub_le_sub_left he a)) measureReal_nonneg
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add_right he a)) measureReal_nonneg

theorem Ratio.trans (h : Ratio δ μ ν) (k : Ratio ε ν ζ) : Ratio (δ+ε) μ ζ := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨a+b,fun s hs => ?_⟩
  rw [show a+b-(δ+ε) = a-δ+(b-ε) by ring,show a+b+(δ+ε) = a+δ+(b+ε) by ring,
    exp_add,exp_add (a+δ),mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (k s hs).1 (exp_pos _).le).trans (h s hs).1,
    (h s hs).2.trans (mul_le_mul_of_nonneg_left (k s hs).2 (exp_pos _).le)⟩

theorem Ratio.symm (h : Ratio ε μ ν) : Ratio ε ν μ := by
  obtain ⟨a,h⟩ := h
  refine ⟨-a,fun s hs => ?_⟩
  rw [show -a-ε = -(a+ε) by ring,show -a+ε = -(a-ε) by ring,exp_neg,exp_neg,
    inv_mul_le_iff₀ (exp_pos _),le_inv_mul_iff₀ (exp_pos _)]
  exact ⟨(h s hs).2,(h s hs).1⟩

theorem Ratio.map (h : Ratio ε μ ν) {p : X → Y} (hp : Measurable p) :
    Ratio ε (μ.map p) (ν.map p) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun s hs => ?_⟩
  rw [measureReal_def,measureReal_def,Measure.map_apply hp hs,Measure.map_apply hp hs]
  exact h _ (hp hs)

theorem Ratio.restrict (h : Ratio ε μ ν) (s : Set X) (hs : MeasurableSet s) :
    Ratio ε (μ.restrict s) (ν.restrict s) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun t ht => ?_⟩
  rw [measureReal_def,measureReal_def,Measure.restrict_apply ht,Measure.restrict_apply ht]
  exact h _ (ht.inter hs)

theorem Ratio.of_mul {c : ℝ} (hc : 0 < c) (h : ∀ s, MeasurableSet s →
    μ.real s = c * ν.real s) : Ratio 0 μ ν := by
  exact ⟨log c,fun s hs => by simp only [h s hs,add_zero,sub_zero,exp_log hc,le_refl,and_self]⟩

theorem Ratio.ac [IsFiniteMeasure μ] (h : Ratio ε μ ν) : μ ≪ ν := by
  obtain ⟨a,h⟩ := h
  refine Measure.AbsolutelyContinuous.mk (fun s hs he => (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm ((h s hs).2.trans ?_) measureReal_nonneg))
  rw [measureReal_def,he,ENNReal.toReal_zero,mul_zero]

end KS.Transport
