import KSRefinement.KernelComparison
import Mathlib.Probability.Kernel.CondDistrib

/-!
# A backward step using a regular conditional distribution

Condition on the value of a measurable map under the unnormalized
trial measure. The same kernel disintegrates restrictions imposed at
the output. Comparing with the actual stopped measure costs twice
the input log error, independently of all normalization constants.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory ProbabilityTheory Real

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν ζ : Measure X} {ε δ : ℝ}

structure TwoWay (ε : ℝ) (μ ν : Measure X) : Prop where
  left : Dom ε μ ν
  right : Dom ε ν μ

theorem TwoWay.refl (μ : Measure X) : TwoWay 0 μ μ :=
  ⟨Dom.refl _,Dom.refl _⟩

theorem TwoWay.trans (h : TwoWay δ μ ν) (k : TwoWay ε ν ζ) : TwoWay (δ+ε) μ ζ :=
  ⟨h.left.trans k.left,by rw [add_comm]; exact k.right.trans h.right⟩

theorem TwoWay.weaken (h : TwoWay δ μ ν) (he : δ ≤ ε) : TwoWay ε μ ν :=
  ⟨h.left.weaken he,h.right.weaken he⟩

theorem TwoWay.comp (h : TwoWay δ μ ν) (K : ProbabilityTheory.Kernel X Y) :
    TwoWay δ (K ∘ₘ μ) (K ∘ₘ ν) := ⟨h.left.comp K,h.right.comp K⟩

theorem TwoWay.smul (h : TwoWay δ μ ν) (a : ENNReal) : TwoWay δ (a • μ) (a • ν) :=
  ⟨h.left.smul _,h.right.smul _⟩

variable [StandardBorelSpace X] [Nonempty X] [IsFiniteMeasure ν] {p : X → Y} {s : Set Y}

theorem reverse_exact (ν : Measure X) [IsFiniteMeasure ν] (hp : Measurable p)
    (hs : MeasurableSet s) : condDistrib id p ν ∘ₘ ((ν.restrict (p ⁻¹' s)).map p) =
      ν.restrict (p ⁻¹' s) := by
  ext t ht
  rw [Measure.bind_apply ht (condDistrib id p ν).aemeasurable,Measure.restrict_apply ht,
    lintegral_map (ProbabilityTheory.Kernel.measurable_coe _ ht) hp,
    setLIntegral_preimage_condDistrib hp aemeasurable_id ht hs,Set.preimage_id,Set.inter_comm]

theorem Ratio.reverse [IsFiniteMeasure μ] (h : Ratio ε μ ν) (hp : Measurable p)
    (hs : MeasurableSet s) :
    TwoWay (2*ε) (μ.restrict (p ⁻¹' s))
      (condDistrib id p ν ∘ₘ ((μ.restrict (p ⁻¹' s)).map p)) := by
  obtain ⟨a,hu,hl⟩ := (h.restrict _ (hp hs)).dom
  have hb := (hu.map hp).comp (condDistrib id p ν)
  have hc := (hl.map hp).comp (condDistrib id p ν)
  rw [reverse_exact ν hp hs] at hb hc
  rw [show 2*ε = a+ε+(ε-a) by ring]
  exact ⟨hu.trans hc,hb.trans hl⟩

end KS.Transport
