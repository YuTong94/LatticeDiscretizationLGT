import KSRefinement.SingleStep
import KSRefinement.Microscopic

/-!
# Comparing densities on a common regular set

Only the log weights on the retained set matter. All restrictions are
taken before normalization, including those of the physical slab law.
-/

noncomputable section
namespace KS
open MeasureTheory Real

namespace Transport
variable {X : Type} {f g : X → ℝ} {s : Set X} {a ε : ℝ}

theorem indicator_error (h : ∀ x ∈ s, 0 < f x ∧ 0 < g x ∧
    |log (f x) - log (g x) - a| ≤ ε) :
    LogError ε (s.indicator f) (s.indicator g) := by
  have hb : LogError ε (fun x : s => f x) (fun x : s => g x) :=
    (logError_iff (f := fun x : s => f x) (g := fun x : s => g x) (fun x => (h x x.property).1)
      (fun x => (h x x.property).2.1)).mpr ⟨a, fun x => (h x x.property).2.2⟩
  obtain ⟨c, hc, hb⟩ := hb
  refine ⟨c, hc, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact hb.upper ⟨x,hx⟩
    simp [hx]
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact hb.lower ⟨x,hx⟩
  simp [hx]

variable [MeasurableSpace X] {μ ν ρ : Measure X}

theorem Density.restrict (h : Density μ ρ f) (hs : MeasurableSet s) :
    Density (μ.restrict s) ρ (s.indicator f) := by
  refine ⟨Set.indicator_nonneg (fun x _ => h.nonneg x),h.integrable.indicator hs,fun t ht => ?_⟩
  rw [measureReal_def,Measure.restrict_apply ht,← measureReal_def,h.event _ (ht.inter hs),
    integral_indicator hs,Measure.restrict_restrict hs,Set.inter_comm]

theorem Density.regular (hf : Density μ ρ (s.indicator f))
    (hg : Density ν ρ (s.indicator fun x => exp (g x)))
    (h : ∀ x ∈ s, 0 < f x ∧ |log (f x) - g x - a| ≤ ε) :
    Ratio ε μ ν := by
  refine hf.comparison hg (indicator_error (a := a) fun x hx => ?_)
  rw [log_exp]
  exact ⟨(h x hx).1,exp_pos _,(h x hx).2⟩

end Transport

open Transport
variable {N T : ℕ} [NeZero N] [NeZero T]

theorem SlabLaw.raw (W : SlabLaw N T) :
    Density (unnormalized T W.kernel) (productHaar N T) (slabWeight W.kernel) := by
  letI := Trial.borel N T
  exact Density.of_integrable (fun x => (slabWeight_pos _ W.positive x).le)
    ((continuous_slabWeight W.kernel W.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem SlabLaw.zero_cost (W : SlabLaw N T) :
    Ratio 0 W.μ (unnormalized T W.kernel) := by
  have hp := ENNReal.toReal_pos (slabPartition_pos T W.kernel W.continuous W.positive).ne'
    (slabPartition_lt_top T W.kernel W.continuous).ne
  refine Ratio.of_mul (inv_pos.mpr hp) fun s _ => ?_
  rw [W.normalize,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl

end KS
