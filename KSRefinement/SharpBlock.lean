import KSRefinement.FiberLimit
import KSRefinement.BlockDensity

/-!
# Exact disintegration with the two open plaquette cutoffs

The input can be any nonnegative continuous weight restricted to
the fine event. The density is specified on all outputs and is set
equal to zero outside the target event. We pass to both integrals
by monotone convergence, including at the edge of the cutoff.
-/
noncomputable section
namespace KS.Flat
open Wilson Cube Grid Torus MeasureTheory Decay Set Filter Topology
open scoped Classical ENNReal NNReal Matrix

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0} {V : (Fine N T k → SU2) → ℝ}

def freeValue (k : ℕ) (r d : ℝ) (t : ℝ≥0)
    (V : (Fine N T k → SU2) → ℝ) (B : Bond N T → SU2) :=
  fiberContent (freeReference k B) (baseMatrix N T k (coarseField B))
    (hard N T k (coarseField B)) r d t V

def outputValue (k : ℕ) (r d c : ℝ) (t : ℝ≥0)
    (V : (Fine N T k → SU2) → ℝ) :=
  (retainedOutput N T c).indicator (freeValue k r d t V)

namespace BlockRadius
variable (h : BlockRadius k r d a σ g η C)
include h

theorem localChart (hc : 2*c ≤ σ^2) {B : Bond N T → SU2} (hB : B ∈ retainedOutput N T c) :
    HardChart N T k (coarseField B) r g η C :=
  h.chart N T B (belongs h.size.curvature hc hB)

theorem continuous_density (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2)
    (ht : t ≠ 0) (hV : Continuous V) (hv : ∀ u, 0 ≤ V u)
    (hs : ∀ u, u ∉ retainedFree N T k b → V u = 0) :
    Measurable (outputValue k r d c t V) ∧ ∀ E, MeasurableSet E →
      (pushLaw (blockOutput k) V).restrict (retainedOutput N T c) E =
        ∫⁻ B in E, outputValue k r d c t V B ∂RP.Cut.law (Bond N T) := by
  have he : PatchDensity (pushLaw (blockOutput k) V) (RP.Cut.law (Bond N T)) (retainedOutput N T c)
      (freeValue k r d t V) := by
    apply (h.density hb hc ht hV hv hs).agree
    intro B hB
    have hu := h.localChart hc hB
    exact (fiber_center hu.chart hu.bound.gap hu.gap h.size.box h.size.outer ht
      (freeReference k B) hV hv).symm
  refine ⟨he.continuous.measurable_piecewise continuous_zero.continuousOn he.domain.measurableSet,?_⟩
  intro E hm
  rw [Measure.restrict_apply hm,outputValue,setLIntegral_indicator he.domain.measurableSet,inter_comm]
  exact he.event _ (he.domain.measurableSet.inter hm) inter_subset_left

theorem mono (hc : 2*c ≤ σ^2) {W : (Fine N T k → SU2) → ℝ} (hv : V ≤ W) (t : ℝ≥0) :
    outputValue k r d c t V ≤ outputValue k r d c t W := by
  intro B
  by_cases he : B ∈ retainedOutput N T c
  · simp only [outputValue,indicator_of_mem he]
    exact fiberContent_mono (h.localChart hc he).chart h.size.box h.size.outer
      (freeReference k B) t hv
  simp only [outputValue,indicator_of_not_mem he,le_refl]

theorem output_limit (hc : 2*c ≤ σ^2) (t : ℝ≥0)
    {W : ℕ → (Fine N T k → SU2) → ℝ} (hw : OpenApprox (retainedFree N T k b) V W)
    (B : Bond N T → SU2) :
    Tendsto (fun n => outputValue k r d c t (W n) B) atTop
      (𝓝 (outputValue k r d c t ((retainedFree N T k b).indicator V) B)) := by
  by_cases he : B ∈ retainedOutput N T c
  · simp only [outputValue,indicator_of_mem he]
    exact fiberContent_limit (h.localChart hc he).chart h.size.box h.size.outer
      (freeReference k B) t hw
  simp only [outputValue,indicator_of_not_mem he]
  exact tendsto_const_nhds

theorem sharp (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2)
    (ht : t ≠ 0) (hV : Continuous V) (hv : ∀ u, 0 ≤ V u) :
    let W := (retainedFree N T k b).indicator V
    Measurable (outputValue k r d c t W) ∧
      (pushLaw (blockOutput k) W).restrict (retainedOutput N T c) =
        (RP.Cut.law (Bond N T)).withDensity (outputValue k r d c t W) := by
  obtain ⟨U,hu⟩ := open_approx (open_free N T k b) hV hv
  have hp (n : ℕ) := h.continuous_density hb hc ht (hu.regular n) (hu.nonneg n) (hu.vanish n)
  have hl := h.output_limit hc t hu
  refine ⟨measurable_of_tendsto_metrizable (fun n => (hp n).1) (tendsto_pi_nhds.mpr hl),?_⟩
  ext1 E he
  rw [Measure.restrict_apply he,withDensity_apply _ he]
  have h₁ := pushLaw_limit (block_measurable k N T)
    (he.inter (open_output N T c).measurableSet) hu
  have h₂ := lintegral_tendsto_of_tendsto_of_monotone
    (μ := (RP.Cut.law (Bond N T)).restrict E) (fun n => (hp n).1.aemeasurable)
    (ae_of_all _ fun B => fun _ _ hle => h.mono hc (fun x => hu.mono x hle) t B)
    (ae_of_all _ hl)
  apply tendsto_nhds_unique h₁
  refine h₂.congr' (Eventually.of_forall fun n => ?_)
  rw [← (hp n).2 E he,Measure.restrict_apply he]

end BlockRadius
end KS.Flat
