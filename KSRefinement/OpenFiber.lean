import KSRefinement.SliceOverlap

/-!
# Disintegration of open events of the free links

Keep the moving-center identity on the coarse domain and test it
against any open subset of the fine domain. This yields a countable
class of events determining the conditional laws.
-/
noncomputable section
namespace KS.Flat
open Wilson Cube Grid Torus MeasureTheory Decay Set Filter Topology
open scoped Classical ENNReal NNReal Matrix
set_option synthInstance.maxSize 2048

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0} {V : (Fine N T k → SU2) → ℝ}
  {E : Set (Fine N T k → SU2)} {B : Bond N T → SU2}

namespace BlockRadius
variable (h : BlockRadius k r d a σ g η C)
include h

theorem event_limit (hc : 2*c ≤ σ^2) (t : ℝ≥0)
    {W : ℕ → (Fine N T k → SU2) → ℝ} (hw : OpenApprox E V W)
    (B : Bond N T → SU2) :
    Tendsto (fun n => outputValue k r d c t (W n) B) atTop
      (𝓝 (outputValue k r d c t (E.indicator V) B)) := by
  by_cases he : B ∈ retainedOutput N T c
  · simp only [outputValue,indicator_of_mem he]
    exact fiberContent_limit (h.localChart hc he).chart h.size.box h.size.outer
      (freeReference k B) t hw
  simp only [outputValue,indicator_of_not_mem he]
  exact tendsto_const_nhds

theorem open_density (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2)
    (ht : t ≠ 0) (hV : Continuous V) (hv : ∀ u, 0 ≤ V u)
    (he : IsOpen E) (hi : E ⊆ retainedFree N T k b) :
    let W := E.indicator V
    Measurable (outputValue k r d c t W) ∧
      (pushLaw (blockOutput k) W).restrict (retainedOutput N T c) =
        (RP.Cut.law (Bond N T)).withDensity (outputValue k r d c t W) := by
  obtain ⟨U,hu⟩ := open_approx he hV hv
  have hp (n : ℕ) := h.continuous_density hb hc ht (hu.regular n) (hu.nonneg n)
    (fun x hx => hu.vanish n x (mt (@hi x) hx))
  have hl := h.event_limit hc t hu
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
