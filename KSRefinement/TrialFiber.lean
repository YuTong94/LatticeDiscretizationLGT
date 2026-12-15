import KSRefinement.TrialDisintegration
import KSRefinement.StepIntegral

/-!
# Pointwise finiteness and integrability of the exact fiber density

Finiteness at each retained background follows by removing just the
sharp input cutoff and comparing to the continuous-weight slice.
-/
noncomputable section
namespace KS
open Wilson Cube MeasureTheory Trial Block Set
open scoped ENNReal NNReal Classical

set_option synthInstance.maxSize 1024

namespace Flat
variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0}

theorem BlockRadius.output_finite (h : BlockRadius k r d a σ g η C)
    (hc : 2*c ≤ σ^2) (ht : t ≠ 0) {V : (Fine N T k → SU2) → ℝ}
    (hV : Continuous V) (hv : ∀ u, 0 ≤ V u) (B : Torus.Bond N T → SU2) :
    outputValue k r d c t ((retainedFree N T k b).indicator V) B < ⊤ := by
  have hs : (retainedFree N T k b).indicator V ≤ V := by
    intro u
    by_cases hu : u ∈ retainedFree N T k b
    · rw [indicator_of_mem hu]
    rw [indicator_of_not_mem hu]
    exact hv u
  apply lt_of_le_of_lt (h.mono hc hs t B)
  by_cases he : B ∈ retainedOutput N T c
  · have hu := h.localChart hc he
    rw [outputValue,indicator_of_mem he,freeValue,← fiber_center hu.chart hu.bound.gap hu.gap
      h.size.box h.size.outer ht (freeReference k B) hV hv,centerValue]
    exact ENNReal.ofReal_lt_top
  rw [outputValue,indicator_of_not_mem he]
  exact ENNReal.zero_lt_top

theorem continuous_align {M P N T : ℕ} (hm : N = M) (hp : T = P) :
    Continuous (align hm hp) := by
  subst M P
  exact continuous_id

end Flat

namespace Trial
open Flat
variable {N T i j : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c μ : ℝ} {t : ℝ≥0}

theorem fiberDensity_finite (hm : 0 < μ) (ρ : ℝ) (hj : j ≤ i)
    (h : BlockRadius (i-j) r d a σ g η C) (hc : 2*c ≤ σ^2) (ht : t ≠ 0)
    (v : Jets) (U : States N T j) :
    fiberDensity N T μ ρ hj r d b c t v U < ⊤ :=
  h.output_finite hc ht (treeWeight_continuous (2^(i-j))
    ((logDensity_continuous (N := N) (T := T) hm ρ i v).rexp.comp
      (continuous_align (side_factor N hj) (side_factor T hj))))
    (treeWeight_nonneg _ (fun _ => (Real.exp_pos _).le)) _

def fiberReal (N T : ℕ) [NeZero N] [NeZero T] (μ ρ : ℝ) {i j : ℕ} (hj : j ≤ i)
    (r d b c : ℝ) (t : ℝ≥0) (v : Jets) (U : States N T j) :=
  (fiberDensity N T μ ρ hj r d b c t v U).toReal

theorem fiber_real (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ) (hj : j ≤ i)
    (h : BlockRadius (i-j) r d a σ g η C)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0) (v : Jets) :
    Measurable (fiberReal N T μ ρ hj r d b c t v) ∧
      Transport.Density (Tile.forward N T i j c (raw N T μ ρ i b v))
        (base N T j) (fiberReal N T μ ρ hj r d b c t v) := by
  let W := fiberDensity N T μ ρ hj r d b c t v
  obtain ⟨hw,he⟩ := disintegrate N T hm ρ hj h hb hc ht v
  haveI := raw_finite N T hm ρ i b v
  haveI : IsFiniteMeasure ((base N T j).withDensity W) := by
    rw [show (base N T j).withDensity W = _ from he.symm]
    unfold Tile.forward
    infer_instance
  have hi := measure_ne_top ((base N T j).withDensity W) Set.univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hi
  have hf : (fun U => ENNReal.ofReal (fiberReal N T μ ρ hj r d b c t v U)) = W :=
    funext fun U => ENNReal.ofReal_toReal (fiberDensity_finite hm ρ hj h hc ht v U).ne
  refine ⟨hw.ennreal_toReal,?_⟩
  rw [he,← show (fun U => ENNReal.ofReal (fiberReal N T μ ρ hj r d b c t v U)) =
    fiberDensity N T μ ρ hj r d b c t v from hf]
  exact Transport.Density.of_integrable (fun _ => ENNReal.toReal_nonneg)
    (integrable_toReal_of_lintegral_ne_top hw.aemeasurable hi)

end Trial
end KS
