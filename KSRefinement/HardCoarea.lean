import KSRefinement.LevelCoarea
import KSRefinement.HardSmooth

/-!
# Fixed-background coarea for the periodic SU(2) block map

The measure on the source here is Lebesgue measure in exponential
coordinates. The test can include a density and the fine cutoff.
-/
noncomputable section
namespace KS.Flat
open Axial Decay MeasureTheory
open scoped Matrix NNReal ENNReal Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {δ r g η C : ℝ}
  {s : Set (Source N T k → ℝ)} {b : Set (Target N T → ℝ)}
  {t : ℝ≥0} {y : Source N T k → ℝ} {D : Matrix (Target N T) (Target N T) ℝ}

namespace HardChart
variable (h : HardChart N T k B r g η C)
include h

theorem auxiliary : ∃ D, NormalCoords (baseMatrix N T k B) D :=
  normal_coords h.bound.gap h.gap

theorem coarea (hc : NormalCoords (baseMatrix N T k B) D)
    (ht : t ≠ 0) (hb : MeasurableSet b) (hm : MeasurableSet s) (hs : ∀ z ∈ s, ‖z‖ ≤ r)
    {U : (Target N T → ℝ) → (Source N T k → ℝ) → ℝ≥0∞}
    (hu : Measurable (Function.uncurry U)) :
    let L := baseMatrix N T k B
    let f := hard N T k B
    Shell.law (Target N T) t b * (∫⁻ z in s, U (f z) z) =
      ∫⁻ a, ∫⁻ y in sliceSet L f s D b a,
        let z := sliceCoords L f r a y
        ENNReal.ofReal (normalFactor L t y * hardWeight N T k B z) * U a z :=
  h.chart.coarea hc ht hb hm hs hu

theorem zero_slice (hs : ∀ z ∈ s, ‖z‖ ≤ r) :
    y ∈ sliceSet (baseMatrix N T k B) (hard N T k B) s D b 0 ↔
      D *ᵥ baseMatrix N T k B *ᵥ y ∈ b ∧ hardSolve N T k B r y ∈ s ∧
      Binary.raw^[k] (background N T k B (hardSolve N T k B r y)) = B ∧
      hardKernel N T k B *ᵥ hardSolve N T k B r y = hardKernel N T k B *ᵥ y := by
  rw [h.chart.slice_iff hs,slice_zero,hardKernel,hardSection,normal_projection]
  exact and_congr_right fun _ => and_congr_right fun hz =>
    and_congr_left fun _ => h.exact _ (hs _ hz)

theorem zero_mem (hs : ∀ z ∈ s, ‖z‖ ≤ r) (hy : HardSolution B r C δ y) :
    y ∈ sliceSet (baseMatrix N T k B) (hard N T k B) s D b 0 ↔
      D *ᵥ baseMatrix N T k B *ᵥ y ∈ b ∧ hardSolve N T k B r y ∈ s := by
  rw [h.zero_slice hs]
  exact ⟨fun hh => ⟨hh.1,hh.2.1⟩,fun hh => ⟨hh.1,hh.2,hy.exact,hy.kernel⟩⟩

end HardChart
end KS.Flat
