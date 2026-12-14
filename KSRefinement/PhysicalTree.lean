import KSRefinement.TreeIntegral

/-!
# Independence of the original tree in the interacting heat law

The exact normalized law is recovered by putting back fresh
independent Haar tree variables on the fixed representative.
No approximation of the heat kernel is used.
-/
noncomputable section
namespace KS
open MeasureTheory Wilson
open scoped Classical ENNReal

set_option synthInstance.maxSize 1024

namespace Cube

variable {N T s : ℕ} [NeZero N] [NeZero T]

theorem weighted_restore (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    {w : SpaceTime N T → ℝ≥0∞} (hw : Measurable w) (hg : ∀ U, w (gridFix s U) = w U) :
    MeasurePreserving restore ((RP.Cut.law (Branch N T s)).prod
      ((RP.Cut.law (Free N T s)).withDensity (w ∘ insertFree)))
      ((productHaar N T).withDensity w) := by
  have hp := restore_haar hs hn ht
  have he : (fun p : TreeLinks N T s × FreeLinks N T s => (w ∘ insertFree) p.2) =
      w ∘ restore := by
    funext p
    simp only [Function.comp_apply,← restore_fixed hs hn ht p,hg]
  refine ⟨hp.measurable,?_⟩
  rw [prod_withDensity_right (hw.comp (cont_insertFree _ _ _).measurable),he]
  ext E hE
  rw [Measure.map_apply hp.measurable hE,withDensity_apply _ (hp.measurable hE),
    withDensity_apply _ hE,← lintegral_indicator (hp.measurable hE),← lintegral_indicator hE]
  simp only [Set.indicator_comp_right]
  exact hp.lintegral_comp (hw.indicator hE)

def sliceLaw (s : ℕ) (W : SlabLaw N T) :=
  (RP.Cut.law (Free N T s)).withDensity (slabDensity W.kernel ∘ insertFree)

theorem slab_split (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (W : SlabLaw N T)
    (h : ∀ (g : Gauge N) U V, W.kernel (gauge g U) (gauge g V) = W.kernel U V) :
    W.μ.map (takeFree s) = sliceLaw s W ∧
      MeasurePreserving restore ((RP.Cut.law (Branch N T s)).prod (sliceLaw s W)) W.μ := by
  have hm := measurable_slabDensity (T := T) W.kernel W.continuous
  have hg (U : SpaceTime N T) : slabDensity W.kernel (gridFix s U) = slabDensity W.kernel U := by
    rw [grid_gauge hs hn ht,slabDensity,slabDensity,slabWeight_gauge W.kernel h]
  rw [W.density,slabMeasure]
  refine ⟨?_,weighted_restore hs hn ht hm hg⟩
  rw [weighted_free hs hn ht hm,average_fixed hs hn ht hg]
  rfl

end Cube

open Cube

theorem Model.tree_split {N : ℕ} [NeZero N] (M : Model N) (T : ℕ) [NeZero T] (n j : ℕ) :
    let s := 2^(n-j)
    let W := (M.lattice T).laws n
    W.μ.map (takeFree s) = sliceLaw s W ∧
      MeasurePreserving restore ((RP.Cut.law (Branch (N*2^n) (T*2^n) s)).prod
        (sliceLaw s W)) W.μ :=
  slab_split (by positivity) (side_dvd N n j) (side_dvd T n j) _
    ((M.heat n).transfer (T*2^n) M.beta_pos (M.spectrum n)).invariant

end KS
