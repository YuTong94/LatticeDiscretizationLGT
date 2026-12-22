import KSRefinement.RestoreTree
import KSRefinement.PeriodicDomain

/-!
# Removing the tree variables from a weighted pushforward

The factor that survives in the general case is the exact integral
over the tree variables. For a gauge invariant weight it is the
weight on the fixed field. The endpoint and its cutoff are retained.
-/
noncomputable section
namespace KS.Cube
open Grid MeasureTheory Trial
open scoped ENNReal Classical

set_option synthInstance.maxSize 1024

variable {N T n j s : ℕ} [NeZero N] [NeZero T]

def treeAverage (s : ℕ) (w : SpaceTime N T → ℝ≥0∞) (X : FreeLinks N T s) :=
  ∫⁻ Y, w (restore (Y,X)) ∂RP.Cut.law (Branch N T s)

theorem average_measurable (s : ℕ) {w : SpaceTime N T → ℝ≥0∞} (hw : Measurable w) :
    Measurable (treeAverage s w) :=
  (hw.comp (cont_restore N T s).measurable).lintegral_prod_left'

theorem average_fixed (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    {w : SpaceTime N T → ℝ≥0∞} (hw : ∀ U, w (gridFix s U) = w U) :
    treeAverage s w = w ∘ insertFree := by
  funext X
  have he (Y : TreeLinks N T s) : w (restore (Y,X)) = w (insertFree X) := by
    rw [← hw,restore_fixed hs hn ht]
  simp only [treeAverage,he,lintegral_const,measure_univ,mul_one,Function.comp_apply]

theorem weighted_free (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    {w : SpaceTime N T → ℝ≥0∞} (hw : Measurable w) :
    ((productHaar N T).withDensity w).map (takeFree s) =
      (RP.Cut.law (Free N T s)).withDensity (treeAverage s w) := by
  ext E hE
  have hf := (cont_takeFree N T s).measurable
  have hp := restore_haar hs hn ht
  have hm := hw.indicator (hf hE)
  rw [Measure.map_apply hf hE,withDensity_apply _ (hf hE),withDensity_apply _ hE,
    ← lintegral_indicator (hf hE),← lintegral_indicator hE,← hp.map_eq,
    lintegral_map hm hp.measurable,lintegral_prod_symm (fun a => (takeFree s ⁻¹' E).indicator w (restore a))
      (hm.comp hp.measurable).aemeasurable]
  refine lintegral_congr fun X => ?_
  by_cases he : X ∈ E
  · simp only [Set.indicator,Set.mem_preimage,restore_free hs hn ht,ite_eq_left he,treeAverage]
  simp only [Set.indicator,Set.mem_preimage,restore_free hs hn ht,ite_eq_right he,lintegral_zero]

def freeLaw (s : ℕ) (w : SpaceTime N T → ℝ≥0∞) :=
  (RP.Cut.law (Free N T s)).withDensity (treeAverage s w)

theorem weighted_endpoint (j : ℕ) {w : States N T n → ℝ≥0∞} (hw : Measurable w) :
    ((base N T n).withDensity w).map (Binary.endpoint N T n j) =
      (freeLaw (2^(n-j)) w).map (Binary.endpoint N T n j ∘ insertFree) := by
  have hs : 0 < 2^(n-j) := by positivity
  have hn := side_dvd N n j
  have ht := side_dvd T n j
  have he : (Binary.endpoint N T n j ∘ insertFree) ∘ takeFree (2^(n-j)) =
      Binary.endpoint N T n j := by
    funext U
    rw [Function.comp_apply,Function.comp_apply,reinsert hs hn ht,endpoint_fixed]
  rw [freeLaw,← weighted_free hs hn ht hw,Measure.map_map
    ((Binary.measurable_endpoint _ _ _ _).comp (cont_insertFree _ _ _).measurable)
    (cont_takeFree _ _ _).measurable,he]

theorem trial_forward (N T : ℕ) [NeZero N] [NeZero T] {μ : ℝ} (hm : 0 < μ)
    (ρ : ℝ) (n j : ℕ) (d b : ℝ) (v : Block.Jets) :
    Tile.forward N T n j b (Trial.raw N T μ ρ n d v) =
      ((freeLaw (2^(n-j)) (fun U : States N T n =>
        ENNReal.ofReal (weight μ ρ n (support _ _ d) v U))).map
          (Binary.endpoint N T n j ∘ insertFree)).restrict (support _ _ b) := by
  let : BorelSpace (States N T n) := Trial.borel _ _
  have hw : Measurable (weight (N := N) (T := T) μ ρ n (support _ _ d) v) :=
    (logDensity_continuous hm ρ n v).rexp.measurable.indicator (support_measurable _ _ _)
  rw [Tile.forward,Trial.raw,weighted_endpoint j hw.ennreal_ofReal]

end KS.Cube
