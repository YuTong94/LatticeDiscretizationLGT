import KSRefinement.SharpBlock
import KSRefinement.TreeIntegral

/-!
# The continuous tree average and the sharp input event

All restored fields for a given free array share the same plaquette
cutoff. The continuous part of the weight is averaged over the tree
links without a gauge invariance assumption.
-/
noncomputable section
namespace KS.Cube
open Wilson Grid Torus MeasureTheory Set
open scoped ENNReal Classical

set_option synthInstance.maxSize 1024

variable {M P s : ℕ} [NeZero M] [NeZero P] {V : SpaceTime M P → ℝ}

def treeWeight (s : ℕ) (V : SpaceTime M P → ℝ) (u : FreeLinks M P s) :=
  ∫ y, V (restore (y,u)) ∂RP.Cut.law (Branch M P s)

theorem treeWeight_continuous (s : ℕ) (hc : Continuous V) : Continuous (treeWeight s V) := by
  have he : Continuous (Function.uncurry (fun u : FreeLinks M P s =>
      fun y : TreeLinks M P s => V (restore (y,u)))) :=
    hc.comp ((cont_restore M P s).comp continuous_swap)
  simpa only [Measure.restrict_univ,treeWeight] using
    (continuous_parametric_integral_of_continuous (μ := RP.Cut.law (Branch M P s))
      he isCompact_univ)

theorem treeWeight_nonneg (s : ℕ) (hv : ∀ U, 0 ≤ V U) (u : FreeLinks M P s) :
    0 ≤ treeWeight s V u := integral_nonneg fun _ => hv _

theorem treeWeight_integral (s : ℕ) (hc : Continuous V) (hv : ∀ U, 0 ≤ V U)
    (u : FreeLinks M P s) :
    ENNReal.ofReal (treeWeight s V u) = treeAverage s (fun U => ENNReal.ofReal (V U)) u := by
  have he : Continuous (fun y : TreeLinks M P s => V (restore (y,u))) :=
    hc.comp ((cont_restore M P s).comp (continuous_id.prodMk continuous_const))
  exact ofReal_integral_eq_lintegral_ofReal
    (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => hv _)

theorem restore_support (hs : 0 < s) (hm : s ∣ M) (hp : s ∣ P) (b : ℝ)
    (y : TreeLinks M P s) (u : FreeLinks M P s) :
    restore (y,u) ∈ Trial.support M P b ↔ insertFree u ∈ Trial.support M P b := by
  rw [← support_fixed hs hm hp (restore (y,u)),restore_fixed hs hm hp]

theorem treeWeight_event (hs : 0 < s) (hm : s ∣ M) (hp : s ∣ P)
    (hc : Continuous V) (hv : ∀ U, 0 ≤ V U) (b : ℝ) :
    treeAverage s (fun U => ENNReal.ofReal ((Trial.support M P b).indicator V U)) =
      fun u => ENNReal.ofReal
        ((insertFree ⁻¹' Trial.support M P b).indicator (treeWeight s V) u) := by
  funext u
  by_cases hu : insertFree u ∈ Trial.support M P b
  · rw [indicator_of_mem (show u ∈ insertFree ⁻¹' Trial.support M P b from hu),
      treeWeight_integral s hc hv]
    exact lintegral_congr fun y => by simp only [indicator_of_mem ((restore_support hs hm hp b y u).mpr hu)]
  rw [indicator_of_not_mem (show u ∉ insertFree ⁻¹' Trial.support M P b from hu),ENNReal.ofReal_zero]
  have he (y : TreeLinks M P s) : restore (y,u) ∉ Trial.support M P b :=
    fun h => hu ((restore_support hs hm hp b y u).mp h)
  simp only [treeAverage,indicator_of_not_mem (he _),ENNReal.ofReal_zero,lintegral_zero]

end KS.Cube
