import KSRefinement.TreeWeight

/-!
# Returning the constrained density to the spacetime link variables

The permutation of the space and time coordinates preserves product
Haar measure. The integral over the tree variables is explicit in the
answer. All measures here are unnormalized.
-/
noncomputable section
namespace KS.Flat
open Wilson Grid Torus Cube MeasureTheory Set
open scoped ENNReal NNReal Classical

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0}

theorem pack_density {W : (Bond N T → SU2) → ℝ≥0∞} (hw : Measurable W) :
    ((RP.Cut.law (Bond N T)).withDensity W).map (Torus.chart N T).pack =
      (productHaar N T).withDensity (fun U => W ((Torus.chart N T).read U)) := by
  letI := product_left N T
  have h := (Torus.chart N T).pack_preserves (productHaar N T)
  ext1 E he
  rw [Measure.map_apply h.measurable he,withDensity_apply _ (h.measurable he),withDensity_apply _ he,
    ← lintegral_indicator he,← h.lintegral_comp (f := E.indicator (fun U => W ((Torus.chart N T).read U)))
      ((hw.comp (Torus.chart N T).cont.measurable).indicator he),
    ← lintegral_indicator (h.measurable he)]
  apply lintegral_congr
  intro u
  by_cases hu : (Torus.chart N T).pack u ∈ E
  · rw [indicator_of_mem hu,indicator_of_mem (show u ∈ (Torus.chart N T).pack ⁻¹' E from hu),
      (Torus.chart N T).read_pack]
  rw [indicator_of_not_mem hu,indicator_of_not_mem (show u ∉ (Torus.chart N T).pack ⁻¹' E from hu)]

def freeEndpoint (N T k : ℕ) (u : Fine N T k → SU2) :=
  sample N T (Binary.raw^[k] (freeField k u))

theorem pack_block (N T k : ℕ) :
    freeEndpoint N T k = (Torus.chart N T).pack ∘ blockOutput k := rfl

def spaceValue (N T k : ℕ) [NeZero N] [NeZero T] (r d b c : ℝ) (t : ℝ≥0)
    (V : SpaceTime (N*2^k) (T*2^k) → ℝ) (U : SpaceTime N T) :=
  outputValue k r d c t ((retainedFree N T k b).indicator (treeWeight (2^k) V))
    ((Torus.chart N T).read U)

theorem BlockRadius.spacetime (h : BlockRadius k r d a σ g η C)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0)
    {V : SpaceTime (N*2^k) (T*2^k) → ℝ} (hV : Continuous V) (hv : ∀ U, 0 ≤ V U) :
    Measurable (spaceValue N T k r d b c t V) ∧
      ((freeLaw (2^k) (fun U => ENNReal.ofReal ((Trial.support _ _ b).indicator V U))).map
        (freeEndpoint N T k)).restrict (Trial.support N T c) =
        (productHaar N T).withDensity (spaceValue N T k r d b c t V) := by
  obtain ⟨hm,he⟩ := h.sharp hb hc ht (treeWeight_continuous (2^k) hV)
    (treeWeight_nonneg (2^k) hv)
  refine ⟨hm.comp (Torus.chart N T).cont.measurable,?_⟩
  have hq := block_measurable k N T
  have hp := (Torus.chart N T).cont_back.measurable
  rw [pack_block,← Measure.map_map hp hq,Measure.restrict_map hp (Trial.support_measurable _ _ _),
    freeLaw,treeWeight_event (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) hV hv]
  exact (congrArg (Measure.map (Torus.chart N T).pack) he).trans (pack_density hm)

theorem spaceValue_off (V : SpaceTime (N*2^k) (T*2^k) → ℝ)
    {U : SpaceTime N T} (hu : U ∉ Trial.support N T c) :
    spaceValue N T k r d b c t V U = 0 := by
  have hn : (Torus.chart N T).read U ∉ retainedOutput N T c := by
    simpa only [retainedOutput,mem_preimage,(Torus.chart N T).pack_read] using hu
  rw [spaceValue,outputValue,indicator_of_not_mem hn]

end KS.Flat
