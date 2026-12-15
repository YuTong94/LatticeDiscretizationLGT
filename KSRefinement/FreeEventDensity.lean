import KSRefinement.SelectedEvent
import KSRefinement.CountableConditional

/-!
# Open-event densities on the physical coarse spacetime

The event may depend on any of the free links, before any choice of
a representative on the coarse grid.
-/
noncomputable section
namespace KS.Flat
open Wilson Cube Grid Torus MeasureTheory Decay Set Filter Topology
open scoped Classical ENNReal NNReal Matrix
set_option synthInstance.maxSize 2048

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {r d a σ g η C b c : ℝ} {t : ℝ≥0} {V : (Fine N T k → SU2) → ℝ}
  {E : Set (Fine N T k → SU2)} {B : Bond N T → SU2}

theorem restrict_weight {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    {H : Set Z} (hH : MeasurableSet H) (D : Set Z) (F : Z → ℝ) :
    (μ.withDensity fun z => ENNReal.ofReal (D.indicator F z)).restrict H =
    μ.withDensity (fun z => ENNReal.ofReal ((H ∩ D).indicator F z)) := by
  rw [restrict_withDensity hH,← withDensity_indicator hH]
  congr 1
  ext z
  by_cases hz : z ∈ H <;> simp [indicator,hz]

def eventValue (k : ℕ) (r d b c : ℝ) (t : ℝ≥0) (V : (Fine N T k → SU2) → ℝ)
    (E : Set (Fine N T k → SU2)) (U : SpaceTime N T) :=
  outputValue k r d c t ((E ∩ retainedFree N T k b).indicator V) (readB U)

theorem BlockRadius.free_event (h : BlockRadius k r d a σ g η C)
    (hb : 2*b ≤ σ^2) (hc : 2*c ≤ σ^2) (ht : t ≠ 0)
    {W : SpaceTime (N*2^k) (T*2^k) → ℝ} (hW : Continuous W) (hw : ∀ U, 0 ≤ W U)
    (he : IsOpen E) :
    let F := eventValue k r d b c t (treeWeight (2^k) W) E
    Measurable F ∧
      (((Cube.freeLaw (2^k) (fun U => ENNReal.ofReal ((Trial.support _ _ b).indicator W U))).restrict E).map
        (freeEndpoint N T k)).restrict (Trial.support N T c) =
        (productHaar N T).withDensity F := by
  obtain ⟨hm,heq⟩ := h.open_density hb hc ht (treeWeight_continuous (2^k) hW)
    (treeWeight_nonneg (2^k) hw) (he.inter (open_free N T k b)) inter_subset_right
  refine ⟨hm.comp (Torus.chart N T).cont.measurable,?_⟩
  have hq := block_measurable k N T
  have hp := (Torus.chart N T).cont_back.measurable
  rw [pack_block,← Measure.map_map hp hq,Measure.restrict_map hp (Trial.support_measurable _ _ _),
    Cube.freeLaw,treeWeight_event (by positivity) (dvd_mul_left ..) (dvd_mul_left ..) hW hw,
    restrict_weight _ he.measurableSet]
  exact (congrArg (Measure.map (Torus.chart N T).pack) heq).trans (pack_density hm)

end KS.Flat
