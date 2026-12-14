import KSRefinement.ReflectionIndicators
import KSRefinement.HeatEvents

/-!
# Passing from compact reflected factors to vertex-plane positivity
-/

noncomputable section
namespace KS.Plane
open RP Grid Binary MeasureTheory Function Filter Topology Set
open scoped ENNReal

variable {N T : ℕ} [NeZero N] [NeZero T] {P : Plane}
  {I : Type} {A : I → Set (SpaceTime N T)}

set_option synthInstance.maxSize 512

theorem gram_of_factors {C : Mirror (SpaceTime N T)}
    (D : Glue C (productHaar N T)) (he : C.θ = P.onGrid)
    (hl : ∀ U V, C.rel U V → Agree (P.zone N T) (lift U) (lift V))
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, P.Supported (A i))
    {μ : Measure (SpaceTime N T)} {W : ℕ → SpaceTime N T → ℝ}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hf : ∀ j, Factors C (W j))
    (ht : ∀ E, MeasurableSet E → Tendsto
      (fun j => c.toReal * ∫ U in E, W j U ∂productHaar N T) atTop (𝓝 (μ.real E))) :
    Nonempty (P.Gram μ A) := by
  let B := fun j => Classical.choice (hf j)
  let f := fun j i => (B j).test D (A i)
  let ν := fun j => (B j).A.μ.prod (productHaar N T)
  have hi (j : ℕ) (i k : I) := (B j).pairing D (hm i) (hm k)
    (fun U V h => hs i U V (hl U V h)) (fun U V h => hs k U V (hl U V h))
  refine ⟨⟨fun j => (B j).A.X × SpaceTime N T,fun j => c • ν j,f,
    fun j i k => (hi j i k).1.smul_measure hc,?_⟩⟩
  intro i k
  apply Tendsto.congr' _ (ht _ ((hm i).inter ((hm k).preimage P.measurable_onGrid)))
  refine Eventually.of_forall fun j => ?_
  dsimp only
  rw [integral_smul_measure,smul_eq_mul]
  exact congrArg (c.toReal * ·) (by simpa only [he] using (hi j i k).2.symm)

theorem gram_of_slabs {C : Mirror (SpaceTime N T)} (D : Glue C (productHaar N T))
    (he : C.θ = P.onGrid)
    (hl : ∀ U V, C.rel U V → Agree (P.zone N T) (lift U) (lift V))
    (hm : ∀ i, MeasurableSet (A i)) (hs : ∀ i, P.Supported (A i))
    {K : SlabKernel N} (hc : Continuous (uncurry K)) (hp : ∀ U V, 0 < K U V)
    (hf : Factors C (slabWeight K)) : Nonempty (P.Gram (slabMeasure T K) A) := by
  apply gram_of_factors D he hl hm hs (c := (slabPartition T K)⁻¹)
    (ENNReal.inv_ne_top.mpr (slabPartition_pos T K hc hp).ne') (fun _ => hf)
  intro E hE
  rw [slabMeasure_real hc hp hE]
  exact tendsto_const_nhds

end KS.Plane
