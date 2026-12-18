import KSRefinement.PolynomialCore

/-!
# Normalized Haar calculus for link arrays

A continuous surjective group homomorphism transports normalized
Haar measure. The lemma applies to reindexing, projection and
selection of disjoint coordinates from independent copies.
-/

noncomputable section
namespace KS
open Wilson Energy MeasureTheory Set

theorem probability_haar {X : Type} [TopologicalSpace X] [Group X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ.IsHaarMeasure := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact
    univ isCompact_univ (by rw [measure_univ]; exact one_ne_zero)
  exact ⟨⟩

theorem haar_preserving {X Y : Type}
    [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [Group Y] [IsTopologicalGroup Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    {F : X → Y} (hc : Continuous F) (hs : Function.Surjective F)
    (hm : ∀ x y, F (x*y) = F x * F y) :
    MeasurePreserving F μ ν := by
  let := probability_haar μ
  let := probability_haar ν
  let f : X →* Y := {
    toFun := F
    map_mul' := hm
    map_one' := mul_left_cancel (show F 1 * F 1 = F 1 * 1 by rw [← hm,one_mul,mul_one]) }
  exact MonoidHom.measurePreserving (f := f) hc hs (by simp)

instance linkHaar_right : linkHaar.IsMulRightInvariant := by
  constructor
  intro g
  let C : TopologicalSpace.PositiveCompacts SU2 := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := linkHaar.map (fun h => h*g)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
  have : μ.IsMulLeftInvariant := by unfold μ; infer_instance
  exact ((Measure.haarMeasure_eq_iff C μ).mpr measure_univ).symm.trans
    ((Measure.haarMeasure_eq_iff C linkHaar).mpr measure_univ)

instance linkHaar_inv : linkHaar.IsInvInvariant := by
  constructor
  let C : TopologicalSpace.PositiveCompacts SU2 := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure linkHaar.inv := (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
  exact ((Measure.haarMeasure_eq_iff C linkHaar.inv).mpr measure_univ).symm.trans
    ((Measure.haarMeasure_eq_iff C linkHaar).mpr measure_univ)

theorem link_product_integral {N : ℕ} [NeZero N] {𝕜 : Type} [RCLike 𝕜]
    (f : Link N → SU2 → 𝕜) :
    (∫ U, ∏ e : Link N, f e (U e.1 e.2) ∂spatialHaar N) = ∏ e, ∫ g, f e g ∂linkHaar := by
  let : MeasureSpace SU2 := ⟨linkHaar⟩
  have : SigmaFinite (volume : Measure SU2) := by change SigmaFinite linkHaar; infer_instance
  simp_rw [Fintype.prod_prod_type (α₁ := Vertex N) (α₂ := Fin 2)]
  rw [show (∫ U, ∏ x : Vertex N, ∏ i : Fin 2, f (x,i) (U x i) ∂spatialHaar N) =
    ∏ x : Vertex N, ∫ v : Fin 2 → SU2, ∏ i : Fin 2, f (x,i) (v i) from
      integral_fintype_prod_eq_prod (μ := fun _ : Vertex N => volume) (E := fun _ => Fin 2 → SU2)
        (fun x v => ∏ i : Fin 2, f (x,i) (v i))]
  exact Finset.prod_congr rfl fun x _ =>
    integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => linkHaar) (E := fun _ => SU2) (fun i => f (x,i))

end KS
