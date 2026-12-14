import KSRefinement.ReflectionGlue
import KSRefinement.HalfLaw

/-!
# Closed-half events and the limiting Gram matrices

All indicators live on the original fields, including their boundary
variables. No null-boundary approximation of sets is required.
-/

noncomputable section
namespace KS.RP
open MeasureTheory Function Set Filter Topology
open scoped ENNReal Classical

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [SecondCountableTopology X] [T2Space X]
  {μ : Measure X} [IsProbabilityMeasure μ] {C : Mirror X} {F : X → ℝ}

namespace Factor
variable (B : Factor C F) (D : Glue C μ)

def restricted (s : Set X) : X → B.A.X → ℝ := s.indicator B.f

def test (s : Set X) := D.half B.A (B.restricted s)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem restricted_eq {s : Set X} (hs : ∀ x y, C.rel x y → (x ∈ s ↔ y ∈ s))
    (x y : X) (h : C.rel x y) (z : B.A.X) : B.restricted s x z = B.restricted s y z := by
  by_cases hx : x ∈ s
  · rw [restricted,indicator_of_mem hx,indicator_of_mem ((hs x y h).mp hx),B.local_eq _ _ h]
  rw [restricted,indicator_of_not_mem hx,indicator_of_not_mem (mt (hs x y h).mpr hx)]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [T2Space X] in
theorem restriction (s t : Set X) (x : X) (z : B.A.X) :
    B.restricted s x z * B.restricted t (C.θ x) z =
      (s ∩ C.θ ⁻¹' t).indicator (fun y => B.f y z * B.f (C.θ y) z) x := by
  by_cases hs : x ∈ s <;> by_cases ht : C.θ x ∈ t <;>
    simp [restricted,indicator,hs,ht]

omit [T2Space X] in
theorem pairing {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hl : ∀ x y, C.rel x y → (x ∈ s ↔ y ∈ s))
    (hr : ∀ x y, C.rel x y → (x ∈ t ↔ y ∈ t)) :
    Integrable (fun p => B.test D s p * B.test D t p) (B.A.μ.prod μ) ∧
    (∫ p, B.test D s p * B.test D t p ∂B.A.μ.prod μ) = ∫ x in s ∩ C.θ ⁻¹' t, F x ∂μ := by
  let S := s ∩ C.θ ⁻¹' t
  have hS : MeasurableSet S := hs.inter (ht.preimage C.cont.measurable)
  let H := fun p : B.A.X × X => B.f p.2 p.1 * B.f (C.θ p.2) p.1
  have hc : Continuous H := (B.cont.comp continuous_swap).mul
    (B.cont.comp ((C.cont.comp continuous_snd).prodMk continuous_fst))
  have hi : Integrable (fun p : B.A.X × X =>
      B.restricted s p.2 p.1 * B.restricted t (C.θ p.2) p.1) (B.A.μ.prod μ) := by
    have h := (hc.integrable_of_hasCompactSupport (μ := B.A.μ.prod μ)
      (HasCompactSupport.of_compactSpace _)).indicator (hS.preimage measurable_snd)
    refine h.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [B.restriction]
    by_cases hx : p.2 ∈ S
    · exact (indicator_of_mem (show p ∈ Prod.snd ⁻¹' S from hx) H).trans
        (indicator_of_mem hx (fun y => B.f y p.1 * B.f (C.θ y) p.1)).symm
    exact (indicator_of_not_mem (show p ∉ Prod.snd ⁻¹' S from hx) H).trans
      (indicator_of_not_mem hx (fun y => B.f y p.1 * B.f (C.θ y) p.1)).symm
  obtain ⟨h,e⟩ := D.pairing B.A _ _ (B.restricted_eq hl) (B.restricted_eq hr) hi
  refine ⟨h,e.trans ?_⟩
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [B.restriction]
  unfold S
  by_cases hx : x ∈ s ∩ C.θ ⁻¹' t
  · simp only [indicator_of_mem hx,B.eq]
  simp only [indicator_of_not_mem hx,integral_zero]

end Factor
end KS.RP
