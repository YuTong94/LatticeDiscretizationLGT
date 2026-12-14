import KSRefinement.ReflectionFactors

/-!
# Independent fillings of the two interiors

Take three independent fields. The first supplies the separating links.
The second and third supply the two interiors, in the same orientation.
The gluing identity applies even with measurable indicator factors.
-/

noncomputable section
namespace KS.RP
open MeasureTheory Function

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

structure Glue (C : Mirror X) (μ : Measure X) where
  fill : X → X → X
  fill_cont : Continuous (uncurry fill)
  sew : X × X × X → X
  preserves : MeasurePreserving sew (μ.prod (μ.prod μ)) μ
  left : ∀ b u v, C.rel (sew (b,u,v)) (fill b u)
  right : ∀ b u v, C.rel (C.θ (sew (b,u,v))) (fill b v)

namespace Glue
variable {C : Mirror X} {μ : Measure X} [IsProbabilityMeasure μ] (D : Glue C μ)

theorem push (A : Law) :
    MeasurePreserving (fun p : (A.X × X) × (X × X) =>
      (p.1.1,D.sew (p.1.2,p.2.1,p.2.2))) ((A.μ.prod μ).prod (μ.prod μ)) (A.μ.prod μ) :=
  ((MeasurePreserving.id A.μ).prod D.preserves).comp
    (measurePreserving_prodAssoc A.μ μ (μ.prod μ))

def half (A : Law) (f : X → A.X → ℝ) (p : A.X × X) :=
  ∫ u, f (D.fill p.2 u) p.1 ∂μ

theorem pairing (A : Law) (f g : X → A.X → ℝ)
    (hf : ∀ x y, C.rel x y → ∀ a, f x a = f y a)
    (hg : ∀ x y, C.rel x y → ∀ a, g x a = g y a)
    (hi : Integrable (fun p : A.X × X => f p.2 p.1 * g (C.θ p.2) p.1) (A.μ.prod μ)) :
    Integrable (fun p => D.half A f p * D.half A g p) (A.μ.prod μ) ∧
    (∫ p, D.half A f p * D.half A g p ∂A.μ.prod μ) =
      ∫ x, ∫ a, f x a * g (C.θ x) a ∂A.μ ∂μ := by
  let H := fun p : A.X × X => f p.2 p.1 * g (C.θ p.2) p.1
  let F := fun p : (A.X × X) × (X × X) => (p.1.1,D.sew (p.1.2,p.2.1,p.2.2))
  have hh : Integrable (H ∘ F) ((A.μ.prod μ).prod (μ.prod μ)) :=
    ((D.push A).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (p : A.X × X) :
      (∫ z, (H ∘ F) (p,z) ∂μ.prod μ) = D.half A f p * D.half A g p := by
    rw [half,half,← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact congrArg₂ (· * ·) (hf _ _ (D.left p.2 z.1 z.2) p.1)
      (hg _ _ (D.right p.2 z.1 z.2) p.1)
  have heq : (∫ p, (H ∘ F) p ∂(A.μ.prod μ).prod (μ.prod μ)) =
      ∫ q, H q ∂A.μ.prod μ := by
    have hp : Measure.map F ((A.μ.prod μ).prod (μ.prod μ)) = A.μ.prod μ := (D.push A).map_eq
    have hm : AEStronglyMeasurable H (Measure.map F ((A.μ.prod μ).prod (μ.prod μ))) :=
      hp.symm ▸ hi.aestronglyMeasurable
    exact (integral_map (D.push A).measurable.aemeasurable hm).symm.trans
      (congrArg (fun ν => ∫ q, H q ∂ν) hp)
  have hint := hh.integral_prod_left
  rw [integral_prod _ hh,integral_prod_symm _ hi] at heq
  simp only [he] at hint heq
  exact ⟨hint,heq⟩

end Glue
end KS.RP
