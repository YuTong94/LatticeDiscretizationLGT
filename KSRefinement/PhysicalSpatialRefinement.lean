import KSRefinement.WilsonSpatialEstimate
import KSRefinement.SpatialRefinementCriterion

/-!
# Spatial refinement of the physical thermal trace

The Wilson stencil satisfies the spatial comparison on every aligned
pair of dyadic levels. The trajectory construction supplies the
Euclidean approximation and all multiscale estimates.
-/
noncomputable section
namespace KS.PhysicalParameters
open SpatialFlow.Local
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

theorem spatial_refinement (p : PhysicalParameters N) (γ : List Wilson.Rectangle)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨A,c,hc,h⟩ := spatial_estimate p.model γ
  exact refinement_of_spatial h hc mass_nonneg (fun _ => stencil_bounded _) basis

end KS.PhysicalParameters
