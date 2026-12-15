import KSRefinement.AssignedTrace
import KSRefinement.PeriodicDerivatives

/-!
# Physical trace comparison from the finite-period coefficient identities

The background derivative estimates and the limiting Taylor remainder
are proved for every regular interaction. Coefficient identification,
physical microscopic data and successful histories remain hypotheses.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter
open scoped Classical
set_option synthInstance.maxSize 1024

namespace PhysicalParameters
variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem periodic_trace {i₀ : ℕ} {C δ H : ℝ}
    (hf : F.Regular)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hk : SufficientGroup S.c S.k)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = preliminaryWidth (charts F hf) c →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (hy : ∀ k, 0 < k → k ≤ S.k → (charts F hf k).PeriodicIdentities)
    (hw : p.model.Success T γ F (p.G*p.L) c (preliminaryWidth (charts F hf) c) B q K D)
    (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  apply p.assigned_trace hf hs hk hC hδ hH seed _ hw hc hB hq basis
  exact fun k hk' hk'' => (charts F hf k).matches_of_periodic hf
    (charts_adequate F hf k) (hy k hk' hk'')

end PhysicalParameters
end KS
