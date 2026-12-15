import KSRefinement.PhysicalTraceBounds
import KSRefinement.PhysicalConnected
import KSRefinement.Identification

/-!
# Independence from auxiliary finite-lattice choices

A model may provide any regular physical eigenbasis and any heat
kernel satisfying the defining equations. The resulting correlations
agree at each level with those constructed from its physical data.
-/
noncomputable section
namespace KS
open Wilson Filter Topology
open scoped Classical
variable {N : ℕ} [NeZero N]

namespace Model
variable (M : Model N) (γ : List Rectangle)

def parameters : PhysicalParameters N :=
  ⟨M.L,M.a₀,M.β,M.G,M.length_pos,M.spacing_pos,M.beta_pos,M.coupling_pos,M.grid⟩

theorem canonical_correlation : M.correlation γ = M.parameters.model.correlation γ := by
  funext n
  have h := M.trace_independent M.parameters.model rfl rfl rfl γ n (M.spectrum n).basis
    (M.parameters.model.spectrum n).basis
  rw [trace_ratio,trace_ratio] at h
  exact Complex.ofReal_injective h

theorem correlation_refinement : RefinementBound (M.correlation γ) M.L M.a₀ := by
  rw [M.canonical_correlation γ]
  exact M.parameters.correlation_refinement γ

theorem physical_trace_refinement (basis : ∀ n, HilbertBasis ℕ ℂ (M.Space n)) :
    RefinementBound (fun n => (M.traceRatio γ n (basis n)).re) M.L M.a₀ := by
  simp only [trace_ratio,Complex.ofReal_re]
  exact M.correlation_refinement γ

theorem physical_connected_refinement (r s : Rectangle) :
    RefinementBound (fun n => M.correlation [r,s] n -
      M.correlation [r] n * M.correlation [s] n) M.L M.a₀ := by
  rw [M.canonical_correlation [r,s],M.canonical_correlation [r],M.canonical_correlation [s]]
  exact M.parameters.connected_refinement r s

end Model
end KS
