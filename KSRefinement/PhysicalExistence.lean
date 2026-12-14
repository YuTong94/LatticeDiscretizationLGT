import KSRefinement.HeatGenerator
import KSRefinement.StrictKernel
import KSRefinement.HeatGauge
import KSRefinement.PhysicalTrace

/-!
# The finite-lattice theory from physical parameters

Both existence statements use the full interacting differential expression.
The same positive coupling can be used at every dyadic level. The trace
identity and the independence of the time subdivision need no multiscale
estimate.
-/

noncomputable section
namespace KS
open Wilson MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] {G a : ℝ}

namespace Hamiltonian.Poly

def Family.heat {hG : 0 < G} (B : Family N hG a) : Heat N G a where
  kernel := B.k
  continuous := fun t _ => B.continuous_k t
  positive := fun _ ht => B.strict ht
  symmetric := fun _ ht => B.symmetric ht
  invariant := fun _ ht => B.invariant ht
  generator := by
    intro f hf U t ht
    let F : CF N := ⟨f,hf.continuous⟩
    let Y : CF N := ⟨H G a f,hf.image⟩
    have h : Graph G a F Y := ⟨hf.domain,rfl⟩
    change HasDerivWithinAt (fun s => evolve B.k F s U) (-evolve B.k Y t U) _ _
    rw [B.evolution ht]
    exact (B.generator h U ht).congr (fun _ hs => B.evolution hs F U) (B.evolution ht F U)

theorem heat (N : ℕ) [NeZero N] (hG : 0 < G) (a : ℝ) : Nonempty (Heat N G a) :=
  ⟨(family N hG a).some.heat⟩

end Hamiltonian.Poly

/-- All the external physical data of the dyadic problem. -/
structure PhysicalParameters (N : ℕ) [NeZero N] where
  L : ℝ
  a₀ : ℝ
  β : ℝ
  G : ℝ
  length_pos : 0 < L
  spacing_pos : 0 < a₀
  beta_pos : 0 < β
  coupling_pos : 0 < G
  grid : L / a₀ = (N : ℝ)

namespace PhysicalParameters
variable (p : PhysicalParameters N)

/-- The spectrum and the transfer kernel are constructed at each scale. -/
def model : Model N where
  L := p.L
  a₀ := p.a₀
  β := p.β
  G := p.G
  length_pos := p.length_pos
  spacing_pos := p.spacing_pos
  beta_pos := p.beta_pos
  coupling_pos := p.coupling_pos
  grid := p.grid
  spectrum n := (Hamiltonian.Poly.spectrum (N*2^n) p.coupling_pos (p.a₀/2^n)).some
  heat n := (Hamiltonian.Poly.heat (N*2^n) p.coupling_pos (p.a₀/2^n)).some

theorem exact_trace (T : ℕ) [NeZero T] (γ : List Rectangle) (n : ℕ)
    (b : HilbertBasis ℕ ℂ (p.model.Space n)) :
    0 < (∑' j, ⟪b j,p.model.gibbsOperator n (b j)⟫_ℂ).re ∧
    p.model.traceRatio γ n b =
      ((∫ u, p.model.insertion γ n (slice u) ∂((p.model.lattice T).laws n).μ : ℝ) : ℂ) :=
  ⟨p.model.gibbs_trace_pos n b,by rw [Model.trace_ratio,p.model.euclidean T]⟩

theorem subdivision (T T' : ℕ) [NeZero T] [NeZero T'] (n : ℕ) :
    ((p.model.lattice T).laws n).μ.map slice = ((p.model.lattice T').laws n).μ.map slice :=
  p.model.subdivision T T' n

theorem trace_refinement (T : ℕ) [NeZero T] (γ : List Rectangle)
    (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) (W : Construction (p.model.lattice T) γ) :
    RefinementBound (fun n => (p.model.traceRatio γ n (b n)).re) p.L p.a₀ :=
  p.model.trace_refinement γ T b W

theorem response_trace_refinement (T : ℕ) [NeZero T] (γ : List Rectangle)
    (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n))
    (W : ResponseConstruction (p.model.lattice T) γ) :
    RefinementBound (fun n => (p.model.traceRatio γ n (b n)).re) p.L p.a₀ :=
  p.model.response_trace_refinement γ T b W

end PhysicalParameters
end KS
