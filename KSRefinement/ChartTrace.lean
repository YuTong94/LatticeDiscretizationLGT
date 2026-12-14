import KSRefinement.ChartRules
import KSRefinement.ReplayLimit

/-!
# A trace criterion using exact changes of variables and local estimates

The error constants, starting mesh, one-step comparisons and stopping
argument are internal. The two inputs still concern the physical fiber
geometry and the successful histories of the Wilson observables.
-/
noncomputable section
namespace KS.PhysicalParameters
open Tile Block

variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c b B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem chart_trace (h : Charts p T F c b) (hf : F.Regular)
    (hw : p.model.Success T γ F (p.G*p.L) c b B q K D)
    (hc : 0 < c) (hb : c ≤ b) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨i₀,A,ha,hs⟩ := h.rules hf
  simp only [Model.trace_ratio,Complex.ofReal_re]
  exact Model.regular_limit hf hs hw (mul_pos p.coupling_pos p.length_pos) hc hb ha hB hq

end KS.PhysicalParameters
