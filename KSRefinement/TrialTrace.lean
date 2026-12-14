import KSRefinement.TrialPair
import KSRefinement.SourceAssembly

/-!
# A trace criterion with explicit trial actions

The transfer theorem is now specialized to the actual lattice evaluation
of the arrays. Its history hypothesis still involves conditional shell
integration, the reflection construction, and the two reconstructions.
-/

noncomputable section
namespace KS
open Block Wilson Real Filter
open scoped InnerProductSpace

variable {N T : ℕ} [NeZero N] [NeZero T]

namespace PhysicalParameters
variable (p : PhysicalParameters N)

theorem coupling_at (i : ℕ) : p.G * p.L / exp (level N i) = p.G * (p.a₀/2^i) := by
  rw [Trial.mesh,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← p.grid]
  have := p.spacing_pos
  have := p.length_pos
  field_simp
  ring

variable (γ : List Rectangle) (P : Parameters) (ht : SlabTime.Short (p.aspect T))
  {μ : ℝ} (hp : 0 < μ) (hd : μ < SlabTime.exponent (p.aspect T) / 2)

def Histories (A : Interaction (p.schedule P ht μ hp hd)) :=
  ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ i j,
    Grouped P.k n i → Grouped P.k i j →
    Scales (level N n) (level N i) (level N j) P.K P.T →
    Nonempty (Trial.History (p.model.lattice T) γ P A (p.G*p.L) n m i j)

theorem trial_trace (hP : 2 ≤ P.A)
    (hc : Trial.volumeCost N T hp (p.G*p.L) ≤ P.A)
    (A : Interaction (p.schedule P ht μ hp hd)) (ha : A.Regular)
    (hw : p.Histories γ P ht hp hd A)
    (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (b n)).re) p.L p.a₀ := by
  apply p.slab_trace γ (T := T) _ b
  refine ⟨P,hP,ht,μ,hp,hd,A,ha,?_⟩
  filter_upwards [hw] with n hn
  intro m hm i j hi hj hs
  exact (hn m hm i j hi hj hs).map fun W =>
    W.coupled ha rfl (mul_pos p.coupling_pos p.length_pos) hc hm hi

theorem diagram_trace (hP : 2 ≤ P.A)
    (hc : Trial.volumeCost N T hp (p.G*p.L) ≤ P.A)
    (F : Block.System (p.schedule P ht μ hp hd))
    (hw : p.Histories γ P ht hp hd F.interaction)
    (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (b n)).re) p.L p.a₀ :=
  p.trial_trace γ P ht hp hd hP hc F.interaction F.regular hw b

end PhysicalParameters
end KS
