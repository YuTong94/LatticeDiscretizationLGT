import KSRefinement.Convergence
import KSRefinement.Euclidean
import KSRefinement.Energy

/-!
# Spatial refinement of equal-time Wilson products

The initial spatial and temporal side counts are N and T. Both double on
refinement. Every observable is evaluated on the initial spatial slice.
The kernel law, the solution of the flow and the analytic estimates are
inputs. The thermal trace identity in theorem_P is an explicit hypothesis.
-/

noncomputable section
open MeasureTheory Filter Topology Real
namespace KS

/-- The flow is a solution of the stated spatial Wilson ODE. No flow is
applied to the law. Each slab law carries a continuous positive kernel. -/
structure Lattice (N T : ℕ) [NeZero N] [NeZero T] where
  a₀ : ℝ
  positive : 0 < a₀
  laws : ∀ j : ℕ, SlabLaw (N * 2^j) (T * 2^j)
  flow : ∀ j : ℕ, Wilson.Flow (N * 2^j)
  solution : ∀ j, Energy.Solves (a₀ / 2^j) (flow j)
  equivariant : ∀ j, Wilson.Equivariant (flow j)
  measurable : ∀ j s, Measurable (flow j s)

variable {N T : ℕ} [NeZero N] [NeZero T] (D : Lattice N T)

/-- Rectangles and physical flow times are fixed before choosing j. -/
def Lattice.family (γ : List Wilson.Rectangle) : Family where
  Ω j := SpaceTime (N * 2^j) (T * 2^j)
  μ j := (D.laws j).μ
  prob j := (D.laws j).prob
  F j u := Wilson.observable (D.flow j) (γ.map (Wilson.Rectangle.onMesh N j)) (slice u)
  measurable j := (Wilson.measurable_observable _ (D.measurable j) _).comp (measurable_slice _ _)
  unit j u := Wilson.abs_observable_le_one (D.flow j) _ (slice u)

theorem Lattice.integral (γ : List Wilson.Rectangle) (j : ℕ) :
    (D.family γ).correlation j =
      ∫ u, Wilson.observable (D.flow j) (γ.map (Wilson.Rectangle.onMesh N j)) (slice u)
        ∂slabMeasure (T * 2^j) (D.laws j).kernel := by
  rw [← (D.laws j).density]
  rfl

theorem Lattice.gauge_invariant (γ : List Wilson.Rectangle) (j : ℕ)
    (g : Wilson.Gauge (N * 2^j)) (U : Wilson.Config (N * 2^j)) :
    Wilson.observable (D.flow j) (γ.map (Wilson.Rectangle.onMesh N j)) (Wilson.gauge g U) =
      Wilson.observable (D.flow j) (γ.map (Wilson.Rectangle.onMesh N j)) U :=
  Wilson.observable_gauge _ (D.equivariant j) _ g U

theorem wilson_convergence (γ : List Wilson.Rectangle) (E : Estimates (D.family γ) N) :
    ∃ C : ℝ, Conclusion N (D.family γ).correlation C E.P.c :=
  convergence E

/-- Conditional form of (P). To apply this to the Hamiltonian, instantiate R
with the physical normalized trace and prove trace_law and E for that model. -/
theorem theorem_P (γ : List Wilson.Rectangle) (L : ℝ) (hL : 0 < L)
    (hgrid : L / D.a₀ = (N : ℝ)) (R : ℕ → ℝ)
    (trace_law : ∀ n, R n = (D.family γ).correlation n)
    (E : Estimates (D.family γ) N) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ CauchySeq R ∧
      ∃ v : ℝ, Tendsto R atTop (𝓝 v) ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := D.a₀ / 2 ^ n
        (∀ m ≥ n, |R n - R m| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ))) ∧
        |R n - v| ≤ C * exp (-c * (log (L/a)) ^ (1/100000000000 : ℝ)) := by
  obtain ⟨C, h⟩ := wilson_convergence D γ E
  rw [funext trace_law]
  exact ⟨C, E.P.c, h.C_pos, h.c_pos, h.cauchy, h.physical hL D.positive hgrid⟩

/-- Connected correlations need three instances of the estimates. -/
theorem connected_wilson (r s : Wilson.Rectangle)
    (hr : Estimates (D.family [r]) N) (hs : Estimates (D.family [s]) N)
    (hp : Estimates (D.family [r, s]) N) :
    ∃ C c : ℝ, Conclusion N (fun n => (D.family [r, s]).correlation n -
      (D.family [r]).correlation n * (D.family [s]).correlation n) C c := by
  obtain ⟨_, a⟩ := convergence hr
  obtain ⟨_, b⟩ := convergence hs
  obtain ⟨_, p⟩ := convergence hp
  exact ⟨_, _, connected (D.family [r]).unit_correlation (D.family [s]).unit_correlation a b p⟩

end KS
