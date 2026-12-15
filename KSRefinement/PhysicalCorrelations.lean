import KSRefinement.PhysicalSpatialRefinement

/-!
# Basis-independent correlations and their limits

The countable Hamiltonian eigenbasis exists at each level. Using
it in the trace theorem produces the statement in terms of physical
parameters alone. The choice of basis can then vary at every level.
-/
noncomputable section
namespace KS
open Wilson Filter Topology
open scoped Classical
variable {N : ℕ} [NeZero N]

theorem Model.correlation_unit (M : Model N) (γ : List Rectangle) (n : ℕ) :
    |M.correlation γ n| ≤ 1 := by
  rw [M.euclidean 1 γ n]
  exact ((M.lattice 1).family γ).unit_correlation n

omit [NeZero N] in
theorem RefinementBound.conclusion {R : ℕ → ℝ} {L a₀ : ℝ}
    (h : RefinementBound R L a₀) (hL : 0 < L) (ha : 0 < a₀) (hN : L / a₀ = (N:ℝ)) :
    ∃ C c : ℝ, Conclusion N R C c := by
  obtain ⟨C,c,hC,hc,_,_,_,_,_,n₀,hn⟩ := h
  refine ⟨C,c,PairBound.finish ?_ hC hc⟩
  filter_upwards [eventually_ge_atTop n₀] with n h₀ m hm
  rw [level_physical N n hL ha hN]
  exact (hn n h₀).1 m hm

namespace PhysicalParameters
variable (p : PhysicalParameters N)

theorem correlation_refinement (γ : List Rectangle) :
    RefinementBound (p.model.correlation γ) p.L p.a₀ := by
  have h := p.spatial_refinement γ (fun n => (p.model.spectrum n).basis)
  simpa only [Model.trace_ratio,Complex.ofReal_re] using h

theorem correlation_estimate (γ : List Rectangle) :
    ∃ C c : ℝ, Conclusion N (p.model.correlation γ) C c :=
  (p.correlation_refinement γ).conclusion p.length_pos p.spacing_pos p.grid

def limitValue (γ : List Rectangle) : ℝ :=
  limUnder atTop (p.model.correlation γ)

theorem tendsto_correlation (γ : List Rectangle) :
    Tendsto (p.model.correlation γ) atTop (𝓝 (p.limitValue γ)) := by
  obtain ⟨_,_,_,_,hh,_⟩ := p.correlation_refinement γ
  exact hh.tendsto_limUnder

theorem limit_unit (γ : List Rectangle) : |p.limitValue γ| ≤ 1 :=
  le_of_tendsto (p.tendsto_correlation γ).abs (Eventually.of_forall (p.model.correlation_unit γ))

theorem tendsto_trace (γ : List Rectangle) (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    Tendsto (fun n => p.model.traceRatio γ n (b n)) atTop (𝓝 (p.limitValue γ : ℂ)) := by
  simp only [Model.trace_ratio]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (p.tendsto_correlation γ)

end PhysicalParameters
end KS
