import KSRefinement.RealTime.Stationarity
import KSRefinement.RealTime.TwoPointComparison

/-!
# Real-time thermal Wilson loops under spatial refinement

`KS.RealTime.theorem_real_time` gives the estimate (1) in physical units.
The indices in `Fin m` specify the operator order. Times in the closed box
are independent, with no ordering or distinctness assumption. The same
continuous limit works for every horizon and every choice of trace bases.

See `docs/RealTime.md` for the proof guide, including the independent
spectral proof of `twoPoint_bound` and the comparison with the note.
-/
noncomputable section
namespace KS.RealTime
open Filter Real Topology Wilson
open scoped InnerProductSpace

variable {N m : ℕ} [NeZero N]

/-- Direct expansion of the physical trace. Here `U t` acts in the energy
basis by the multiplier exp(-i t E). -/
theorem timeTrace_formula (p : PhysicalParameters N) (γ : Fin m → Rectangle)
    (n : ℕ) (b d : Basis p.model n) (t : Fin m → ℝ) :
    timeTrace p γ n b d t =
      (∑' k, ⟪b k,p.model.gibbsOperator n
        (((List.finRange m).map (fun j =>
          (energy p.model n).U (-t j) * p.model.insertionOperator [γ j] n *
            (energy p.model n).U (t j))).prod (b k))⟫_ℂ) /
      (∑' k, ⟪d k,p.model.gibbsOperator n (d k)⟫_ℂ) := by
  simp only [timeTrace,thermal,numerator,denominator,orderedList,List.map_map,
    Function.comp_def,heisenberg]

/-- All fixed product lengths, including the stationary one-point case.
The comparison to every finer lattice and the error to the limit have
the same constants, uniformly over the entire time box. -/
theorem theorem_real_time (N : ℕ) [NeZero N] (G L β a₀ : ℝ)
    (hG : 0 < G) (hL : 0 < L) (hβ : 0 < β) (ha : 0 < a₀)
    (grid : L / a₀ = (N:ℝ)) (m : ℕ) (γ : Fin m → Rectangle) :
    let p : PhysicalParameters N := ⟨L,a₀,β,G,hL,ha,hβ,hG,grid⟩
    (∀ n t, Nonempty (Basis p.model n) ∧ ∃ X Z : ℂ, 0 < Z.re ∧ Z.im = 0 ∧
      ∀ b : Basis p.model n, HasSum (numerator p.model γ n (orderedList t) b) X ∧
        HasSum (denominator p.model n b) Z) ∧
    ∃ v : (Fin m → ℝ) → ℂ, Continuous v ∧ (∀ t, ‖v t‖ ≤ 1) ∧
    ∀ H : ℝ, 0 ≤ H →
      (∀ b d : ∀ n, Basis p.model n, TendstoUniformlyOn
        (fun n => timeTrace p γ n (b n) (d n)) v atTop {t | ∀ j, |t j| ≤ H}) ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := a₀ / 2^n
        let ε := C * exp (-c * (log^[1+m/2] (L/a)) ^ (1/100000000000:ℝ))
        ∀ b d : Basis p.model n,
          (∀ n' ≥ n, ∀ b' d' : Basis p.model n',
            (⨆ t : box m H, ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖) ≤ ε) ∧
          (⨆ t : box m H, ‖timeTrace p γ n b d t - v t‖) ≤ ε := by
  intro p
  exact ⟨fun n t => trace_exists p.model γ n (orderedList t),limitValue p γ,
    continuous_limit p γ,limit_unit p γ,fun _ hH =>
      ⟨fun b d => uniform_trace p γ b d hH,sup_bound p γ hH⟩⟩

end KS.RealTime
