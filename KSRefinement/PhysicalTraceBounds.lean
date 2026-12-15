import KSRefinement.PhysicalCorrelations
import KSRefinement.WilsonLoopOperators

/-!
# Quantitative trace comparison in physical units

The constants in the pair and limit bounds are chosen before either
basis, even when comparing different bases at the same refinement level.
-/
noncomputable section
namespace KS
open Wilson Filter Topology
open scoped Classical
variable {N : ℕ} [NeZero N]
open Real
open scoped InnerProductSpace

namespace PhysicalParameters
variable (p : PhysicalParameters N) (γ : List Rectangle)

/-- Equation (P) and the estimate against the limit in §1.3. -/
theorem theorem_P :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let a := p.a₀ / 2 ^ n
      ∀ b : HilbertBasis ℕ ℂ (p.model.Space n),
        (∀ m ≥ n, ∀ b' : HilbertBasis ℕ ℂ (p.model.Space m),
          ‖p.model.traceRatio γ n b - p.model.traceRatio γ m b'‖ ≤
            C * exp (-c * (log (p.L/a)) ^ (1/100000000000 : ℝ))) ∧
        ‖p.model.traceRatio γ n b - (p.limitValue γ : ℂ)‖ ≤
          C * exp (-c * (log (p.L/a)) ^ (1/100000000000 : ℝ)) := by
  obtain ⟨C,c,hC,hc,_,v,hv,_,_,n₀,hn⟩ := p.correlation_refinement γ
  have he : p.limitValue γ = v := hv.limUnder_eq
  refine ⟨C,c,hC,hc,n₀,fun n h b => ?_⟩
  simp only [Model.trace_ratio,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨fun m hm _ => (hn _ h).1 m hm,(hn _ h).2⟩

theorem trace_summable (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    Summable (fun n => ‖p.model.traceRatio γ n (b n) - (p.limitValue γ : ℂ)‖) ∧
    Summable (fun n => ‖p.model.traceRatio γ n (b n) -
      p.model.traceRatio γ (n+1) (b (n+1))‖) := by
  obtain ⟨_,_,_,_,_,v,hv,ha,hb,_⟩ := p.correlation_refinement γ
  have he : p.limitValue γ = v := hv.limUnder_eq
  simpa only [Model.trace_ratio,he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    using And.intro ha hb

/-- The literal operator product in the numerator of §1.2. -/
theorem product_refinement (b : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n =>
      ((∑' j, ⟪b n j, p.model.gibbsOperator n
        ((γ.map (fun r => p.model.insertionOperator [r] n)).prod (b n j))⟫_ℂ) /
       (∑' j, ⟪b n j, p.model.gibbsOperator n (b n j)⟫_ℂ)).re)
        p.L p.a₀ := by
  simp only [Model.product_trace_ratio, Complex.ofReal_re]
  exact p.correlation_refinement γ

end PhysicalParameters
end KS
