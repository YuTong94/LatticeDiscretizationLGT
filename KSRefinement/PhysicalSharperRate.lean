import KSRefinement.TerminalScale
import KSRefinement.PhysicalComparisonBounds
import KSRefinement.PhysicalCorrelations

/-!
# A sharper exponent for the physical trace

The common grid for the law comparison is unchanged. For the observable
comparison we can select a different terminal grid on the same hierarchy,
because the observable estimate is uniform in that choice.
-/
noncomputable section
namespace KS.PhysicalParameters
open Filter Real
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] (p : PhysicalParameters N) (γ : List Wilson.Rectangle)
attribute [local irreducible] Stability.amplitude

theorem sharper_pair :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      |p.model.correlation γ n - p.model.correlation γ m| ≤
        C * exp (-c * (level N n)^TerminalScale.exponent) := by
  obtain ⟨T,hT,ht⟩ := p.short_eventually.exists
  let : NeZero T := ⟨hT.ne'⟩
  obtain ⟨R,_⟩ := p.trajectory_exists ht 0
  obtain ⟨A,q,K,D,hA,hq,hK,hobs⟩ := R.observable_cost γ
  obtain ⟨L,hL,hlaw⟩ := R.grid K D hK
  let B := Stability.amplitude A
  have hB := Stability.amplitude_pos (one_le_two.trans hA)
  let W := A+3+2*(1+A*A)
  have hW : 0 < W := by unfold W; linarith [mul_self_nonneg A]
  let c := TerminalScale.rate q B R.S.k
  have hc : 0 < c := TerminalScale.rate_pos hq _ _
  refine ⟨2*L+2*W,c,by positivity,hc,?_⟩
  filter_upwards [hlaw,(level_top N).eventually
    (TerminalScale.estimate N R.S.k R.S.steps D hK (one_le_two.trans hA) hB hq)]
    with n hn hs m hm
  obtain ⟨i,_,hi,_,hgrid,hl⟩ := hn
  obtain ⟨j,hj,hD,hsep,hw,hcost,hsharp⟩ := hs i hgrid.coarse
  let f := exp (-c * (level N n)^TerminalScale.exponent)
  have ht' : Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤ L * f :=
    (hl m hm).trans (mul_le_mul_of_nonneg_left hcost hL.le)
  have ho (r : ℕ) (hr : n ≤ r) : p.model.meanDiscrepancy T γ r i ≤ W * f :=
    (hobs r i j (hi.le.trans hr) hj hD hsep hw).trans hsharp
  refine (p.model.compare_blocked T γ n m i).trans
    ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht' zero_le_two)
      (ho n le_rfl)) (ho m hm)).trans_eq ?_)
  change 2 * (L * f) + W * f + W * f = (2 * L + 2 * W) * f
  ring

/-- Both inequalities of §1.3 with exponent 5 × 10⁻¹⁰. This only
improves the bound on the same correlations and the same limit. -/
theorem theorem_P_sharper :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let a := p.a₀ / 2 ^ n
      ∀ b : HilbertBasis ℕ ℂ (p.model.Space n),
        (∀ m ≥ n, ∀ b' : HilbertBasis ℕ ℂ (p.model.Space m),
          ‖p.model.traceRatio γ n b - p.model.traceRatio γ m b'‖ ≤
            C * exp (-c * (log (p.L/a)) ^ (1/2000000000 : ℝ))) ∧
        ‖p.model.traceRatio γ n b - (p.limitValue γ : ℂ)‖ ≤
          C * exp (-c * (log (p.L/a)) ^ (1/2000000000 : ℝ)) := by
  obtain ⟨C,c,hC,hc,h⟩ := p.sharper_pair γ
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp h
  refine ⟨C,c,hC,hc,n₀,fun n h₀ b => ?_⟩
  have he := hn n h₀
  rw [level_physical N n p.length_pos p.spacing_pos p.grid] at he
  simp only [Model.trace_ratio,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨fun m hm _ => he m hm,le_of_tendsto (tendsto_const_nhds.sub
    (p.tendsto_correlation γ)).abs ((eventually_ge_atTop n).mono he)⟩

end KS.PhysicalParameters
