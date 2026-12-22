import KSRefinement.RealTime.SampleResult

/-!
# Real-time thermal Wilson loops under spatial refinement

All inputs are the original physical parameters and the ordered list of
initial rectangles, including their positive spatial flow times. In
particular the time modulus and the comparison of Euclidean products are
proved here for the physical model.
-/
noncomputable section
namespace KS.RealTime
open Filter Real Topology Wilson
set_option synthInstance.maxSize 4096

variable {N m : ℕ} [NeZero N] (p : PhysicalParameters N) (γ : Fin m → Rectangle)

/-- A second proof using direct scalar continuation at both ends. -/
theorem direct_refinement : Refines N (value p γ) := by
  obtain ⟨T,hT,ht⟩ := p.short_eventually.exists
  let : NeZero T := ⟨hT.ne'⟩
  obtain ⟨R,_⟩ := p.trajectory_exists ht 0
  obtain ⟨u₀,h₀,hu,h⟩ := time_modulus R γ
  exact refines_of_increment p γ R zero_le_two timeExponent_pos h₀ hu h

/-- A single limit for all compact time windows. -/
def limitValue := limit (value p γ)

theorem continuous_limit : Continuous (limitValue p γ) :=
  (refinement p γ).continuous (value_continuous p γ)

theorem tendsto_value (t : Fin m → ℝ) :
    Tendsto (fun n => value p γ n t) atTop (𝓝 (limitValue p γ t)) :=
  (refinement p γ).pointwise t

theorem limit_unit (t : Fin m → ℝ) : ‖limitValue p γ t‖ ≤ 1 :=
  le_of_tendsto (tendsto_value p γ t).norm (Eventually.of_forall fun n => value_unit p γ n t)

theorem uniform_trace (b d : ∀ n, Basis p.model n) {H : ℝ} (hH : 0 ≤ H) :
    TendstoUniformlyOn (fun n => timeTrace p γ n (b n) (d n))
      (limitValue p γ) atTop (box m H) := by
  simp only [timeTrace_eq]
  exact (refinement p γ).uniform hH

theorem trace_bound {H : ℝ} (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let a := p.a₀ / 2^n
      let ε := C * exp (-c * (log^[1+m/2] (p.L/a)) ^ (1/100000000000:ℝ))
      ∀ b d : Basis p.model n,
        (∀ n' ≥ n, ∀ b' d' : Basis p.model n', ∀ t ∈ box m H,
          ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖ ≤ ε) ∧
        ∀ t ∈ box m H, ‖timeTrace p γ n b d t - limitValue p γ t‖ ≤ ε := by
  obtain ⟨C,c,hC,hc,h⟩ := (refinement p γ).both hH
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp h
  refine ⟨C,c,hC,hc,n₀,?_⟩
  intro n h₀ a ε b d
  have he : error N m C c n = ε := error_physical p C c n
  rw [← he]
  simp only [timeTrace_eq]
  exact ⟨fun n' h' _ _ => (hn n h₀).1 n' h',(hn n h₀).2⟩

/-- Equation (1) with the supremum over the closed time box. The same
constants bound the uniform error relative to the continuous limit. -/
theorem sup_bound {H : ℝ} (hH : 0 ≤ H) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let a := p.a₀ / 2^n
      let ε := C * exp (-c * (log^[1+m/2] (p.L/a)) ^ (1/100000000000:ℝ))
      ∀ b d : Basis p.model n,
        (∀ n' ≥ n, ∀ b' d' : Basis p.model n',
          (⨆ t : box m H, ‖timeTrace p γ n b d t - timeTrace p γ n' b' d' t‖) ≤ ε) ∧
        (⨆ t : box m H, ‖timeTrace p γ n b d t - limitValue p γ t‖) ≤ ε := by
  obtain ⟨C,c,hC,hc,n₀,h⟩ := trace_bound p γ hH
  refine ⟨C,c,hC,hc,n₀,?_⟩
  intro n hn a ε b d
  have he : 0 ≤ ε := mul_nonneg hC.le (exp_pos _).le
  obtain ⟨h₁,h₂⟩ := h n hn b d
  exact ⟨fun n' h' b' d' => Real.iSup_le (fun t => h₁ n' h' b' d' t t.property) he,
    Real.iSup_le (fun t => h₂ t t.property) he⟩

end KS.RealTime
