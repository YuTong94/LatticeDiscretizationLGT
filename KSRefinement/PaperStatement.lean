import KSRefinement.PaperTrace

/-!
# The statement in physical units with only the data of the paper

The exponent is a real number. Neither level nor any of the four
basis choices can influence the constants or the limit.
-/
noncomputable section
namespace KS.Paper
open Wilson Real Filter Topology
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N]

/-- Every initial period can be used at every positive length, coupling
and inverse temperature. -/
theorem parameters (N : ℕ) [NeZero N] {L G β : ℝ}
    (hL : 0 < L) (hG : 0 < G) (hβ : 0 < β) :
    ∃ p : PhysicalParameters N, p.L = L ∧ p.G = G ∧ p.β = β ∧ p.a₀ = L / N := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have grid : L / (L / (N:ℝ)) = N := by field_simp
  exact ⟨⟨L,L/N,β,G,hL,div_pos hL hN,hβ,hG,grid⟩,rfl,rfl,rfl,rfl⟩

theorem level (p : PhysicalParameters N) (n : ℕ) :
    0 < p.a₀ / 2^n ∧ p.L / (p.a₀ / 2^n) = ((N * 2^n : ℕ) : ℝ) := by
  refine ⟨div_pos p.spacing_pos (by positivity),?_⟩
  push_cast
  rw [← p.grid,div_div_eq_mul_div,mul_div_right_comm]

/-- Both bounds of (P), with the actual product of multiplication
operators, and with existence of the traces and of their limit. -/
theorem theorem_P (N : ℕ) [NeZero N] (G L β a₀ : ℝ)
    (hG : 0 < G) (hL : 0 < L) (hβ : 0 < β) (ha : 0 < a₀)
    (grid : L / a₀ = (N:ℝ)) (γ : List Rectangle) :
    let p : PhysicalParameters N := ⟨L,a₀,β,G,hL,ha,hβ,hG,grid⟩
    (∀ n, Nonempty (Basis p n) ∧ ∃ X Z : ℂ, 0 < Z.re ∧ Z.im = 0 ∧ X.im = 0 ∧
      ∀ b : Basis p n, HasSum (inserted p γ n b) X ∧ HasSum (uninserted p n b) Z) ∧
    ∃ C c κ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ ∧ κ = 1/100000000000 ∧
    ∃ v : ℝ, |v| ≤ 1 ∧
      (∀ b d : (n : ℕ) → Basis p n,
        Tendsto (fun n => thermal p γ n (b n) (d n)) atTop (𝓝 (v:ℂ)) ∧
        Summable (fun n => ‖thermal p γ n (b n) (d n) - (v:ℂ)‖)) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let a := a₀ / 2^n
        ∀ b d : Basis p n,
          (∀ m ≥ n, ∀ b' d' : Basis p m,
            ‖thermal p γ n b d - thermal p γ m b' d'‖ ≤
              C * exp (-c * (log (L/a)) ^ κ)) ∧
          ‖thermal p γ n b d - (v:ℂ)‖ ≤
            C * exp (-c * (log (L/a)) ^ κ) := by
  intro p
  obtain ⟨C,c,hC,hc,n₀,h⟩ := p.theorem_P γ
  refine ⟨traces p γ,C,c,1/100000000000,hC,hc,by norm_num,rfl,
    p.limitValue γ,p.limit_unit γ,?_,n₀,?_⟩
  · intro b d
    simpa only [thermal_eq,Model.trace_ratio] using
      And.intro (p.tendsto_trace γ b) (p.trace_summable γ b).1
  · intro n hn a b d
    have hh := h n hn b
    simp only [Model.trace_ratio] at hh
    simp only [thermal_eq]
    exact ⟨fun m hm b' _ => hh.1 m hm b',hh.2⟩

end KS.Paper
