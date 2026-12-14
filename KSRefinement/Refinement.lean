import KSRefinement.UniformChart
import KSRefinement.Near

/-!
# Uniform exponential inverse estimates at every depth, §§4.3, 4.5, 4.7

The order of choices is important. The flat matrix estimate uses only
the quadratic data. The flat Taylor coefficients can then be bounded by
finite triangular induction. The estimate at a nonzero background uses
these bounds once. The exponent of the preceding nonflat inverse is never
an input to the next step.
-/
noncomputable section
namespace KS.Decay
open Real Finset

variable {X : Type} [Fintype X] [PseudoMetricSpace X] [DecidableEq X]
  {γ A B μ C M δ r : ℝ} {p : ℕ}

/-- Primitive local estimates for the Hessians in a product chart. No
global comparison with a flat matrix, spectral lower bound, or inverse
is required for either of the two segments H and Q. -/
structure LocalChart (H Q : ℝ → Matrix X X ℝ)
    (γ A B μ C M δ r : ℝ) (p : ℕ) where
  flat : X → Matrix X X ℝ
  symm : ∀ a i j, flat a i j = flat a j i
  geometry : ∀ a, FlatGeometry (flat a) γ A B
  terms : LocalTerms (H 0) flat μ C M δ p
  toMin : Segment H μ C r
  atMin : Segment Q μ C r
  join : Q 0 = H 1

def LocalChart.assemble {H Q : ℝ → Matrix X X ℝ}
    (d : LocalChart H Q γ A B μ C M δ r p)
    (hμ : 0 < μ) (hM : 0 < M) (hδ : 0 ≤ δ) : ChartInput H Q γ A B μ C M δ r p :=
  ⟨d.flat, d.geometry, d.symm, d.terms.rows hμ, d.terms.near hμ hM hδ,
    d.toMin, d.atMin, d.join⟩

/-- A fixed exponent for the Gaussian matrices, chosen before the
higher-order Taylor data. The output is at twice the working rate. -/
theorem flat_reserve (L : Type) [Fintype L] [DecidableEq L]
    (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B) (hμ : 0 < μ) (C : ℝ) :
    ∃ α V : ℝ, 0 < α ∧ 2*α < μ ∧ 0 < V ∧
      ∀ (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
        (H : Matrix (TorusIndex n m k L) (TorusIndex n m k L) ℝ),
        (∀ i j, H i j = H j i) → FlatGeometry H γ A B → Rows μ C H →
          Controlled (2*α) V (flatGap γ A B) H := by
  have hg : 0 < flatGap γ A B := lt_min one_pos (div_pos hγ (mul_pos hA hB))
  obtain ⟨θ, V, hθ, ht, hV, h⟩ := all_tori L hg hμ C
  refine ⟨θ/2, V, by positivity, by linarith, hV, ?_⟩
  intro n m k _ _ _ H symm geom rows
  rw [show 2 * (θ/2) = θ by ring]
  exact h n m k H symm (geom.gap hγ hA hB) rows

/-- Simultaneous bounds for the Hessian at the chart origin, the Hessian at
the minimum, the displaced Hessian and the matrix in the Morse substitution.
Each matrix has a genuine inverse, and all shifts u ≥ 0 are included. -/
def FourBounds (η V g : ℝ) (H Q : ℝ → Matrix X X ℝ) : Prop :=
  AtFour (fun K => Gap g K ∧ Controlled η V g K) H Q

/-- The side counts n,m,k need not follow any prescribed growth law.
The index i may include all microscopic cutoffs and volume parameters.
The level j may be arbitrarily deep. Local bounds are allowed to grow
polynomially in the level's Taylor coefficient norms. -/
theorem all_refinements {ι : Type} (J : KS.JetData ι)
    (L : Type) [Fintype L] [DecidableEq L] (hγ : 0 < γ) (hA : 0 < A)
    (hB : 0 < B) (hμ : 0 < μ) {a : ℝ} (ha : 0 ≤ a) (b p : ℕ) :
    ∃ M ρ η V W : ℝ, 0 < M ∧ 0 < ρ ∧ 0 < η ∧ η ≤ μ/2 ∧ 0 < V ∧ 0 < W ∧
      ∀ (i : ι) (j : ℕ) (n m k : ℕ) [NeZero n] [NeZero m] [NeZero k]
        (H Q : ℝ → Matrix (TorusIndex n m k L) (TorusIndex n m k L) ℝ)
        (C δ r : ℝ), C ≤ a * (1 + J.size i j)^b →
        0 ≤ δ → δ ≤ ρ → 0 ≤ r → r ≤ ρ →
        LocalChart H Q γ A B μ C M δ r p →
        FourBounds η V (flatGap γ A B / 4) H Q ∧
        AtFour (fun K => (∀ i j, K i j = K j i) ∧ Rows μ W K) H Q := by
  let g := flatGap γ A B
  have hg : 0 < g := lt_min one_pos (div_pos hγ (mul_pos hA hB))
  obtain ⟨D, hD, hjet⟩ := J.uniform_polynomial ha b
  obtain ⟨M, ρ, hbudget⟩ := choose_budget hg hμ hD p
  obtain ⟨η, V, hη, hη', hV, hinv⟩ := all_tori L (by positivity : 0 < g/4) hμ (D+g)
  refine ⟨M, ρ, η, V, D+g, hbudget.radius, hbudget.small, hη, hη', hV, add_pos hD hg, ?_⟩
  intro i j n m k _ _ _ H Q C δ r hC hδ hδ' hr hr' d
  have f := (d.assemble hμ hbudget.radius hδ).forward hγ hA hB hμ hbudget
    (torus_doubling M) (hC.trans (hjet i j)) hδ hδ' hr hr'
  exact ⟨f.map (fun K h => ⟨h.2.1, hinv n m k K h.1 h.2.1 h.2.2⟩),
    f.map (fun _ h => ⟨h.1, h.2.2⟩)⟩

/-- Direct form of the conclusion, without a totalized inverse convention. -/
theorem FourBounds.inverse {η V g : ℝ} {H Q : ℝ → Matrix X X ℝ}
    (h : FourBounds η V g H Q) :
    AtFour (fun K => K * K⁻¹ = 1 ∧ K⁻¹ * K = 1 ∧
      ∀ i, ∑ j, exp (η*dist i j) * |K⁻¹ i j| ≤ V / (g/2)) H Q :=
  AtFour.map h (fun _ hK => hK.2.at_zero)

end KS.Decay
