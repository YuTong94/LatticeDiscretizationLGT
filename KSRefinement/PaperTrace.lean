import KSRefinement.PhysicalTraceBounds
import KSRefinement.Identification

/-!
# The two traces in the paper

The bases in the two sums can be chosen independently. This formulation
also gives witnesses for their existence and establishes summability
before using the total operations for sums and division.
-/
noncomputable section
namespace KS.Paper
open Wilson Real Filter Topology
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] (p : PhysicalParameters N) (γ : List Rectangle)

abbrev Basis (n : ℕ) := HilbertBasis ℕ ℂ (p.model.Space n)

def energyBasis (n : ℕ) : Basis p n := (p.model.spectrum n).basis

theorem physical_space (n : ℕ) :
    (p.model.spectrum n).sector = Hamiltonian.Poly.sector (N * 2^n) :=
  (p.model.spectrum n).sector_eq

def inserted (n : ℕ) (b : Basis p n) (j : ℕ) : ℂ :=
  ⟪b j, p.model.gibbsOperator n
    ((γ.map (fun r => p.model.insertionOperator [r] n)).prod (b j))⟫_ℂ

def uninserted (n : ℕ) (b : Basis p n) (j : ℕ) : ℂ :=
  ⟪b j, p.model.gibbsOperator n (b j)⟫_ℂ

def thermal (n : ℕ) (b d : Basis p n) : ℂ :=
  (∑' j, inserted p γ n b j) / (∑' j, uninserted p n d j)

/-- One common pair of sums for every choice of bases.
The empty list is permitted and does not affect positivity of the denominator. -/
theorem traces (n : ℕ) :
    Nonempty (Basis p n) ∧ ∃ X Z : ℂ, 0 < Z.re ∧ Z.im = 0 ∧ X.im = 0 ∧
    ∀ b : Basis p n, HasSum (inserted p γ n b) X ∧ HasSum (uninserted p n b) Z := by
  let E := (p.model.spectrum n).data
  refine ⟨⟨energyBasis p n⟩,
    ↑(∑' i, E.weight p.β i * E.expect i (p.model.insertion γ n)),
    ↑(∑' i, E.weight p.β i),?_,rfl,rfl,fun b => ⟨?_,?_⟩⟩
  · exact (p.model.partition 1 n).2
  · unfold inserted
    rw [← Model.insertionOperator_prod]
    exact p.model.insertion_trace γ n b
  · exact p.model.gibbs_trace n b

theorem thermal_eq (n : ℕ) (b d : Basis p n) :
    thermal p γ n b d = (p.model.correlation γ n : ℂ) := by
  obtain ⟨_,X,Z,_,_,_,h⟩ := traces p γ n
  unfold thermal
  rw [(h d).2.tsum_eq, ← (h b).2.tsum_eq]
  exact p.model.product_trace_ratio γ n b

theorem thermal_unit (n : ℕ) (b d : Basis p n) :
    ‖thermal p γ n b d‖ ≤ 1 := by
  rw [thermal_eq,Complex.norm_real,Real.norm_eq_abs]
  exact p.model.correlation_unit γ n

theorem empty (n : ℕ) (b d : Basis p n) :
    thermal p [] n b d = 1 := by
  obtain ⟨_,_,Z,hZ,_,_,h⟩ := traces p [] n
  have hne : Z ≠ 0 := fun h => by simp [h] at hZ
  have h₁ : inserted p [] n b = uninserted p n b := by
    funext j
    simp [inserted,uninserted]
  unfold thermal
  rw [h₁,(h b).2.tsum_eq,(h d).2.tsum_eq,div_self hne]

end KS.Paper
