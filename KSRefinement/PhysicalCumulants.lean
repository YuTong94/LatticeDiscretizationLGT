import KSRefinement.RefinementAlgebra
import Mathlib.Order.Partition.Finpartition

/-!
# Connected correlations of any positive number of flowed loops

We partition positions in the input tuple, so coincident contours
and repeated insertions contribute with their correct multiplicities.
-/
noncomputable section
namespace KS
open Filter Topology Finset Wilson
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

/-- Joint cumulant as a finite sum of products of moments. -/
def jointCumulant (F : List Rectangle → ℝ) (γ : Fin (m+1) → Rectangle) :=
  ∑ π : Finpartition (univ : Finset (Fin (m+1))),
    ((-1:ℝ)^(π.parts.card-1) * Nat.factorial (π.parts.card-1)) *
      ∏ B ∈ π.parts, F ((B.sort (· ≤ ·)).map γ)

namespace PhysicalParameters
variable (p : PhysicalParameters N) (γ : Fin (m+1) → Rectangle)

def cumulant (n : ℕ) := jointCumulant (fun rs => p.model.correlation rs n) γ

def cumulantLimit := jointCumulant p.limitValue γ

theorem cumulant_estimate :
    HasRefinementLimit N (p.cumulant γ) (p.cumulantLimit γ) := by
  unfold cumulant cumulantLimit jointCumulant
  apply HasRefinementLimit.sum
  intro π _
  apply (HasRefinementLimit.const N _).mul
  apply HasRefinementLimit.prod
  intro B _
  exact ⟨p.tendsto_correlation _,p.correlation_estimate _⟩

theorem cumulant_refinement :
    RefinementBound (p.cumulant γ) p.L p.a₀ :=
  (p.cumulant_estimate γ).refinement p.length_pos p.spacing_pos p.grid

theorem tendsto_cumulant :
    Tendsto (p.cumulant γ) atTop (𝓝 (p.cumulantLimit γ)) :=
  (p.cumulant_estimate γ).tendsto

end PhysicalParameters
end KS
