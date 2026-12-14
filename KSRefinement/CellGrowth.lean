import KSRefinement.CellDistance

/-!
# Uniform growth from either set of bond coordinates

The center of the summation can be any coarse cell. It need not be
the location of an index in the sum.
-/
noncomputable section
namespace KS
open Decay Real
open scoped Classical

def GrowthAt {I Z : Type} [Fintype I] [PseudoMetricSpace Z] (p : I → Z) (η C : ℝ) :=
  ∀ z : Z, ∑ i, exp (-η * dist z (p i)) ≤ C

namespace Flat
variable {η : ℝ}

theorem growth_of_tag (L : Type) [Fintype L] [Nonempty L] (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T],
      ∀ (I : Type) [Fintype I] (p : I → Center N T) (l : I → L),
        Function.Injective (fun i => mark (p i) (l i)) → GrowthAt p η C := by
  obtain ⟨C,hc,h⟩ := torus_growth L hη
  refine ⟨C,hc,?_⟩
  intro N T _ _ I _ p l hi z
  let a : L := Classical.arbitrary L
  exact (sum_injection_le _ hi (fun w => exp (-η * dist (mark z a) w))
    (fun _ => (exp_pos _).le)).trans (h T N N _)

theorem coarse_growth (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], GrowthAt (coarsePos N T) η C := by
  obtain ⟨C,hc,h⟩ := growth_of_tag Label hη
  refine ⟨C,hc,?_⟩
  intro N T _ _
  exact h N T _ _ coarseTag (coarse_injective N T)

theorem fine_growth (k : ℕ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N T : ℕ, ∀ [NeZero N] [NeZero T], GrowthAt (finePos N T k) η C := by
  obtain ⟨C,hc,h⟩ := growth_of_tag (Residue (2^k) × Label) hη
  refine ⟨C,hc,?_⟩
  intro N T _ _
  exact h N T _ _ fineTag (fine_injective N T k)

end Flat
end KS
