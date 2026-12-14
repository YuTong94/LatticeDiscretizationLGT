import KSRefinement.SourceDiagram
import KSRefinement.SlabTrace

/-!
# The two-cutoff theorem for finite connected source formulas

For any collection of such formulas and any preliminary coefficients
the local flags, initial radius, diagonal product and comparison bounds
are all proved. Identifying the source from a particular conditional
integral with a formula is a separate analytic question.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted Cluster
open Cover (Component Child)

variable {S : Schedule} {d : Degree 5}

/-- A list of connected terms at one degree. Different terms can be
assigned to different child roots and have different numbers of internal
positions. Scalar factors include the Taylor and rescaling constants. -/
structure Expansion (S : Schedule) (d : Degree 5) where
  count : ℕ
  child : Fin count → Slots d.k → Child S.s
  term : Fin count → Diagram S d (Slots d.k)

namespace Expansion
variable (P : Expansion S d)

def readout (i : Fin P.count) : Vertex S (Slots d.k) →L[ℝ] Space Component d :=
  assigned S.G.scale (P.child i) S.positive.le (by linarith only [S.positive])

def value (hs : S.Large) : Rule d (Space Component d) :=
  fun j z => ∑ i, P.readout i ((P.term i).eval hs j z)

theorem local_rule (hs : S.Large) : Local S (P.value hs) :=
  Local.sum Finset.univ (p := fun i j z => P.readout i ((P.term i).eval hs j z))
    fun i _ => ((P.term i).local_rule hs).map (P.readout i)

theorem formula (hs : S.Large) (j : ℕ) (z : Earlier d) (x : Fin d.k → Component) :
    P.value hs j z x = Rooted.weight S.μ (radius Cover.radius) x * ∑ i,
      ((P.term i).eval hs j z).val
        ((childSlice S.G.scale (P.child i)).push (rooted origin x)) := by
  change entry x (∑ i, P.readout i ((P.term i).eval hs j z)) = _
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => assigned_entry S.G.scale (P.child i)
    S.positive.le (by linarith only [S.positive]) _ _

end Expansion

structure System (S : Schedule) where
  large : S.Large
  seed : Fin S.k → Jets
  rhs : ∀ d : Degree 5, Expansion S d

theorem Interaction.uniform_ratio (F : Interaction S) (hf : F.Regular) :
    ∃ C : ℝ, 0 < C ∧ ∀ d i m,
      ‖F.atRatio (S.k*m) d - F.atRatio (i+S.k*m) d‖ ≤
        C * (rate S.s)^m := by
  obtain ⟨C,hc,h⟩ := F.comparison hf
  refine ⟨C,hc,fun d i m => ?_⟩
  simpa only [F.unique_path,Schedule.stage,logRatio,ite_true,ite_false,
    Bool.false_eq_true,Nat.sub_zero,Nat.zero_add] using h d (0,i) m

namespace System
variable (P : System S)

def interaction : Interaction S where
  seed := P.seed
  source d := (P.rhs d).value P.large

theorem regular : P.interaction.Regular := fun d _ => (P.rhs d).local_rule P.large

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ i d, ‖P.interaction.atRatio i d‖ ≤ C :=
  P.interaction.initial P.regular

theorem comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ d i m,
      ‖P.interaction.atRatio (S.k*m) d - P.interaction.atRatio (i+S.k*m) d‖ ≤
        C * (rate S.s)^m :=
  P.interaction.uniform_ratio P.regular

end System
end KS.Block
