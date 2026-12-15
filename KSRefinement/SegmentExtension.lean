import KSRefinement.RouteResidual
import KSRefinement.TrackingTail

/-!
# Extension of a reconstruction segment by one finer draw

The same unrestricted normal vector records all past draws. The
bound on its new coordinate follows from extendibility to a history
outside the overflow event.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {d : ℝ} {u : R.Fields}
variable {b : Budget hA k ρ L D}
open Box Transport
variable {E : Set R.Inputs} {V : States N T (R.L j).i} {U : States N T (R.L (j+1)).i}
  {w z : R.Axes j → ℝ}

theorem limited_of_viable (hx : viable (E ∪ R.overflow) j x) : R.Limited j x := by
  obtain ⟨y,hy,he⟩ := hx
  intro l hl
  rw [← he l hl]
  exact (below_limit (fun h => hy (Or.inr h)) l).le

theorem limited_update (hj : j < R.J)
    (hx : R.Limited j (Function.update x ⟨j,hj⟩ z)) : ‖z‖ ≤ R.limit j := by
  have hh := hx ⟨j,hj⟩ le_rfl
  rw [Function.update_self] at hh
  exact hh

theorem Segment.extend (a : R.Segment hA ρ L D (j+1) u x) (hj : j < R.J)
    (hx : R.Limited j (Function.update x ⟨j,hj⟩ z))
    (hw : R.Coupled L ρ j (u (j+1)) z w) :
    R.Segment hA ρ L D j (Function.update u j (R.successor hA j (u (j+1)) w))
      (Function.update x ⟨j,hj⟩ z) := by
  refine ⟨?_,hx,?_⟩
  · rw [Function.update_of_ne hj.ne']
    exact a.start
  intro l hl hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [Function.update_self,Function.update_of_ne (Nat.succ_ne_self _),Function.update_self]
    exact ⟨w,hw,rfl⟩
  have he : (⟨l,hl⟩ : Fin R.J) ≠ ⟨j,hj⟩ := fun h => hi.ne' (congrArg Fin.val h)
  rw [Function.update_of_ne he,Function.update_of_ne hi.ne',
    Function.update_of_ne (show l+1 ≠ j by omega)]
  exact a.step l hl hi

def RepresentsSegment (R : Route N T n k) (j : ℕ) (V : States N T (R.L j).i) (u : R.Fields) :=
  ∀ l, j ≤ l → l ≤ R.J →
    R.represents l (Binary.endpoint N T (R.L j).i (R.L l).i V) (u l)

theorem RepresentsSegment.current (a : R.RepresentsSegment j V u) (hj : j ≤ R.J) :
    R.represents j V (u j) := by simpa only [Binary.endpoint_refl] using a j le_rfl hj

theorem RepresentsSegment.extend (a : R.RepresentsSegment (j+1) U u)
    (hj : j < R.J) (he : R.stepMap j V = U) {v : R.Conn j} (hv : R.represents j V v) :
    R.RepresentsSegment j V (Function.update u j v) := by
  intro l hi hl
  rcases hi.eq_or_lt with rfl|hi
  · rw [Function.update_self,Binary.endpoint_refl]
    exact hv
  rw [Function.update_of_ne hi.ne']
  have hh := a l hi hl
  rw [← he,stepMap,Binary.endpoint_comp (R.stride _ hj).1.le (R.span hi hl).1] at hh
  exact hh

def segmentPath (R : Route N T n k) (hA : A.Regular) (ρ L D : ℝ) : R.PathRelation :=
  fun j V x => ∃ u : R.Fields, R.Segment hA ρ L D j u x ∧ R.RepresentsSegment j V u

end KS.Tile.Route
