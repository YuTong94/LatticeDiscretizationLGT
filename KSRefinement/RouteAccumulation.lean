import KSRefinement.RouteConnection

/-!
# Duhamel sum over retained steps

The sum uses the direct interpolation from each source mesh.
Updating a new normal coordinate leaves the older terms unchanged.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Finset

abbrev Increments (R : Route N T n k) := ∀ l : Fin R.J, R.Conn l

def accumulate (R : Route N T n k) (S : Block.Schedule) (j : ℕ) :
    R.Increments →L[ℝ] R.Conn j :=
  ∑ l : Fin R.J, if j ≤ l.val then
    (R.propagate S j l).comp (ContinuousLinearMap.proj l) else 0

theorem accumulate_apply (S : Block.Schedule) (j : ℕ) (v : R.Increments) :
    R.accumulate S j v = ∑ l : Fin R.J,
      if j ≤ l.val then R.propagate S j l (v l) else 0 := by
  rw [accumulate,_root_.sum_apply]
  refine sum_congr rfl fun l _ => ?_
  split <;> rfl

theorem accumulate_last (S : Block.Schedule) (v : R.Increments) :
    R.accumulate S R.J v = 0 := by
  rw [accumulate_apply]
  exact sum_eq_zero fun l _ => ite_eq_right (not_le.mpr l.isLt)

theorem accumulate_congr (S : Block.Schedule) {v w : R.Increments}
    (h : ∀ l : Fin R.J, j ≤ l.val → v l = w l) :
    R.accumulate S j v = R.accumulate S j w := by
  rw [accumulate_apply,accumulate_apply]
  refine sum_congr rfl fun l _ => ?_
  split
  · rename_i hl
    rw [h l hl]
  rfl

theorem accumulate_step (S : Block.Schedule) (hj : j < R.J) (v : R.Increments) :
    R.accumulate S j v = R.propagate S j (j+1) (R.accumulate S (j+1) v) + v ⟨j,hj⟩ := by
  let u : Fin R.J := ⟨j,hj⟩
  have he : v u = ∑ l, if l = u then v u else 0 := by simp
  rw [accumulate_apply,accumulate_apply,map_sum]
  conv_rhs => rhs; rw [show v ⟨j,hj⟩ = _ from he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l = u
  · subst l
    simp only [u,le_refl,↓reduceIte,not_le.mpr (Nat.lt_succ_self _),
      map_zero,zero_add,propagate_same]
  have hl' : l.val ≠ j := fun h => hl (Fin.ext h)
  rw [ite_eq_right hl,add_zero]
  by_cases h : j+1 ≤ l.val
  · rw [ite_eq_left h,ite_eq_left (by omega : j ≤ l.val),propagate_comp S (Nat.le_succ j) h l.isLt.le]
  rw [ite_eq_right h,ite_eq_right (by omega : ¬j ≤ l.val),map_zero]

end KS.Tile.Route
