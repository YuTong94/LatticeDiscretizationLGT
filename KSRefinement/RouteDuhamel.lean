import KSRefinement.RouteExpansion

/-!
# Exact separation of the fields in (T3)

The residual is defined on each step. At any earlier index its
contribution is a single direct interpolation from the step that
created it. No convergence or size hypothesis enters the equality.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}

abbrev Fields (R : Route N T n k) := ∀ j, R.Conn j

def defect (R : Route N T n k) (hA : A.Regular) (ρ : ℝ)
    (u : R.Fields) (x : R.Inputs) (i : Fin R.J) :=
  u i - (R.propagate S i (i.val+1) (u (i.val+1)) + R.fresh hA ρ i (x i)) -
    R.quadraticSource hA ρ i x x

theorem duhamel (hA : A.Regular) (ρ : ℝ) (u : R.Fields) (x : R.Inputs)
    (hj : j ≤ R.J) :
    u j - R.gaussianField hA ρ j x =
      R.propagate S j R.J (u R.J) + R.quadraticField hA ρ j x x +
        R.accumulate S j (R.defect hA ρ u x) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [gaussian_initial,quadratic_initial,accumulate_last,propagate_same,sub_zero,add_zero,add_zero]
  | of_succ j hj ih =>
    have hh := congrArg (R.propagate S j (j+1)) ih
    rw [map_sub,map_add,map_add,propagate_comp S (Nat.le_succ j) hj le_rfl] at hh
    rw [gaussian_step hA ρ hj,quadratic_step hA ρ hj,accumulate_step S hj]
    have he : R.defect hA ρ u x ⟨j,hj⟩ =
        u j - (R.propagate S j (j+1) (u (j+1)) + R.fresh hA ρ j (x ⟨j,hj⟩)) -
          R.quadraticSource hA ρ ⟨j,hj⟩ x x := rfl
    rw [he]
    nth_rw 1 [show R.propagate S j R.J (u R.J) = _ from
      eq_sub_of_add_eq (eq_sub_of_add_eq hh.symm)]
    abel

theorem defect_step (hj : j < R.J) (u : R.Fields) (x : R.Inputs)
    (hA : A.Regular) (ρ : ℝ) (w : R.Axes j → ℝ)
    (hu : u j = R.successor hA j (u (j+1)) w) :
    R.defect hA ρ u x ⟨j,hj⟩ =
      R.successor hA j (u (j+1)) w -
        (R.propagate S j (j+1) (u (j+1)) + R.fresh hA ρ j (x ⟨j,hj⟩)) -
        R.response hA j (R.gaussianInput hA ρ ⟨j,hj⟩ x) (R.gaussianInput hA ρ ⟨j,hj⟩ x) := by
  rw [← hu]
  rfl

end KS.Tile.Route
