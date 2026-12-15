import KSRefinement.LevelInterpolation
import KSRefinement.GroupedAdjustment
import KSRefinement.RouteOverflow

/-!
# Linear propagation on a retained hierarchy

History indices run from the finest observation to the initial
representative. The map from index l to index j has j ≤ l.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}

abbrev Conn (R : Route N T n k) (j : ℕ) := Connection N T (R.L j).i
abbrev Delta (R : Route N T n k) (j : ℕ) := (R.L j).i-(R.L (j+1)).i
abbrev Pair (R : Route N T n k) (j : ℕ) := R.Conn (j+1) × (R.Axes j → ℝ)

def propagate (R : Route N T n k) (S : Block.Schedule) (j l : ℕ) :
    R.Conn l →L[ℝ] R.Conn j :=
  interpolate S N T n (R.L j).i (R.L l).i

theorem propagate_same (S : Block.Schedule) (v : R.Conn i) :
    R.propagate S i i v = v := interpolate_self S n v

theorem propagate_le (S : Block.Schedule) (j : ℕ) (v : R.Conn i) :
    ‖R.propagate S j i v‖ ≤ interpCost S * ‖v‖ := interpolate_le S n _ v

theorem propagate_comp (S : Block.Schedule) (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ R.J)
    (v : R.Conn l) :
    R.propagate S i j (R.propagate S j l v) = R.propagate S i l v :=
  interpolate_comp S (R.span hjl hl).1 (R.span hij (hjl.trans hl)).1
    (R.upper (hij.trans (hjl.trans hl))) v

omit [NeZero N] [NeZero T] in
theorem delta_le (hj : j < R.J) : R.Delta j ≤ k := by
  have hh := (R.stride j hj).2
  unfold Delta
  omega

def insertStep (R : Route N T n k) (j : ℕ) :
    (Output (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) (R.Delta j) → ℝ) →L[ℝ] R.Conn j :=
  toLevel N T (R.L j).i (R.L (j+1)).i

theorem insertStep_le (v : Output (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i)
    (R.Delta j) → ℝ) : ‖R.insertStep j v‖ ≤ ‖v‖ := toLevel_le _

theorem propagate_step (S : Block.Schedule) (hj : j < R.J) (v : R.Conn (j+1)) :
    R.side j • R.insertStep j (angularField (2^(n-(R.L j).i)) (R.Delta j) S.c
      (R.spacing (j+1) • v)) = R.propagate S j (j+1) v := by
  have hl := (R.stride j hj).1.le
  have h₀ := interpolate_angular S n hl (R.spacing (j+1) • v)
  have h₁ := congrArg ((R.side (j+1)) • ·) h₀
  dsimp only at h₁
  rw [map_smul,smul_smul,spacing,mul_inv_cancel₀ (R.side_pos _).ne',
    one_smul,smul_smul,mul_comm (R.side (j+1))] at h₁
  rw [show R.side j = (2:ℝ)^(R.Delta j) * R.side (j+1) from (R.L (j+1)).side_mul hl]
  exact h₁.symm

end KS.Tile.Route
