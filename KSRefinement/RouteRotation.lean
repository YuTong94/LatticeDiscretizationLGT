import KSRefinement.RouteQuadratic
import KSRefinement.AdjustedCentering

/-!
# Simultaneous half-turns on the whole normal history

The direct interpolation acts separately on each real color
component. Consequently a turn commutes with every propagation,
without any constraint on the number of intervening levels.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}

theorem rotate_add {I : Type} (d : Fin 3) (v w : I × Fin 3 → ℝ) :
    rotate d (v+w) = rotate d v + rotate d w := by
  funext i
  simp only [rotate,halfTurn,Pi.add_apply]
  split <;> ring

theorem rotate_zero {I : Type} (d : Fin 3) :
    rotate d (0 : I × Fin 3 → ℝ) = 0 := by
  funext i
  simp [rotate,halfTurn]

theorem rotate_smul {I : Type} (d : Fin 3) (c : ℝ) (v : I × Fin 3 → ℝ) :
    rotate d (c • v) = c • rotate d v := by
  funext i
  simp only [rotate,halfTurn,Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem propagate_rotate (S : Block.Schedule) (i : ℕ) (d : Fin 3) (v : R.Conn j) :
    R.propagate S i j (rotate d v) = rotate d (R.propagate S i j v) := by
  funext e
  have hh {v w : R.Conn j} (h : channel v e.2 = channel w e.2) :
      R.propagate S i j v e = R.propagate S i j w e := by
    rw [propagate,interpolate_apply,interpolate_apply,physicalChannel,physicalChannel,h]
  change _ = halfTurn d e.2 (R.propagate S i j v e)
  by_cases he : e.2 = d
  · rw [halfTurn,if_pos he]
    exact hh (by funext a; simp [channel,rotate,halfTurn,he])
  rw [halfTurn,if_neg he,← Pi.neg_apply,← map_neg]
  exact hh (by funext a; simp [channel,rotate,halfTurn,he])

theorem insert_rotate (d : Fin 3)
    (v : Output (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) (R.Delta j) → ℝ) :
    R.insertStep j (rotate d v) = rotate d (R.insertStep j v) := rfl

def turn (R : Route N T n k) (d : Fin 3) (x : R.Inputs) : R.Inputs :=
  fun l => rotate d (x l)

theorem turn_preserves (R : Route N T n k) (d : Fin 3) :
    MeasurePreserving (R.turn d) R.joint R.joint :=
  measurePreserving_pi R.normalAt R.normalAt (f := fun _ => rotate d)
    (fun _ => rotate_preserves d)

omit [NeZero N] [NeZero T] in
theorem normalScale_rotate (ρ : ℝ) (d : Fin 3) (z : R.Axes j → ℝ) :
    R.normalScale ρ j (rotate d z) = rotate d (R.normalScale ρ j z) :=
  (rotate_smul d (√(R.variance ρ j)) z).symm

theorem fresh_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (d : Fin 3) (z : R.Axes j → ℝ) :
    R.fresh hA ρ j (rotate d z) = rotate d (R.fresh hA ρ j z) := by
  simp only [fresh,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    normalScale_rotate,(R.rule hA j).noise_half hA (charts_adequate A hA _) (hc _),
    insert_rotate,rotate_smul]

theorem gaussian_rotate (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (d : Fin 3) (hj : j ≤ R.J) (x : R.Inputs) :
    R.gaussianField hA ρ j (R.turn d x) = rotate d (R.gaussianField hA ρ j x) := by
  induction hj using Nat.decreasingInduction with
  | self => rw [gaussian_initial,gaussian_initial,rotate_zero]
  | of_succ j hj ih =>
    rw [gaussian_step hA ρ hj,gaussian_step hA ρ hj,ih,propagate_rotate,rotate_add]
    exact congrArg (_ + ·) (fresh_rotate (R := R) (j := j) hA hc ρ d (x ⟨j,hj⟩))

end KS.Tile.Route
