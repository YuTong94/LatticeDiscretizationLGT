import KSRefinement.RouteQuadratic

/-!
# Expansion and exact orbit identity in physical units

The representative at the parent is given in physical units. The
trial action uses logarithms in angle units, so the incoming field
is multiplied by its spacing before the adjusted map is evaluated.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box
variable {C s μ : ℝ} {V : States N T (R.L j).i} {v : R.Conn (j+1)}
  {w : R.Axes j → ℝ}

def incoming (R : Route N T n k) (j : ℕ) (v : R.Conn (j+1)) (w : R.Axes j → ℝ) :
    R.Pair j := (R.spacing (j+1) • v,w)

def successor (R : Route N T n k) (hA : A.Regular) (j : ℕ) (v : R.Conn (j+1))
    (w : R.Axes j → ℝ) : R.Conn j :=
  R.side j • R.insertStep j
    ((R.rule hA j).adjusted (R.microDepth j) (R.incoming j v w))

def represents (R : Route N T n k) (j : ℕ) (U : States N T (R.L j).i) (v : R.Conn j) :=
  RepresentsAngles (lift U) (R.spacing j • v)

theorem successor_represents (hj : j < R.J) (h : (R.rule hA j).AdjustedControl s C μ)
    (hp : ‖R.incoming j v w‖ < s)
    {g : Frame} (hg : Period (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) g)
    (he : carried _ _ (R.Delta j) g (readFine N T (R.stride j hj).1.le V) =
      (R.rule hA j).restoration (R.microDepth j) (fromAngles (R.spacing (j+1) • v)) w) :
    R.represents j V (R.successor hA j v w) := by
  have hl := (R.stride j hj).1.le
  have ht := h.replay hg (Cube.side_factor N hl) (Cube.side_factor T hl) V hp he
  rw [represents,successor,smul_smul,spacing,inv_mul_cancel₀ (R.side_pos _).ne',one_smul]
  exact toLevel_represents hl ht

theorem step_expansion (hj : j < R.J) (h : (R.rule hA j).AdjustedControl s C μ)
    (hp : ‖R.incoming j v w‖ < s) {r : ℝ} (hr : 0 ≤ r)
    (hz : Box.Fits (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) r)
    (ρ : ℝ) (z : R.Axes j → ℝ) (q : R.Pair j) :
    let p := R.incoming j v w
    ‖R.successor hA j v w - (R.propagate S j (j+1) v + R.fresh hA ρ j z) -
      R.response hA j q q‖ ≤
      R.side j * (C * (exp (-μ*r) + ‖p‖^3) + C * ‖w - R.normalScale ρ j z‖ +
        C * ‖p-q‖ * (‖p‖+‖q‖)) := by
  intro p
  let Q := R.rule hA j
  let m := R.microDepth j
  let y := R.normalScale ρ j z
  have H := h.perturbed hA (charts_adequate A hA _) hp hr hz m y q
  have ht := (insertStep_le (R := R) (j := j) _).trans H
  rw [map_sub,map_sub,map_add] at ht
  rw [successor,← propagate_step S hj,response_self]
  change ‖R.side j • R.insertStep j (Q.adjusted m p) -
    (R.side j • R.insertStep j (angularField (2^m) (R.Delta j) S.c p.1) +
      R.side j • R.insertStep j (Q.noiseFirst _ _ m y)) -
        R.side j • R.insertStep j (Q.adjustedQuadratic m q)‖ ≤ _
  rw [← smul_add,← smul_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (R.side_pos _)]
  exact mul_le_mul_of_nonneg_left ht (R.side_pos _).le

end KS.Tile.Route
