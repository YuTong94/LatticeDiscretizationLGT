import KSRefinement.SpatialLargerScale
import KSRefinement.SpatialQuadratic

/-!
# Spatial localization of the inputs of the second chart derivative

There are two inputs but only one has to carry a decay estimate.
Either position may do so. The same point can then be used to
estimate both orders in a Wick contraction.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open SpatialHeat Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {r p C D : ℝ} {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}


variable {X Y : ChartData N T k} {z : Vertex N}

def inputWeight (z : Vertex N) (r p : ℝ) (i : InputAxis N T k) :=
  exp (r * separation (foot (inputPos N T k i)) z / p)

def InputProfile (X : ChartData N T k) (z : Vertex N) (r p C : ℝ) :=
  ∀ i, |readInput X i| * inputWeight z r p i ≤ C

def PairProfile (X Y : ChartData N T k) (z : Vertex N) (r p C : ℝ) :=
  ∀ i j, |readInput X i| * |readInput Y j| *
    min (inputWeight z r p i) (inputWeight z r p j) ≤ C

omit [NeZero N] [NeZero T] in
theorem PairProfile.flip (h : PairProfile X Y z r p C) : PairProfile Y X z r p C := by
  intro i j
  rw [mul_comm |readInput Y i|,min_comm]
  exact h j i

omit [NeZero N] [NeZero T] in
theorem PairProfile.zero (Y : ChartData N T k) (z : Vertex N) (hC : 0 ≤ C) :
    PairProfile 0 Y z r p C := by
  rintro (i|i) j
  all_goals
    change |(0:ℝ)| * _ * _ ≤ C
    simpa only [abs_zero,zero_mul] using hC

theorem InputProfile.pair (h : InputProfile X z r p C) (hY : ‖Y‖ ≤ D) :
    PairProfile X Y z r p (C*D) := by
  intro i j
  rw [mul_right_comm]
  have h₁ : 0 ≤ |readInput X i| * inputWeight z r p i :=
    mul_nonneg (abs_nonneg _) (exp_pos _).le
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (min_le_left ..) (abs_nonneg _)).trans (h i))
    ((input_abs Y j).trans hY) (abs_nonneg _) (h₁.trans (h i))

omit [NeZero T] in
theorem weight_prolong {w : Vertex (N*2^k)} (hw : parent N (2^k) w = z)
    (hr : 0 < r) (hp : 0 < p) (hd : r * mesh N ≤ d.rate * p)
    (e : Output N T k) (i : InputAxis N T k) :
    exp (r * separation e.1.1.2 w / p) ≤
      inputWeight z r p i * (exp (2*d.rate) * axisWeight d.rate (outPos N T k e.1) i) := by
  let a := outPos N T k e.1
  let b := inputPos N T k i
  have ha : foot a = parent N (2^k) e.1.1.2 := foot_parent N T _ _
  have he := separation_parent (N := N) (s := 2^k) rfl (by positivity) e.1.1.2 w
  rw [hw,← ha] at he
  have hk : separation e.1.1.2 w ≤
      mesh N * (dist a b + 2) + separation (foot b) z := by
    have hu := (separation_triangle (foot a) (foot b) z).trans
      (add_le_add (mul_le_mul_of_nonneg_left (cells_foot _ _) (mesh_pos _).le) le_rfl)
    linarith only [he,hu]
  rw [inputWeight,axisWeight,← exp_add,← exp_add,exp_le_exp]
  change r * separation e.1.1.2 w / p ≤ r * separation (foot b) z / p +
    (2*d.rate + d.rate * dist a b)
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_left hk hr.le
  have h₂ := mul_le_mul_of_nonneg_right hd (add_nonneg
    (dist_nonneg (x := a) (y := b)) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [h₁,h₂]

end KS.Reconstruction.Spatial
