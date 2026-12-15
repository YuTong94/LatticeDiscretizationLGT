import KSRefinement.SpatialLocalized
import KSRefinement.SpatialCovariance

/-!
# Decay of the pair of rows at separated spatial vertices

Every input column is localized near one common center for all outputs.
One of the two outputs is at least half the separation from that center.
After estimating that factor, the other is summed in absolute value.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open SpatialHeat Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {r p C D : ℝ} {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}

omit [NeZero N] [NeZero T] in
theorem Localized.point {z : Vertex N} (hr : 0 < r) (hp : 0 < p) (hC : 0 ≤ C)
    (h : ∀ e, |v e| * exp (r * SpatialHeat.separation (foot (coarsePos N T e)) z / p) ≤ C)
    (x y : Target N T)
    (hx : SpatialHeat.separation (foot (coarsePos N T x)) (foot (coarsePos N T y)) ≤
        2 * SpatialHeat.separation (foot (coarsePos N T x)) z) :
    |v x| ≤ C * SpatialHeat.profile (r/2) p
      (foot (coarsePos N T x)) (foot (coarsePos N T y)) := by
  have he := (le_div_iff₀ (exp_pos _)).mpr (h x)
  rw [div_eq_mul_inv,← exp_neg,← neg_div] at he
  refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (div_le_div_of_nonneg_right ?_ hp.le)) hC)
  linarith only [mul_le_mul_of_nonneg_left hx hr.le]

omit [NeZero T] in
theorem Localized.product (hv : Localized v r p C) (hr : 0 < r) (hp : 0 < p)
    (hC : 0 ≤ C) (x y : Target N T) :
    |v x| * |v y| ≤ C * SpatialHeat.profile (r/2) p
      (foot (coarsePos N T x)) (foot (coarsePos N T y)) * (|v x| + |v y|) := by
  obtain ⟨z,h⟩ := hv
  have ht := SpatialHeat.separation_triangle (foot (coarsePos N T x)) z (foot (coarsePos N T y))
  rw [SpatialHeat.separation_comm z] at ht
  rcases le_total (SpatialHeat.separation (foot (coarsePos N T x)) z)
    (SpatialHeat.separation (foot (coarsePos N T y)) z) with he|he
  · rw [mul_comm |v x|,profile_comm]
    exact mul_le_mul (Localized.point hr hp hC h y x (by rw [SpatialHeat.separation_comm]; linarith))
      (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (mul_nonneg hC (exp_pos _).le)
  exact mul_le_mul (Localized.point hr hp hC h x y (by linarith))
    (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) (mul_nonneg hC (exp_pos _).le)

omit [NeZero T] in
theorem localized_pair {I : Type} [Fintype I] {F : I → Target N T → ℝ}
    (h : ∀ i, Localized (F i) r p C)
    (hr : 0 < r) (hp : 0 < p) (hC : 0 ≤ C) (hw : ∀ e, ∑ i, |F i e| ≤ D)
    (x y : Target N T) :
    |∑ i, F i x * F i y| ≤ 2*C*D * SpatialHeat.profile (r/2) p
      (foot (coarsePos N T x)) (foot (coarsePos N T y)) := by
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (fun i _ => (abs_mul _ _).trans_le ((h i).product hr hp hC x y))).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hw x) (hw y))
    (mul_nonneg hC (by unfold SpatialHeat.profile; positivity))).trans_eq ?_
  ring

end KS.Reconstruction.Spatial
