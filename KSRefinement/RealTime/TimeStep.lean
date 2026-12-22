import KSRefinement.LevelRestriction

/-!
# The time direction of the retained reconstruction

Read two spatial slices in a single space-time representative. The variation
on a walk of at most one coarse cell uses the full three-dimensional first
difference estimate, before spatial heat evolution.
-/
noncomputable section
namespace KS.Reconstruction
open Flat Axial KS.Grid Trial Cover Real Tile Tile.ShellChart Wilson
open scoped Classical
set_option synthInstance.maxSize 4096

variable {N T n i j l s : ℕ} [NeZero N] [NeZero T]

def atTime (s : ℕ) (v : Target N T → ℝ) (a : Fin 2) (d : Fin 3) : SpatialHeat.Field N :=
  fun z => v (((s,z),a.succ),d)

theorem time_walk {v : Target N T → ℝ} {d : Fin 3} {D : ℝ} {r : ℕ}
    (hv : Block.StepBound (liftGrid (channel v d)) D) (hs : s ≤ r) (a : Fin 2) :
    ‖atTime s v a d - spatial v a d‖ ≤ r*D := by
  have hn := hv.nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro z
  have he := hv.along (site ((0,z) : Point N T)) 0 a.succ hs
  have hproj : project N T (Block.walk (site ((0,z) : Point N T)) 0 s) = ((s:ZMod T),z) := by
    rw [Block.walk,project_add,project_site]
    simp [project]
  simp only [liftGrid,hproj,project_site] at he
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact he

/-- Smoothing preserves the time comparison. The factor involving the
retained level is its inverse mesh times the norm of the retained field. -/
theorem retained_time (S : Block.Schedule) (n : ℕ) (hj : l ≤ j) (hi : j ≤ i)
    (hs : s ≤ 2^(i-j)) (v : Connection N T l) (a : Fin 2) (d : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖SpatialHeat.heat (N*2^i) t (atTime s (interpolate S N T n i l v) a d) -
      SpatialHeat.heat (N*2^i) t (spatial (interpolate S N T n i l v) a d)‖ ≤
        retainedCost S * ‖v‖ * (↑(N*2^l:ℕ):ℝ) * SpatialHeat.mesh (N*2^j) := by
  have hv := interpolate_steps S n (hj.trans hi) v d
  have he := time_walk hv hs a
  rw [← map_sub]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (SpatialHeat.heat_contract _ ht))).trans (he.trans ?_)
  rw [Nat.cast_pow,Nat.cast_ofNat,level_ratio hi N,
    mul_right_comm (↑(N*2^i:ℕ):ℝ),level_gradient_cost S (hj.trans hi),
    mul_comm (↑(N*2^l:ℕ):ℝ),retainedCost,mul_assoc (SpatialHeat.comparisonCost+7)]
  have hu : 1 ≤ SpatialHeat.comparisonCost+7 := by linarith [SpatialHeat.comparisonCost_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
    (mul_nonneg (interpCost_nonneg _) (norm_nonneg _)) hu) (Nat.cast_nonneg _))
    (SpatialHeat.mesh_pos _).le

end KS.Reconstruction
