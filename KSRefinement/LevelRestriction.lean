import KSRefinement.LevelLipschitz

/-!
# The aligned value of an interpolant and its block average
-/
noncomputable section
namespace KS.Reconstruction
open Flat Axial KS.Grid Trial Cover Real Tile Tile.ShellChart Wilson
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P n i l j k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {S : Block.Schedule} {A : Block.Interaction S} {D : ℝ}

omit [NeZero N] [NeZero T] [NeZero P] in
theorem project_aligned (N T P m : ℕ) (z : Vertex M) :
    project N T (m • site ((0,z) : Point M P)) =
      (0,SpatialHeat.aligned N m z) := by
  simp [project,site,point,Pi.smul_apply,nsmul_eq_mul,SpatialHeat.aligned]

omit [NeZero T] in
theorem aligned_error {m : ℕ} (hm : 0 < m) {v : Target N T → ℝ} {w : Target M P → ℝ}
    {d : Fin 3} (hv : Block.StepBound (liftGrid (channel v d)) D)
    (hb : Block.block m (liftGrid (channel v d)) = liftGrid (channel w d)) (a : Fin 2) :
    ‖SpatialHeat.restrict M N m (spatial v a d) - spatial w a d‖ ≤ 7*(m*D) := by
  refine (pi_norm_le_iff_of_nonneg (by have := hv.nonneg; positivity)).mpr fun z => ?_
  have hh := hv.average hm (site ((0,z) : Point M P),a.succ)
  rw [hb] at hh
  simp only [liftGrid,project_site,project_aligned] at hh
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_sub_comm]
  exact hh

theorem retained_average (S : Block.Schedule) (hj : l ≤ j) (hi : j ≤ i) (hn : i ≤ n)
    (v : Connection N T l) (d : Fin 3) :
    Block.block (2^(i-j)) (liftGrid (channel (interpolate S N T n i l v) d)) =
      liftGrid (channel (interpolate S N T n j l v) d) := by
  have he := interpolate_block S n hi (interpolate S N T n j l v) d
  rwa [interpolate_comp S hj hi hn] at he

theorem retained_initial (S : Block.Schedule) (hj : l ≤ j) (hi : j ≤ i) (hn : i ≤ n)
    (v : Connection N T l) (a : Fin 2) (d : Fin 3) :
    ‖SpatialHeat.restrict (N*2^j) (N*2^i) (2^(i-j))
        (spatial (interpolate S N T n i l v) a d) -
      spatial (interpolate S N T n j l v) a d‖ ≤
        7*((2:ℝ)^(i-j)*variationRate S i l v) := by
  have he := aligned_error (by positivity : 0 < (2:ℕ)^(i-j))
    (interpolate_steps S n (hj.trans hi) v d) (retained_average S hj hi hn v d) a
  rwa [Nat.cast_pow,Nat.cast_ofNat] at he

omit [NeZero T] in
theorem level_ratio (hi : j ≤ i) (N : ℕ) [NeZero N] :
    (2:ℝ)^(i-j) = (↑(N*2^i:ℕ):ℝ)*SpatialHeat.mesh (N*2^j) := by
  have he := Cube.side_factor N hi
  rw [SpatialHeat.mesh,← div_eq_mul_inv,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne _)),
    mul_comm,← he]
  push_cast
  rfl

theorem level_gradient_cost (S : Block.Schedule) (hi : l ≤ i) (v : Connection N T l) :
    (↑(N*2^i:ℕ):ℝ)*variationRate S i l v = (↑(N*2^l:ℕ):ℝ)*(interpCost S*‖v‖) := by
  rw [variationRate,← Cube.side_factor N hi,Nat.cast_mul _ ((2:ℕ)^(i-l)),
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc,mul_div_cancel₀ _ (by positivity)]

def retainedCost (S : Block.Schedule) := (SpatialHeat.comparisonCost+7)*interpCost S

theorem retainedCost_nonneg (S : Block.Schedule) : 0 ≤ retainedCost S :=
  mul_nonneg (add_nonneg SpatialHeat.comparisonCost_pos.le (by norm_num)) (interpCost_nonneg _)

theorem retained_compare (S : Block.Schedule) (hj : l ≤ j) (hi : j ≤ i) (hn : i ≤ n)
    (v : Connection N T l) (a : Fin 2) (d : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖SpatialHeat.restrict (N*2^j) (N*2^i) (2^(i-j))
        (SpatialHeat.heat (N*2^i) t (spatial (interpolate S N T n i l v) a d)) -
      SpatialHeat.heat (N*2^j) t (spatial (interpolate S N T n j l v) a d)‖ ≤
        retainedCost S * ‖v‖ * (↑(N*2^l:ℕ):ℝ) * SpatialHeat.mesh (N*2^j) := by
  have hg := spatial_gradient (interpolate_steps S n (hj.trans hi) v d) a
  refine (hg.compare_near (Cube.side_factor N hi).symm ht _).trans ?_
  refine (add_le_add le_rfl (retained_initial S hj hi hn v a d)).trans_eq ?_
  rw [level_ratio hi N,mul_right_comm (↑(N*2^i:ℕ):ℝ),level_gradient_cost S (hj.trans hi)]
  unfold retainedCost
  ring

end KS.Reconstruction
