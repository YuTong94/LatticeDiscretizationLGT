import KSRefinement.BlockSampling
import KSRefinement.HeatComparison

/-!
# Gradients of the interpolation on the covering lattice

The derivative estimate for the prolongation has scale equal to
the inverse of the ratio of the final grid to the retained grid.
-/
noncomputable section
namespace KS.Reconstruction
open Flat Axial KS.Grid Trial Cover Real Tile Tile.ShellChart Wilson
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P n i l j k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {S : Block.Schedule} {A : Block.Interaction S} {D : ℝ}

def spatial (v : Target N T → ℝ) (a : Fin 2) (c : Fin 3) : SpatialHeat.Field N :=
  fun z => v (((0,z),a.succ),c)

def variationRate (S : Block.Schedule) (i l : ℕ) (v : Connection N T l) :=
  interpCost S * ‖v‖ / (2:ℝ)^(i-l)

theorem interpolate_steps (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    (v : Connection N T l) (d : Fin 3) :
    Block.StepBound (liftGrid (channel (interpolate S N T n i l v) d)) (variationRate S i l v) := by
  have h : ControlledAt 0 ‖v‖ (position (0 : Point (N*2^l) (T*2^l))) v := by
    intro j
    rw [zero_mul,exp_zero,mul_one,← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  rw [interpolate_cover S n hl]
  intro a t
  have hh := (physical_test S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    (by positivity : 0 < (2:ℕ)^(i-l)) le_rfl (Slab.decayRate_pos S.short.1)
    (norm_nonneg _) h d a).2 t
  rw [zero_mul,exp_zero,mul_one,Slab.derivative,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    Nat.cast_pow,Nat.cast_ofNat,mul_comm] at hh
  rw [variationRate,le_div_iff₀ (by positivity)]
  exact hh

theorem interpolate_block (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    (v : Connection N T l) (d : Fin 3) :
    Block.block (2^(i-l)) (liftGrid (channel (interpolate S N T n i l v) d)) =
      liftGrid (channel v d) := by
  rw [interpolate_cover S n hl]
  exact Block.block_prolong S.short.1 (by positivity) (by positivity)
    (lift_periodic _).bounded

omit [NeZero N] [NeZero T] in
theorem spatial_shift (N T : ℕ) (z : Vertex N) (a : Fin 2) :
    (0,z) + Grid.direction N T a.succ = (0,z + axis a) := by
  fin_cases a <;> simp [Grid.direction,axis]

theorem spatial_forward {v : Target N T → ℝ} {d : Fin 3}
    (hv : Block.StepBound (liftGrid (channel v d)) D) (a p : Fin 2) (z : Vertex N) :
    |spatial v a d (z+axis p) - spatial v a d z| ≤ D := by
  have he := hv (site ((0,z) : Point N T),a.succ) p.succ
  simp only [liftGrid,project_step,project_site,spatial_shift] at he
  exact he

theorem spatial_gradient {v : Target N T → ℝ} {d : Fin 3}
    (hv : Block.StepBound (liftGrid (channel v d)) D) (a : Fin 2) :
    SpatialHeat.Gradient (spatial v a d) (N*D) := by
  rintro y ⟨p,hp⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hv.nonneg)).mpr
  intro z
  rw [Real.norm_eq_abs,SpatialHeat.diff_apply,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rcases hp with rfl|rfl
  · exact spatial_forward hv a p z
  have hh := spatial_forward hv a p (z + -axis p)
  rwa [add_assoc,neg_add_cancel,add_zero,abs_sub_comm] at hh

end KS.Reconstruction
