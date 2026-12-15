import KSRefinement.LevelConnection

/-!
# Interpolation between any two recorded physical levels

The microscopic level stays fixed. All norm bounds are independent
of the number and locations of intermediate levels.
-/
noncomputable section
namespace KS.Reconstruction
open Flat Axial KS.Grid Trial Cover Real Tile Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P n i l j k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {S : Block.Schedule} {A : Block.Interaction S}

def interpolate (S : Block.Schedule) (N T n i l : ℕ) [NeZero N] [NeZero T] :
    Connection N T l →L[ℝ] Connection N T i :=
  LinearMap.toContinuousLinearMap (Stencil.Rows.linear
    (F := fun v : Connection N T l => fun e : Target (N*2^i) (T*2^i) =>
      physicalChannel (2^(n-i)) (2^(i-l)) S.c v e.2 (site e.1.1,e.1.2))
    (fun e => physical_form S.short.1 (by positivity) (by positivity) _ _))

theorem interpolate_apply (S : Block.Schedule) (n i : ℕ)
    (v : Connection N T l) (e : Target (N*2^i) (T*2^i)) :
    interpolate S N T n i l v e =
      physicalChannel (2^(n-i)) (2^(i-l)) S.c v e.2 (site e.1.1,e.1.2) := rfl

theorem interpolate_cover (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    (v : Connection N T l) (d : Fin 3) :
    liftGrid (channel (interpolate S N T n i l v) d) =
      Block.prolong (2^(n-i)) (2^(i-l)) S.c (liftGrid (channel v d)) := by
  have hp := Block.prolong_period S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    (by positivity : 0 < (2:ℕ)^(i-l)) (lift_periodic (channel v d))
  rw [Cube.side_factor N hl,Cube.side_factor T hl] at hp
  exact lift_read hp

theorem interpolate_self (S : Block.Schedule) (n : ℕ) (v : Connection N T i) :
    interpolate S N T n i i v = v := by
  apply color_cover_ext
  intro d
  rw [interpolate_cover S n le_rfl,Nat.sub_self,pow_zero]
  exact Block.prolong_one S.short.1 (by positivity) (lift_periodic _).bounded

theorem interpolate_comp (S : Block.Schedule) (hl : l ≤ j) (hj : j ≤ i) (hi : i ≤ n)
    (v : Connection N T l) :
    interpolate S N T n i j (interpolate S N T n j l v) = interpolate S N T n i l v := by
  apply color_cover_ext
  intro d
  rw [interpolate_cover S n hj,interpolate_cover S n hl,interpolate_cover S n (hl.trans hj)]
  have he : 2^(n-j) = (2:ℕ)^(n-i) * 2^(i-j) := by rw [← pow_add]; congr 1; omega
  have hf : 2^(i-l) = (2:ℕ)^(i-j) * 2^(j-l) := by rw [← pow_add]; congr 1; omega
  rw [he,hf]
  exact Block.prolong_comp S.short.1 (by positivity) (by positivity) (by positivity)
    (lift_periodic _)

def interpCost (S : Block.Schedule) := Block.growthCost 0 S.c

theorem interpCost_nonneg (S : Block.Schedule) : 0 ≤ interpCost S :=
  Block.growthCost_nonneg S.short.1 _

theorem interpolate_le (S : Block.Schedule) (n i : ℕ) (v : Connection N T l) :
    ‖interpolate S N T n i l v‖ ≤ interpCost S * ‖v‖ := by
  have h : ControlledAt 0 ‖v‖ (position (0 : Point (N*2^l) (T*2^l))) v := by
    intro j
    rw [zero_mul,exp_zero,mul_one,← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (interpCost_nonneg S) (norm_nonneg _))).mpr
    fun e => ?_
  rw [interpolate_apply,Real.norm_eq_abs]
  have hh := (physical_test S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    (by positivity : 0 < (2:ℕ)^(i-l)) le_rfl (Slab.decayRate_pos S.short.1)
    (norm_nonneg _) h e.2 (site e.1.1,e.1.2)).1
  rwa [zero_mul,exp_zero,mul_one] at hh

theorem interpolate_angular (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    (v : Connection N T l) :
    interpolate S N T n i l v =
      ((2:ℝ)^(i-l)) • toLevel N T i l (angularField (2^(n-i)) (i-l) S.c v) := by
  apply color_cover_ext
  intro d
  rw [interpolate_cover S n hl]
  let u := angularField (2^(n-i)) (i-l) S.c v
  have he := regrid_read (Cube.side_factor N hl) (Cube.side_factor T hl) u d
  have hp := lift_periodic (channel v d)
  have hh := Block.angular_periodic S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    (by positivity : 0 < (2:ℕ)^(i-l)) hp.bounded hp
  have ht : liftGrid (channel (toLevel N T i l u) d) = _ := he.trans (lift_read hh)
  change _ = ((2:ℝ)^(i-l)) • liftGrid (channel (toLevel N T i l u) d)
  rw [ht,Block.prolong,Nat.cast_pow,Nat.cast_ofNat]

end KS.Reconstruction
