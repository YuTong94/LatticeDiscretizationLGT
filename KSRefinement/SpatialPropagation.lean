import KSRefinement.SpatialSpread
import KSRefinement.AveragingProduct

/-!
# Spatial column bounds under exact interpolation

The original weighted estimate on the cover holds for every ratio.
Only one average of the spatial envelope is needed over a whole
string of intermediate grids.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}
variable {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}

def rate (S : Block.Schedule) := Slab.decayRate S.c / 2
def propagationCost (S : Block.Schedule) :=
  Block.growthCost (rate S) S.c * kernelCost (rate S)

theorem rate_pos (S : Block.Schedule) : 0 < rate S :=
  half_pos (Slab.decayRate_pos S.short.1)

theorem propagationCost_nonneg (S : Block.Schedule) : 0 ≤ propagationCost S :=
  mul_nonneg (Block.growthCost_nonneg S.short.1 _) (kernelCost_nonneg _)

theorem Spread.regrid (h : Spread (coarsePos N T) v C) (hn : N = M) (ht : T = P) :
    Spread (coarsePos M P) (regrid N T M P v) C := by
  subst M P
  rw [regrid_self]
  exact h

theorem Spread.interpolate (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    {v : Connection N T l} (h : Spread (coarsePos (N*2^l) (T*2^l)) v C) :
    Spread (coarsePos (N*2^i) (T*2^i)) (interpolate S N T n i l v) (propagationCost S * C) := by
  obtain ⟨f,hf,he⟩ := h
  have hμ := rate_pos S
  have hg : rate S < Slab.decayRate S.c := half_lt_self (Slab.decayRate_pos S.short.1)
  rw [propagationCost,mul_assoc]
  refine spread_output hf hμ (Cube.side_factor N hl).symm (by positivity)
    (Block.growthCost_nonneg S.short.1 _) ?_
  intro e
  let z := parentAt (N*2^l) (T*2^l) (2^(i-l)) (site e.1.1)
  have hh : ControlledAt (rate S) (average (rate S) f (foot z)) z v :=
    fun a => (he a).trans (hf.point hμ.le z _)
  have ht := (physical_test S.short.1 (by positivity : 0 < (2:ℕ)^(n-i))
    (by positivity : 0 < (2:ℕ)^(i-l)) hμ.le hg (average_nonneg hf _ _) hh e.2
      (site e.1.1,e.1.2)).1
  unfold z at ht
  simp only [dist_self,mul_zero,exp_zero,mul_one,foot_parent] at ht
  exact ht

omit [NeZero T] in
theorem Spread.slice {v : Target N T → ℝ} (h : Spread (coarsePos N T) v C)
    (t : ZMod T) (a d : Fin 3) : ∑ x, |v (((t,x),a),d)| ≤ (N:ℝ)^2*C :=
  h.column (fun x => (((t,x),a),d)) (fun _ => rfl)

end KS.Reconstruction.Spatial
