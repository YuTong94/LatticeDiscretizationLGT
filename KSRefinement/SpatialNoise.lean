import KSRefinement.SpatialPropagation
import KSRefinement.AdjustedRows

/-!
# Spatial mass of the linear draw and the two-input chart data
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

def chartCost (d : KernelCost) := d.size * kernelCost d.rate

theorem chartCost_nonneg (d : KernelCost) : 0 ≤ chartCost d :=
  mul_nonneg d.nonneg (kernelCost_nonneg _)

omit [NeZero T] in
theorem Spread.inputs {w : Source N T k → ℝ}
    (h : Spread (coarsePos N T) v C) (g : Spread (finePos N T k) w D) :
    Spread (inputPos N T k) (readInput (v,w)) (C+D) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,he'⟩ := g
  refine ⟨_,hf.add hg,?_⟩
  rintro (i|i)
  · exact le_add_of_le_of_nonneg (he i) (hg.nonneg _)
  exact le_add_of_nonneg_of_le (hf.nonneg _) (he' i)

theorem Spread.noise {w : Source N T k → ℝ}
    (h : Spread (finePos N T k) w C) (hQ : Q.AdjustedRows d) (m : ℕ) :
    Spread (coarsePos (N*2^k) (T*2^k)) (Q.noiseFirst N T m w) (chartCost d * C) := by
  obtain ⟨f,hf,he⟩ := h
  rw [chartCost,mul_assoc]
  refine spread_output hf d.pos rfl (by positivity) d.nonneg ?_
  intro e
  let z := outPos N T k e.1
  have hz : foot z = parent N (2^k) e.1.1.2 := foot_parent N T _ _
  rw [Q.noiseFirst_sum,← hz,mul_comm d.size]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hQ.noise m e) (average_nonneg hf d.rate (foot z)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((he j).trans (hf.point d.pos.le z _)) (abs_nonneg _)

theorem input_abs (p : ChartData N T k) (i : InputAxis N T k) :
    |readInput p i| ≤ ‖p‖ := by
  rw [Prod.norm_def]
  cases i with
  | inl i => exact (norm_le_pi_norm p.1 i).trans (le_max_left ..)
  | inr i => exact (norm_le_pi_norm p.2 i).trans (le_max_right ..)

end KS.Reconstruction.Spatial
