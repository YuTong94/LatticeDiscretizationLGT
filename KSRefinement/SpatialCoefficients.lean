import KSRefinement.MaximalConstants

/-!
# A common heat kernel constant through fifth order
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Reconstruction.Averaging Finset

def fiveCost := ∑ d ∈ range 6, kernelCost d

theorem kernelCost_le {d : ℕ} (hd : d ≤ 5) : kernelCost d ≤ fiveCost :=
  single_le_sum (f := kernelCost) (fun _ _ => (kernelCost_pos _).le)
    (mem_range.mpr (show d < 6 by omega))

theorem fiveCost_pos : 0 < fiveCost :=
  (kernelCost_pos 0).trans_le (kernelCost_le (by decide))

theorem uniform_kernel {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 5)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Kernel (matrix (evolve l u)) (mesh N) (length N u)
      (fiveCost / length N u ^ l.length) := by
  have h := heat_kernel hl hu hu'
  have hp := h.scale
  have hc := div_le_div_of_nonneg_right (kernelCost_le hd)
    (pow_nonneg hp.le l.length)
  exact ⟨h.mesh,h.scale,h.cost.trans hc,fun x => (h.row x).trans hc,
    fun y => (h.column y).trans hc,
    fun x y => (h.entry x y).trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩

end KS.SpatialHeat
