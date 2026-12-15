import KSRefinement.SliceTransfer

/-!
# A ball in the sharp retained set

Only the value of the fine curvature at the constrained minimum needs a
margin. The direct comparison bound below gives one when the output
tolerance is sufficiently small relative to the input tolerance.
-/
noncomputable section
namespace KS.Flat
open Cube Wilson Grid Torus Axial Decay Metric Set
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {b c δ ε ω ℓ : ℝ}
  {R : Radii k} {d : MorseParameters} {B : Bond N T → SU2}
  {x y : Source N T k → ℝ} {f : (Source N T k → ℝ) → ℝ}

/-- The required margin concerns the actual plaquettes of the minimizing field. -/
def CentralMargin (k : ℕ) (B : Bond N T → SU2) (d : MorseParameters)
    (x : Source N T k → ℝ) (ε : ℝ) :=
  Axial.Regular (ε/2) (background N T k (coarseField B) (hardSolve N T k (coarseField B) d.r x))

namespace SliceBounds
variable (h : SliceBounds R d δ ε ω ℓ) (hc : 2*c ≤ δ^2) (hB : B ∈ retainedOutput N T c)
  (hv : d.Valid N T k (coarseField B) δ f x)
include hc hB hv

theorem coarse_margin (hδ : 0 < δ)
    (ha : 12*(2*d.C*(d.L+originCost k)*δ)+δ ≤ ε/2) : CentralMargin k B d x ε :=
  (background_regular (B := coarseField B) (belongs hδ hc hB) hδ.le
    (hv.1.free_size d.bound.le)).weaken ha

include h

theorem close_regular (hx : CentralMargin k B d x ε) (hy : ‖y-x‖ ≤ ℓ) :
    Axial.Regular (3*ε/4)
      (background N T k (coarseField B) (hardSolve N T k (coarseField B) d.r y)) := by
  have ht : ‖x-x‖ ≤ ℓ := by simpa using h.radius.le
  apply (background_change ((h.close_size hv ht).trans_le (min_le_right ..))
    ((h.close_size hv hy).trans_le (min_le_right ..)) hx).weaken
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.close_change hc hB hv hy) linkRate_pos.le)
    (by norm_num : (0:ℝ) ≤ 4)
  linarith [h.perturbation]

theorem inner (hb : 2*b = ε^2) (hx : CentralMargin k B d x ε) :
    ball x ℓ ⊆ R.region B b ω := by
  intro y hy
  rw [mem_ball,dist_eq_norm] at hy
  refine ⟨(R.selected_iff (h.output hc) hB).mpr ?_,h.normal_bound hc hB hv hy.le⟩
  dsimp only
  rw [h.close_transfer hc hB hv hy.le]
  have hh := nearby hv (hy.le.trans h.range)
  refine ⟨(h.close_size hv hy.le).trans_le (min_le_left ..),hh.exact,hh.kernel,?_⟩
  change freeField k (linksAt (freeReference k B) _) ∈ Tile.good b
  rw [planted_field]
  exact strict_of_regular (h.close_regular hc hB hv hx hy.le) (by nlinarith [sq_pos_of_pos h.fine])

end SliceBounds
end KS.Flat
