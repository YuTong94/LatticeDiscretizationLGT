import KSRefinement.HeatKernelDecay

/-!
# Averaging bounds at every spatial and time derivative order
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}

open Reconstruction.Averaging

theorem timeWord_inv (b : ℕ) (l : List (Vertex N)) (u : ℝ) :
    invariant (timeWord b l u) := by
  intro x
  have h : invariant (laplace N) := move_laplace
  exact ((h x).pow_right b).mul_right (((word_inv l).mul (heat_inv _ u)) x)

theorem MixedBound.kernel (h : MixedBound F U C) (hi : invariant F)
    (hu : 0 < U) (hc : 0 ≤ C) : Kernel (matrix F) (mesh N) U C := by
  have hle (x y : Vertex N) :
      |matrix F x y| ≤ |matrix F x y| * exp (separation x y / (2*U)) :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr
      (div_nonneg (separation_nonneg _ _) (by positivity)))
  refine ⟨mesh_pos _,hu,hc,fun x => ?_,fun y => ?_,fun x y => ?_⟩
  · exact (sum_le_sum fun y _ => hle x y).trans (h.row x)
  · exact (sum_le_sum fun x _ => hle x y).trans (h.row.column hi y)
  exact (h.point x y).trans (mul_le_of_le_one_right (by positivity)
    (profile_le_one (by norm_num) hu x y))

theorem iterated_kernel {l : List (Vertex N)} (hl : Steps l) (hu : 0 ≤ u)
    (ht : u ≤ 1) (b : ℕ) :
    Kernel (matrix (iteratedDeriv b (evolve l) u)) (mesh N) (length N u)
      (mixedCost l.length b / length N u ^ (l.length + 2*b)) := by
  have h := length_pos N hu
  rw [iterated_timeWord]
  exact (timeWord_mixed hl hu ht b).kernel (timeWord_inv b l u) h
    (div_nonneg (mixedCost_pos ..).le (pow_pos h _).le)

end KS.SpatialHeat
