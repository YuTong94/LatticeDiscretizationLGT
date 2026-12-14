import KSRefinement.BlockDerivative

/-!
# Uniform localization at intermediate scales

A single shift of at most six coarse cells in the exponent suffices
for the whole induced kernel. There is no product of the constants
from the intermediate meshes.
-/

noncomputable section
namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge cell size step)
open Slab (decayRate decayRate_pos)

variable {M N : ℕ} {c : ℝ} {y : Site}

def shiftCost (c : ℝ) := exp (6*decayRate c)
def kernelCost (c : ℝ) := Slab.kernelCost c * shiftCost c
def gradientCost (c : ℝ) := Slab.gradientCost c * shiftCost c
def holderCost (c : ℝ) := Slab.holderCost c * shiftCost c

theorem kernelCost_pos (hc : 0 < c) : 0 < kernelCost c :=
  mul_pos (Slab.kernelCost_pos hc) (exp_pos _)

theorem gradientCost_pos (hc : 0 < c) : 0 < gradientCost c :=
  mul_pos (Slab.gradientCost_pos hc) (exp_pos _)

theorem holderCost_pos (hc : 0 < c) : 0 < holderCost c :=
  mul_pos (Slab.holderCost_pos hc) (exp_pos _)

theorem field_bound (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a b : Edge) :
    |induced M N c a b| ≤ kernelCost c * exp (-decayRate c * size (b.1 - cell N a.1)) := by
  rw [← Real.norm_eq_abs,kernelCost,mul_assoc]
  apply block_norm hM
  intro s
  have hl := location hM hN a a.2 s (Nat.zero_le _)
  rw [walk_zero] at hl
  rw [Real.norm_eq_abs]
  exact (Slab.kernel_bound hc (mul_pos hM hN) (sample a s).1 (sample a s).2 b).trans
    (mul_le_mul_of_nonneg_left (move_decay (decayRate_pos hc) hl b.1) (Slab.kernelCost_pos hc).le)

theorem derivative_bound (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (a : Edge)
    (j : Dir) (b : Edge) :
    |derivative M N c a j b| ≤ gradientCost c * exp (-decayRate c * size (b.1 - cell N a.1)) := by
  rw [derivative_eq hM,gradientCost,mul_assoc]
  apply pathMean_bound hM
  intro s k
  exact (Slab.gradient_bound hc (mul_pos hM hN) (along a j s k).1 a.2 j b).trans
    (mul_le_mul_of_nonneg_left (move_decay (decayRate_pos hc)
      (location hM hN a j s k.isLt.le) b.1) (Slab.gradientCost_pos hc).le)

theorem holder (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (x : Site) (hy : size y ≤ N)
    (i j : Dir) (b : Edge) :
    |derivative M N c (x+y,i) j b - derivative M N c (x,i) j b| ≤
      holderCost c * √(Strip.distance N y) * exp (-decayRate c * size (b.1 - cell N x)) := by
  rw [derivative_eq hM,derivative_eq hM,pathMean_sub]
  apply pathMean_bound hM
  intro s k
  have hs := (size_smul M y).trans (Nat.mul_le_mul_left _ hy)
  rw [along_move]
  refine (Slab.holder hc (mul_pos hM hN) (along (x,i) j s k).1 hs i j b).trans ?_
  rw [holderCost,mul_right_comm (Slab.holderCost c) (shiftCost c),
    mul_assoc _ (shiftCost c)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (distance_smul hM N y))
    (Slab.holderCost_pos hc).le)
    (move_decay (decayRate_pos hc) (location hM hN (x,i) j s k.isLt.le) b.1)
    (exp_pos _).le (mul_nonneg (Slab.holderCost_pos hc).le (sqrt_nonneg _))

theorem differences (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) :
    Cover.Differences (decayRate c) (gradientCost c) N (angles M N c) := by
  intro x i j b
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : angles M N c (step x i,j) b - angles M N c (x,j) b =
      derivative M N c (x,j) i b / N^2 := by
    simp only [angles,derivative]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < (N:ℝ)^2),Real.rpow_neg hn.le,
    Real.rpow_two,div_eq_mul_inv,mul_right_comm (gradientCost c)]
  exact mul_le_mul_of_nonneg_right (derivative_bound hc hM hN (x,j) i b) (by positivity)

theorem bounded (hc : 0 < c) (hM : 0 < M) (hN : 0 < N) (b : Edge) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a, |angles M N c a b| ≤ B := by
  refine ⟨kernelCost c / N,div_nonneg (kernelCost_pos hc).le (Nat.cast_nonneg _),fun a => ?_⟩
  rw [angles,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (field_bound hc hM hN a b).trans
  exact mul_le_of_le_one_right (kernelCost_pos hc).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decayRate_pos hc).le)
      (Nat.cast_nonneg _)))

end KS.Block
