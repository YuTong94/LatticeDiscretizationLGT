import KSRefinement.StripExponent
import KSRefinement.SlabEstimate
import KSRefinement.BlockLocalization

/-!
# Estimate (G3) for the full range of exponents

The decay rate is the same for every γ in (0,1). Only the prefactor
depends on γ. A second conclusion gives the bound after composition
with the averages to any intermediate scale.
-/

noncomputable section
namespace KS.Slab
open Fiber Strip Cover Real

variable {N : ℕ} {c γ : ℝ} {y : Site} {B : Field}

def exponentCost (c γ : ℝ) := 4212 * momentBound c γ

theorem exponentCost_pos (hc : 0 < c) (hγ : γ < 1) :
    0 < exponentCost c γ := mul_pos (by norm_num) (momentBound_pos hc hγ)

theorem holder_exponent (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1)
    (hN : 0 < N) (x : Site) (hy : Cover.size y ≤ N)
    (i j : Dir) (b : Edge) :
    |increment N c (x+y,i) j b - increment N c (x,i) j b| ≤
      exponentCost c γ * (distance N y)^γ * exp (-decayRate c * Cover.size (b.1 - cell N x)) := by
  let F := Strip.slope N c (offset N x + y) i j (axis b.2)
  let G := Strip.slope N c (offset N x) i j (axis b.2)
  have hf : Regular (width c) F := slope_regular hc hN _ _ _ _
  have hg : Regular (width c) G := slope_regular hc hN _ _ _ _
  have hb : ∀ z, tube (width c) z → ‖F z - G z‖ ≤ exponentCost c γ * (distance N y)^γ := by
    intro z hz
    apply (hf.sub hg).bound _ hz
    intro θ hθ u h
    have hh := slope_fractional hc h₀ hγ hN hθ h (offset_bound hN x) hy i j (axis b.2)
    rw [axis_norm,mul_one,mul_right_comm] at hh
    exact hh
  have hh := Brillouin.decay (hf.sub hg) hb (decayRate_pos hc)
    (half_lt_self (width_pos hc)) (-b.1+cell N x)
  rw [Brillouin.coeff_sub hf hg] at hh
  unfold F G at hh
  rw [← increment_translate hc hN _ _ _ _ b,← increment_translate hc hN _ _ _ _ b,
    add_right_comm (offset N x) y,decompose,size_move,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

theorem G3_exponent (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1)
    (hN : 0 < N) (hb : boundedField B) (x : Site) (i j : Dir) :
    |extend N c B (x,i)| ≤ kernelCost c * localMass c (cell N x) B ∧
    |derivative N (extend N c B) (x,i) j| ≤ gradientCost c * localMass c (cell N x) B ∧
    ∀ y : Site, size y ≤ N →
      |derivative N (extend N c B) (x+y,i) j - derivative N (extend N c B) (x,i) j| ≤
        exponentCost c γ * (Strip.distance N y)^γ * localMass c (cell N x) B := by
  refine ⟨(weighted_bound hc hb (cell N x) (k := physical N c (x,i)) (kernel_bound hc hN x i)).2,?_,?_⟩
  · rw [← (derivative_sum hc hN hb (x,i) j).tsum_eq]
    exact (weighted_bound hc hb (cell N x) (k := increment N c (x,i) j)
      (gradient_bound hc hN x i j)).2
  intro y hy
  have he := (derivative_sum hc hN hb (x+y,i) j).sub (derivative_sum hc hN hb (x,i) j)
  rw [← he.tsum_eq]
  simp only [← sub_mul]
  exact (weighted_bound hc hb (cell N x) (k := fun b =>
    increment N c (x+y,i) j b - increment N c (x,i) j b) (holder_exponent hc h₀ hγ hN x hy i j)).2

end KS.Slab

namespace KS.Block
open Fiber Real
open Cover (Site Edge cell size)
open Slab (decayRate decayRate_pos)

variable {M N : ℕ} {c γ : ℝ} {y : Site}

def exponentCost (c γ : ℝ) := Slab.exponentCost c γ * shiftCost c

theorem holder_exponent (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1)
    (hM : 0 < M) (hN : 0 < N) (x : Site) (hy : size y ≤ N)
    (i j : Dir) (b : Edge) :
    |derivative M N c (x+y,i) j b - derivative M N c (x,i) j b| ≤
      exponentCost c γ * (Strip.distance N y)^γ * exp (-decayRate c * size (b.1 - cell N x)) := by
  rw [derivative_eq hM,derivative_eq hM,pathMean_sub]
  apply pathMean_bound hM
  intro s k
  have hs := (size_smul M y).trans (Nat.mul_le_mul_left _ hy)
  rw [along_move]
  refine (Slab.holder_exponent hc h₀ hγ (mul_pos hM hN) (along (x,i) j s k).1 hs i j b).trans ?_
  rw [exponentCost,mul_right_comm (Slab.exponentCost c γ) (shiftCost c),
    mul_assoc _ (shiftCost c)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Strip.distance_nonneg _ _) (distance_smul hM N y) h₀.le)
    (Slab.exponentCost_pos hc hγ).le)
    (move_decay (decayRate_pos hc) (location hM hN (x,i) j s k.isLt.le) b.1)
    (exp_pos _).le (mul_nonneg (Slab.exponentCost_pos hc hγ).le
      (Real.rpow_nonneg (Strip.distance_nonneg _ _) _))

end KS.Block
