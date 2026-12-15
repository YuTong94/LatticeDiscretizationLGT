import KSRefinement.RouteImpulse
import KSRefinement.RouteParent

/-!
# Uniform constants for the shell coefficient estimates
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}

structure Kernels (hA : A.Regular) (k : ℕ) (ρ : ℝ) where
  d : Decay.KernelCost
  rows : ∀ i ≤ k, (charts A hA i).AdjustedRows d
  positive : 0 < ρ

theorem kernels_exist (hA : A.Regular) (hr : 0 < ρ) :
    Nonempty (Kernels hA S.k ρ) := by
  obtain ⟨_,a,_,_,h⟩ := grouped_adjustment hA
  exact ⟨⟨a,fun i hi => (h i hi).2,hr⟩⟩

namespace Kernels
variable (h : Kernels hA k ρ)
omit [NeZero N] [NeZero T] in
theorem step (p : Fin R.J) : (R.rule hA p).AdjustedRows h.d :=
  h.rows _ (delta_le p.isLt)

def linear := interpBound S * (chartBound h.d * √ρ)
def joint := (2:ℝ)^k * h.linear + √ρ
def second := interpBound S * chartBound h.d * h.joint^2

theorem linear_nonneg : 0 ≤ h.linear :=
  mul_nonneg (interpBound_nonneg _) (mul_nonneg (chartBound_nonneg _) (sqrt_nonneg _))

theorem joint_nonneg : 0 ≤ h.joint :=
  add_nonneg (mul_nonneg (by positivity) h.linear_nonneg) (sqrt_nonneg _)

theorem second_nonneg : 0 ≤ h.second :=
  mul_nonneg (mul_nonneg (interpBound_nonneg _) (chartBound_nonneg _)) (sq_nonneg _)

end Kernels

def strength (R : Route N T n k) (i : ℕ) := (√(R.spacing i))⁻¹

omit [NeZero T] in
theorem strength_pos (R : Route N T n k) (i : ℕ) : 0 < R.strength i :=
  inv_pos.mpr (sqrt_pos.mpr (R.spacing_pos _))

omit [NeZero T] in
theorem strength_sq (R : Route N T n k) (i : ℕ) :
    R.strength i ^ 2 = (R.spacing i)⁻¹ := by
  rw [strength,inv_pow,sq_sqrt (R.spacing_pos _).le]

omit [NeZero T] in
theorem normal_size (R : Route N T n k) (i : ℕ) (hr : 0 < ρ) :
    √(R.variance ρ i) = √ρ * R.spacing i * R.strength i := by
  have ht := sqrt_pos.mpr (R.spacing_pos i)
  rw [variance_eq,sqrt_mul hr.le,strength,← div_eq_mul_inv,eq_div_iff ht.ne',
    mul_assoc,← sq,sq_sqrt (R.spacing_pos _).le]

omit [NeZero T] in
theorem side_spacing (R : Route N T n k) (i : ℕ) : R.side i * R.spacing i = 1 :=
  mul_inv_cancel₀ (R.side_pos _).ne'

omit [NeZero T] in
theorem parent_spacing (p : Fin R.J) :
    R.spacing (p.val+1) ≤ (2:ℝ)^k * R.spacing p := by
  nth_rw 2 [spacing]
  rw [← div_eq_mul_inv,le_div_iff₀ (R.side_pos _),mul_comm]
  exact ratio_spacing p.isLt

omit [NeZero T] in
theorem area_le (p : Fin R.J) :
    R.area p ≤ ((2:ℝ)^k * R.spacing p)^2 :=
  pow_le_pow_left₀ (R.spacing_pos _).le (parent_spacing p) _

end KS.Tile.Route
