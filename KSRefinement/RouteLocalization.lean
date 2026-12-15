import KSRefinement.SpatialLocalized
import KSRefinement.RouteQuadraticFamily

/-!
# Exponential decay of the Gaussian shell coefficients

The rate uses the maximum group length only at the fresh draw. Direct
interpolation then propagates the bound across any number of levels.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {p q : Fin R.J} {C D : ℝ}

namespace Kernels
variable (h : Kernels hA k ρ)

def shellRate := min (rate S) (h.d.rate / 2^k)
def drawCost := √ρ * (h.d.size * exp (2*h.d.rate))
def pointCost := liftCost S h.shellRate * h.drawCost

theorem shellRate_pos : 0 < h.shellRate :=
  lt_min (rate_pos _) (div_pos h.d.pos (by positivity))

theorem shellRate_small : h.shellRate < Slab.decayRate S.c :=
  (min_le_left ..).trans_lt (half_lt_self (Slab.decayRate_pos S.short.1))

theorem shellRate_grid {l : ℕ} (hl : l ≤ k) : h.shellRate * (2:ℝ)^l ≤ h.d.rate :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) h.shellRate_pos.le).trans
    ((le_div_iff₀ (by positivity : (0:ℝ) < 2^k)).mp (min_le_right ..))

theorem drawCost_nonneg : 0 ≤ h.drawCost :=
  mul_nonneg (sqrt_nonneg _) (mul_nonneg h.d.nonneg (exp_pos _).le)

theorem pointCost_nonneg : 0 ≤ h.pointCost :=
  mul_nonneg (liftCost_nonneg ..) h.drawCost_nonneg

theorem fresh_localized (p : Fin R.J) (e : R.Axes p) :
    Localized (R.fresh hA ρ p (Flat.unit e)) h.shellRate (R.spacing p)
      (h.drawCost * R.strength p) := by
  have ha := noise_localized (h.step p) h.shellRate_pos
    (h.shellRate_grid (delta_le p.isLt)) (R.microDepth p) e
  have hb := ha.regrid (Cube.side_factor N (R.stride _ p.isLt).1.le)
    (Cube.side_factor T (R.stride _ p.isLt).1.le)
  have hc := (hb.scale (sqrt_nonneg (R.variance ρ p))).scale (R.side_pos p).le
  have h₁ : R.side p * (√(R.variance ρ p) * (h.d.size * exp (2*h.d.rate))) =
      h.drawCost * R.strength p := by
    rw [normal_size R _ h.positive,drawCost]
    nth_rw 2 [← one_mul (√ρ)]
    rw [← R.side_spacing p]
    ring
  rw [h₁] at hc
  simp only [fresh,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    normalScale,ContinuousLinearMap.id_apply,map_smul]
  exact hc

theorem gaussian_localized (j : ℕ) (p : Fin R.J) (a : R.Index) :
    Localized (R.linearPart hA ρ j p (R.impulse a)) h.shellRate (R.spacing p)
      (h.pointCost * R.strength p) := by
  have hc := mul_nonneg h.pointCost_nonneg (R.strength_pos p).le
  change Localized (R.gaussianField hA ρ j (R.projectShell p (R.impulse a))) _ _ _
  rw [gaussian_single]
  by_cases hj : j ≤ p.val
  · rw [if_pos hj]
    obtain ⟨q,e⟩ := a
    by_cases he : p = q
    · subst q
      rw [impulse_self,pointCost,mul_assoc (liftCost S h.shellRate)]
      exact (h.fresh_localized p e).interpolate S n (R.span hj p.isLt.le).1
        h.shellRate_pos h.shellRate_small (mul_nonneg h.drawCost_nonneg (R.strength_pos p).le)
    rw [impulse_other he,map_zero,map_zero]
    exact localized_zero _ _ hc
  rw [if_neg hj]
  exact localized_zero _ _ hc

end Kernels
end KS.Tile.Route
