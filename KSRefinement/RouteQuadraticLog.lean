import KSRefinement.RouteQuadraticScale
import KSRefinement.HeatDerivativeKernel
import KSRefinement.HeatReadout

/-!
# Heat moments of quadratic reconstruction with the logarithmic bound

For a fixed smoothing scale, optimize the exponent in the band
estimate. This costs 1 + log₊(S/U) and works for any cutoff S.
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

variable {r : Fin R.J} {U V H a b η : ℝ}

open Averaging SpatialHeat

variable {X : Type} [Fintype X] {K : X → R.Plane j → ℝ} {m : ℕ}
  {u : ℝ} {v : List (R.Plane j)}

theorem pair_moment_log (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hl : l ≤ R.J) (hk : Kernel K (R.spacing j) U H) (m : ℕ) (z : X) :
    R.Moment (fun ξ => e.eval K z (R.pairBand hA ρ j l ξ ξ)) m
      (6*m*(H * h.pairNorm * (pairCost * logSeriesCost * shellLog (R.spacing l) U))) := by
  have hs := optimal_series (R.spacing_pos l) hk.scale
  have he := pair_moment h hc e hl hk (logPower_pos (R.spacing l) U) (logPower_le ..) m z
  refine he.mono (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hk.cost h.pairNorm_nonneg)) (by positivity))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs pairCost_pos.le

def quadraticTest (e : R.Readout j) (F : R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j)
    (v : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) :=
  iteratedDeriv b (fun t => evolve v t (e.pick (F ξ ξ)) x) u

omit [NeZero T] in
theorem quadraticTest_eq (e : R.Readout j) (F : R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j)
    (v : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) :
    quadraticTest e F v b u x ξ =
      e.eval (matrix (iteratedDeriv b (evolve v) u)) x (F ξ ξ) := by
  rw [Readout.eval_matrix,quadraticTest,iterated_evolve_apply]

namespace Kernels
variable (h : Kernels hA k ρ)

def scaleMomentCost (d b : ℕ) := 6 * mixedCost d b * h.pairNorm * pairCost

theorem scaleMomentCost_nonneg (d b : ℕ) : 0 ≤ h.scaleMomentCost d b :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mixedCost_pos ..).le)
    h.pairNorm_nonneg) pairCost_pos.le

theorem scale_moment (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hj : j ≤ r.val) (hl : SpatialHeat.Steps v)
    (b : ℕ) (hu : 0 ≤ u) (ht : u ≤ 1) (m : ℕ) (x : R.Plane j) :
    let U := length (R.width j) u
    R.Moment (quadraticTest e (R.atScale hA ρ j r) v b u x) m
      (h.scaleMomentCost v.length b * m / U^(v.length+2*b) * min 1 √(R.spacing r/U)) := by
  intro U
  have h₀ := atScale_moment h hc e hj (iterated_kernel hl hu ht b) m x
  have h₁ := funext (quadraticTest_eq e (R.atScale hA ρ j r) v b u x)
  rw [h₁]
  refine h₀.mono (le_of_eq ?_)
  unfold U scaleMomentCost
  ring

theorem quadratic_band_log (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hj : l ≤ R.J) (hl : SpatialHeat.Steps v)
    (b : ℕ) (hu : 0 ≤ u) (ht : u ≤ 1) (m : ℕ) (x : R.Plane j) :
    let U := length (R.width j) u
    R.Moment (quadraticTest e (R.pairMap hA ρ j l) v b u x) m
      (h.scaleMomentCost v.length b * logSeriesCost * m / U^(v.length+2*b) *
        shellLog (R.spacing l) U) := by
  intro U
  have h₀ := pair_moment_log h hc e hj (iterated_kernel hl hu ht b) m x
  rw [funext (quadraticTest_eq e (R.pairMap hA ρ j l) v b u x)]
  simp_rw [pairMap_apply]
  refine h₀.mono (le_of_eq ?_)
  unfold U scaleMomentCost
  ring

theorem quadratic_log (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hj : j ≤ R.J) (hl : SpatialHeat.Steps v)
    (b : ℕ) (hu : 0 ≤ u) (ht : u ≤ 1) (m : ℕ) (x : R.Plane j) :
    let U := length (R.width j) u
    R.Moment (quadraticTest e (R.quadraticField hA ρ j) v b u x) m
      (h.scaleMomentCost v.length b * logSeriesCost * m / U^(v.length+2*b) *
        shellLog (R.spacing R.J) U) := by
  have h₁ := h.quadratic_band_log hc e (l := R.J) le_rfl hl b hu ht m x
  have he : quadraticTest e (R.pairMap hA ρ j R.J) v b u x =
      quadraticTest e (R.quadraticField hA ρ j) v b u x := by
    funext ξ
    rw [quadraticTest_eq,quadraticTest_eq,pairMap_apply,pair_full hA ρ hj]
  rwa [he] at h₁

end Kernels
end KS.Tile.Route
