import KSRefinement.RoutePairLocalization
import KSRefinement.RouteSpatialCovariance

/-!
# Exponential decay of the quadratic reconstruction after prolongation

Here r is the output shell and p,q are the two input shells. The
estimate uses spacing p as the decay length. In particular it applies
to the order p ≥ q ≥ r used in Section 8.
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


open SpatialHeat
variable {r : Fin R.J} {e f : R.Readout j}

def shellPair (hA : A.Regular) (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j)
    (x : R.Plane j) (ξ : R.Inputs) :=
  R.pairPart hA ρ j r p q ξ ξ (e.get x)

theorem shellPair_centered (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j) (x : R.Plane j) :
    (∫ ξ, shellPair hA ρ r p q e x ξ ∂R.joint) = 0 :=
  (pair_color hA hc ρ j r p q).centered (e.get x)

namespace Kernels
variable (h : Kernels hA k ρ)

def pairCovCost := 2 * h.pairPointCost * h.second

theorem pairCovCost_nonneg : 0 ≤ h.pairCovCost :=
  mul_nonneg (mul_nonneg zero_le_two h.pairPointCost_nonneg) h.second_nonneg

omit [NeZero T] in
theorem pairCovCost_identity (r p q : Fin R.J) :
    2 * (h.pairPointCost * R.spacing r * R.strength p * R.strength q) *
      (2 * (h.second * R.spacing r * R.strength p * R.strength q)) =
    2 * (h.pairCovCost * R.spacing r ^ 2 / (R.spacing p * R.spacing q)) := by
  rw [div_eq_mul_inv,mul_inv,← R.strength_sq p,← R.strength_sq q,pairCovCost]
  ring

theorem pair_decay (hj : j ≤ r.val) (hp : r ≤ p) (q : Fin R.J)
    (he : e.OnSite) (hf : f.OnSite) :
    Decays (fun x y => R.jointCovariance (shellPair hA ρ r p q e x)
      (shellPair hA ρ r p q f y)) (h.shellRate/2) (R.spacing p)
        (h.pairCovCost * R.spacing r ^ 2 / (R.spacing p * R.spacing q)) := by
  intro x y
  have h₀ := localized_pair (h.paired_localized hj hp q) h.shellRate_pos (R.spacing_pos p)
    (mul_nonneg (mul_nonneg (mul_nonneg h.pairPointCost_nonneg (R.spacing_pos r).le)
      (R.strength_pos p).le) (R.strength_pos q).le) (h.paired_row hj p q) (e.get x) (f.get y)
  change _ ≤ _ * SpatialHeat.profile _ _
    (foot (R.fieldPos j (e.get x))) (foot (R.fieldPos j (f.get y))) at h₀
  rw [he x,hf y,h.pairCovCost_identity,← quadratic_covariance_twice,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc] at h₀
  exact le_of_mul_le_mul_left h₀ (by norm_num)

end Kernels

theorem uniform_pair_decay (hA : A.Regular) (hr : 0 < ρ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k)
        (j : ℕ) (r p q : Fin R.J), j ≤ r.val → r ≤ p →
      ∀ e f : R.Readout j, e.OnSite → f.OnSite → ∀ x y : R.Plane j,
        |R.jointCovariance (shellPair hA ρ r p q e x) (shellPair hA ρ r p q f y)| ≤
          C * R.spacing r ^ 2 / (R.spacing p * R.spacing q) *
            exp (-c * SpatialHeat.separation x y / R.spacing p) := by
  obtain ⟨h⟩ := kernels_exist hA hr
  refine ⟨max 1 h.pairCovCost,h.shellRate/2,zero_lt_one.trans_le (le_max_left ..),
    half_pos h.shellRate_pos,?_⟩
  intro N T n _ _ R j r p q hj hp e f he hf x y
  exact (h.pair_decay hj hp q he hf x y).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
      (mul_nonneg (R.spacing_pos _).le (R.spacing_pos _).le)) (exp_pos _).le)

end KS.Tile.Route
