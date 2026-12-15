import KSRefinement.RouteLogSeries
import KSRefinement.BandMoment

/-!
# The full spatial gain at one quadratic generation scale

Sum over all input scales first. The output at scale r has a gain
of min(1,√(r/U)) and still drives a single quadratic form.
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

open Averaging Shell

omit [NeZero T] in
theorem pair_at_sharp (r : Fin R.J) (hu : 0 < U) :
    (∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J,
      R.spacing r * R.atten U p * R.strength q) ≤
      pairCost * min 1 √(R.spacing r / U) := by
  have hr := R.spacing_pos r
  rw [mul_min_of_nonneg _ _ pairCost_pos.le,mul_one]
  refine le_min ?_ ?_
  · simp only [← mul_sum,← sum_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (R.atten_raw U r R.J) hr.le)
      (R.strength_sum r R.J) (sum_nonneg fun i _ => (R.strength_pos i).le)
        (mul_nonneg hr.le (mul_nonneg (gainCost_pos (by norm_num) (by norm_num)).le
          (R.strength_pos r).le))).trans_eq ?_
    calc
      _ = pairCost * (R.spacing r * R.strength r ^ 2) := by unfold pairCost; ring
      _ = _ := by rw [strength_sq,mul_inv_cancel₀ hr.ne',mul_one]
  rw [sqrt_eq_rpow,div_rpow hr.le hu.le]
  exact pair_at r hu (by norm_num) le_rfl

def atScale (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j : ℕ) (r : Fin R.J) :
    R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j :=
  (ContinuousLinearMap.compL ℝ _ _ _ (R.propagate S j r)).comp (R.quadraticSource hA ρ r)

theorem atScale_apply (hA : A.Regular) (ρ : ℝ) (j : ℕ) (r : Fin R.J) (ξ η : R.Inputs) :
    R.atScale hA ρ j r ξ η =
      ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J, R.pairPart hA ρ j r p q ξ η :=
  pair_part_sum hA ρ j r ξ η

theorem atScale_diagonal (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (j : ℕ) (r : Fin R.J) (a : R.Index) :
    R.atScale hA ρ j r (R.impulse a) (R.impulse a) = 0 := by
  rw [atScale_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  exact funext fun e => (pair_color hA hc ρ j r p q).diagonal e a

variable {X : Type} [Fintype X] {K : X → R.Plane j → ℝ}

theorem atScale_bound (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (hj : j ≤ r.val) (z : X) :
    CoefficientBound (fun a : R.Index × R.Index =>
      e.eval K z (R.atScale hA ρ j r (R.impulse a.1) (R.impulse a.2)))
      (H * h.pairNorm * (pairCost * min 1 √(R.spacing r / U))) := by
  apply CoefficientBound.mono _ (mul_le_mul_of_nonneg_left
    (pair_at_sharp r hk.scale) (mul_nonneg hk.cost h.pairNorm_nonneg))
  simp only [atScale_apply,map_sum,mul_sum]
  refine CoefficientBound.sum (F := fun (p : Fin R.J) (a : R.Index × R.Index) =>
    ∑ q ∈ R.band r R.J, e.eval K z
      (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2))) fun p _ => ?_
  exact CoefficientBound.sum (F := fun (q : Fin R.J) (a : R.Index × R.Index) =>
    e.eval K z (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2)))
    (fun q _ => smoothed_pair h e hk hj p q z)

theorem atScale_moment (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hj : j ≤ r.val) (hk : Kernel K (R.spacing j) U H) (m : ℕ) (z : X) :
    R.Moment (fun ξ => e.eval K z (R.atScale hA ρ j r ξ ξ)) m
      (6*m*(H * h.pairNorm * (pairCost * min 1 √(R.spacing r / U)))) := by
  let B : R.ScalarPair := (ContinuousLinearMap.compL ℝ _ _ _ (e.eval K z)).comp
    (R.atScale hA ρ j r)
  refine bilinear_moment B m ?_ (atScale_bound h e hk hj z)
  intro a
  change e.eval K z (R.atScale hA ρ j r (R.impulse a) (R.impulse a)) = 0
  rw [atScale_diagonal hA hc,map_zero]

end KS.Tile.Route
