import KSRefinement.RouteSpatialCovariance
import KSRefinement.RouteGeometric

/-!
# The spatial covariance estimate (T4) for the reconstructed shell

The variance is that of the full unrestricted product of normals.
All constants are uniform in the number of steps, spatial and temporal
periods, input shell, output slice, heat time and chosen sites.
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

def smoothedShell (hA : A.Regular) (ρ : ℝ) (p : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) : ℝ :=
  (word l * heat (R.width j) u) (e.pick (R.linearPart hA ρ j p ξ)) x

theorem smoothed_covariance (hA : A.Regular) (ρ : ℝ) (p : Fin R.J)
    (e f : R.Readout j) (l : List (R.Plane j)) (u : ℝ) (x y : R.Plane j) :
    R.jointCovariance (smoothedShell hA ρ p e l u x) (smoothedShell hA ρ p f l u y) =
      smoothPair (word l * heat (R.width j) u) (spatialCov e f (R.linearPart hA ρ j p)) x y := by
  have he := heat_covariance e f (R.linearPart hA ρ j p) (word l * heat (R.width j) u) x y
  simp only [jointCovariance,ContinuousLinearMap.comp_apply,Readout.eval_matrix] at he
  exact he

namespace Kernels
variable (h : Kernels hA k ρ) {e f : R.Readout j} {l : List (R.Plane j)} {u : ℝ}

def covarianceCost (d m : ℕ) :=
  smoothCost (h.shellRate/2) d * h.spatialCost * polynomialCost (reduced (h.shellRate/2)) m

theorem T4_exp (hj : j ≤ p.val) (he : e.OnSite) (hf : f.OnSite)
    (hl : SpatialHeat.Steps l) (hd : l.length ≤ 1) (hu : 0 ≤ u) (ht : u ≤ 1) :
    let U := length (R.width j) u
    Decays (fun x y => R.jointCovariance
      (smoothedShell hA ρ p e l u x) (smoothedShell hA ρ p f l u y))
      (reduced (h.shellRate/2)) (max (R.spacing p) U)
      (smoothCost (h.shellRate/2) l.length * (h.spatialCost / R.spacing p) /
        U^(2*l.length) * (min 1 (R.spacing p / U))^2) := by
  intro U x y
  dsimp only
  rw [smoothed_covariance]
  exact (h.shell_decay p he hf).smoothed (half_pos h.shellRate_pos)
    (spacing_mono hj p.isLt.le) (div_nonneg h.spatialCost_nonneg (R.spacing_pos p).le)
    hl hd hu ht x y

/-- Every fixed inverse polynomial, with the full two-dimensional gain. -/
theorem T4 (hj : j ≤ p.val) (he : e.OnSite) (hf : f.OnSite)
    (hl : SpatialHeat.Steps l) (hd : l.length ≤ 1) (hu : 0 ≤ u) (ht : u ≤ 1)
    (m : ℕ) (x y : R.Plane j) :
    let U := length (R.width j) u
    let a := R.spacing p
    |R.jointCovariance (smoothedShell hA ρ p e l u x) (smoothedShell hA ρ p f l u y)| ≤
      h.covarianceCost l.length m / (U^(2*l.length)*a) * (min 1 (a/U))^2 /
        (1 + SpatialHeat.separation x y / max a U)^m := by
  intro U a
  have hU : 0 < U := length_pos _ hu
  have hm : 0 < max a U := hU.trans_le (le_max_right ..)
  have hx := separation_nonneg x y
  rw [smoothed_covariance,le_div_iff₀ (by positivity)]
  have hp : SpatialHeat.mesh (R.width j) ≤ R.spacing p := spacing_mono hj p.isLt.le
  refine ((h.shell_decay p he hf).T4 (half_pos h.shellRate_pos) hp
    (div_nonneg h.spatialCost_nonneg (R.spacing_pos p).le) hl hd hu ht m x y).trans_eq ?_
  unfold U a covarianceCost
  ring

end Kernels

/-- A single constant works for every route, shell, slice, spatial
component and derivative order in (T4). No localization estimates are
required as extra inputs for a regular interaction. -/
theorem uniform_T4 (hA : A.Regular) (hr : 0 < ρ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k)
        (j : ℕ) (p : Fin R.J), j ≤ p.val →
      ∀ e f : R.Readout j, e.OnSite → f.OnSite →
      ∀ l : List (R.Plane j), SpatialHeat.Steps l → l.length ≤ 1 →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ x y : R.Plane j,
        let U := length (R.width j) u
        let a := R.spacing p
        |R.jointCovariance (smoothedShell hA ρ p e l u x) (smoothedShell hA ρ p f l u y)| ≤
          C / (U^(2*l.length)*a) * (min 1 (a/U))^2 /
            (1 + SpatialHeat.separation x y / max a U)^m := by
  obtain ⟨h⟩ := kernels_exist hA hr
  let C := max 1 (max (h.covarianceCost 0 m) (h.covarianceCost 1 m))
  refine ⟨C,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro N T n _ _ R j p hj e f he hf l hl hd u hu ht x y U a
  have hc : h.covarianceCost l.length m ≤ C := by
    refine le_trans ?_ (le_max_right ..)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hw|hw
    · rw [hw]; exact le_max_left ..
    rw [hw]; exact le_max_right ..
  have ha : 0 < a := R.spacing_pos _
  have hU : 0 < U := length_pos _ hu
  have hx := separation_nonneg x y
  have hm : 0 < max a U := ha.trans_le (le_max_left ..)
  exact (h.T4 hj he hf hl hd hu ht m x y).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (by positivity)) (sq_nonneg _))
      (by positivity))

end KS.Tile.Route
