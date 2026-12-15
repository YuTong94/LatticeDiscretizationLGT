import KSRefinement.RoutePairCovariance
import KSRefinement.RouteCovarianceSum
import KSRefinement.HeatKernelDecay

/-!
# Smoothing a quadratic shell contribution

The covariance bound holds without color assumptions. For a color
invariant interaction the one-point mean vanishes as well.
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
variable {r : Fin R.J} {e f : R.Readout j} {u : ℝ} {v : List (R.Plane j)}

def pairHeat (hA : A.Regular) (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) :=
  iteratedDeriv b (evolve l) u (fun z => shellPair hA ρ r p q e z ξ) x

theorem pairHeat_eq (hA : A.Regular) (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) :
    pairHeat hA ρ r p q e l b u x ξ =
      iteratedDeriv b (fun t => evolve l t (fun z => shellPair hA ρ r p q e z ξ) x) u :=
  (congrFun (iterated_evolve_apply b l _ x) u).symm

theorem shellPair_moments (hA : A.Regular) (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j)
    (x : R.Plane j) : Shell.Moments R.joint (shellPair hA ρ r p q e x) :=
  joint_form_moments _ (e.get x)

theorem pairHeat_moments (hA : A.Regular) (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) :
    Shell.Moments R.joint (pairHeat hA ρ r p q e l b u x) := by
  let K := iteratedDeriv b (evolve l) u
  have h : Shell.Moments R.joint (fun ξ =>
      ∑ z, matrix K x z * shellPair hA ρ r p q e z ξ) :=
    Shell.Moments.sum (g := fun z ξ => matrix K x z * shellPair hA ρ r p q e z ξ) univ
      fun z => (Shell.Moments.const _).mul (shellPair_moments hA ρ r p q e z)
  simp_rw [matrix_apply] at h
  exact h

theorem pairHeat_centered (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (r p q : Fin R.J) (e : R.Readout j) (l : List (R.Plane j))
    (b : ℕ) (u : ℝ) (x : R.Plane j) :
    (∫ ξ, pairHeat hA ρ r p q e l b u x ξ ∂R.joint) = 0 := by
  unfold pairHeat
  simp_rw [← matrix_apply]
  rw [integral_finset_sum _ (fun z _ =>
    (shellPair_moments hA ρ r p q e z).integrable.const_mul _)]
  exact sum_eq_zero fun i _ => by rw [integral_const_mul,shellPair_centered hA hc,mul_zero]

namespace Kernels
variable (h : Kernels hA k ρ)

def pairedVarianceCost (d b : ℕ) := mixedCovCost (h.shellRate/2) d b * h.pairCovCost

theorem pairedVarianceCost_nonneg (d b : ℕ) : 0 ≤ h.pairedVarianceCost d b :=
  mul_nonneg (mixedCovCost_pos (half_pos h.shellRate_pos) _ _).le h.pairCovCost_nonneg

theorem pairHeat_decay (hj : j ≤ r.val) (hp : r ≤ p) (q : Fin R.J)
    (he : e.OnSite) (hf : f.OnSite) (hl : SpatialHeat.Steps v) (b : ℕ)
    (hu : 0 ≤ u) (ht : u ≤ 1) :
    let U := length (R.width j) u
    Decays (fun x y => R.jointCovariance (pairHeat hA ρ r p q e v b u x)
      (pairHeat hA ρ r p q f v b u y)) (reduced (h.shellRate/2)) (max (R.spacing p) U)
      (h.pairedVarianceCost v.length b * R.spacing r ^ 2 / (R.spacing p * R.spacing q) /
        U^(2*(v.length+2*b)) * (min 1 (R.spacing p/U))^2) := by
  intro U x y
  have hR := R.spacing_pos r
  have hP := R.spacing_pos p
  have hQ := R.spacing_pos q
  have h₀ := h.pair_decay hj hp q he hf
  have h₁ := h₀.iterated (half_pos h.shellRate_pos)
    (spacing_mono (hj.trans hp) p.isLt.le)
    (div_nonneg (mul_nonneg h.pairCovCost_nonneg (sq_nonneg _)) (by positivity))
    hl hu ht b x y
  dsimp only
  unfold pairHeat
  rw [covariance_apply (shellPair_moments hA ρ r p q e) (shellPair_moments hA ρ r p q f)]
  refine h₁.trans_eq ?_
  unfold pairedVarianceCost U
  ring

end Kernels
end KS.Tile.Route
