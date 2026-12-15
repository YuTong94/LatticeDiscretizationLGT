import KSRefinement.RouteT4
import KSRefinement.HeatKernelDecay

/-!
# The shell covariance estimate for arbitrary mixed derivatives

Take the actual iterated derivative at fixed normal variables. No
differentiation of an integral or of a conditional law is needed.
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

def shellDerivative (hA : A.Regular) (ρ : ℝ) (p : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) (ξ : R.Inputs) : ℝ :=
  iteratedDeriv b (fun v => smoothedShell hA ρ p e l v x ξ) u

theorem shellDerivative_eq (hA : A.Regular) (ρ : ℝ) (p : Fin R.J) (e : R.Readout j)
    (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x : R.Plane j) :
    shellDerivative hA ρ p e l b u x =
      (fun ξ => iteratedDeriv b (evolve l) u (e.pick (R.linearPart hA ρ j p ξ)) x) := by
  funext ξ
  exact congrFun (iterated_evolve_apply b l _ x) u

theorem shellDerivative_covariance (hA : A.Regular) (ρ : ℝ) (p : Fin R.J)
    (e f : R.Readout j) (l : List (R.Plane j)) (b : ℕ) (u : ℝ) (x y : R.Plane j) :
    R.jointCovariance (shellDerivative hA ρ p e l b u x) (shellDerivative hA ρ p f l b u y) =
      smoothPair (iteratedDeriv b (evolve l) u) (spatialCov e f (R.linearPart hA ρ j p)) x y := by
  have he := heat_covariance e f (R.linearPart hA ρ j p) (iteratedDeriv b (evolve l) u) x y
  rw [shellDerivative_eq,shellDerivative_eq]
  simp only [jointCovariance,ContinuousLinearMap.comp_apply,Readout.eval_matrix] at he
  exact he

theorem uniform_T4_mixed (hA : A.Regular) (hr : 0 < ρ) (d b m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N T n : ℕ) [NeZero N] [NeZero T] (R : Route N T n S.k)
        (j : ℕ) (p : Fin R.J), j ≤ p.val →
      ∀ e f : R.Readout j, e.OnSite → f.OnSite →
      ∀ l : List (R.Plane j), SpatialHeat.Steps l → l.length = d →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∀ x y : R.Plane j,
        let U := length (R.width j) u
        let a := R.spacing p
        |R.jointCovariance (shellDerivative hA ρ p e l b u x) (shellDerivative hA ρ p f l b u y)| ≤
          C / (U^(2*(d+2*b))*a) * (min 1 (a/U))^2 /
            (1 + SpatialHeat.separation x y / max a U)^m := by
  obtain ⟨h⟩ := kernels_exist hA hr
  let r := h.shellRate/2
  let L := mixedCovCost r d b * h.spatialCost * polynomialCost (reduced r) m
  refine ⟨max 1 L,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro N T n _ _ R j p hj e f he hf l hl hd u hu ht x y U a
  have ha : 0 < a := R.spacing_pos _
  have hU : 0 < U := length_pos _ hu
  have hx := separation_nonneg x y
  have hm : 0 < max a U := ha.trans_le (le_max_left ..)
  have hr' : 0 < r := half_pos h.shellRate_pos
  have h₀ := (h.shell_decay p he hf).iterated hr' (spacing_mono hj p.isLt.le)
    (div_nonneg h.spatialCost_nonneg ha.le) hl hu ht b
  have hc := mixedCovCost_pos hr' l.length b
  have hC := h.spatialCost_nonneg
  rw [shellDerivative_covariance,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_max_right 1 L) (by positivity)) (sq_nonneg _))
  refine (h₀.polynomial (reduced_pos hr') hm ?_ m x y).trans_eq ?_
  · exact mul_nonneg (div_nonneg (mul_nonneg hc.le (div_nonneg hC ha.le)) (pow_pos hU _).le)
      (sq_nonneg _)
  unfold L U a
  rw [hd]
  ring

end KS.Tile.Route
