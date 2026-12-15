import KSRefinement.SpatialColumnPair
import KSRefinement.RouteLocalization
import KSRefinement.RouteCovariance
import KSRefinement.HeatReadout

/-!
# Spatial covariance of the actual linear shell

Both tests use the same unrestricted normal draw. Their components,
colors and time slices can differ.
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

/-- A readout at the indicated physical site, with no spatial offset. -/
def Readout.OnSite (e : R.Readout j) : Prop :=
  ∀ x, foot (R.fieldPos j (e.get x)) = x

omit [NeZero N] [NeZero T] in
theorem component_onSite (R : Route N T n k) (j : ℕ) (i : Fin 2) (d : Fin 3) :
    (R.component j i d).OnSite := fun _ => rfl

def atSite (e : R.Readout j) (F : R.Inputs →L[ℝ] R.Conn j) (x : R.Plane j) :
    R.Inputs →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (e.get x)).comp F

def spatialCov (e f : R.Readout j) (F : R.Inputs →L[ℝ] R.Conn j) (x y : R.Plane j) :=
  R.jointCovariance (atSite e F x) (atSite f F y)

theorem spatialCov_eq (e f : R.Readout j) (F : R.Inputs →L[ℝ] R.Conn j) (x y : R.Plane j) :
    spatialCov e f F x y = ∑ a, F (R.impulse a) (e.get x) * F (R.impulse a) (f.get y) :=
  linear_covariance (atSite e F x) (atSite f F y)

namespace Kernels
variable (h : Kernels hA k ρ)

def spatialCost := 2 * h.pointCost * h.linear

theorem spatialCost_nonneg : 0 ≤ h.spatialCost :=
  mul_nonneg (mul_nonneg zero_le_two h.pointCost_nonneg) h.linear_nonneg

theorem shell_decay (p : Fin R.J) {e f : R.Readout j} (he : e.OnSite) (hf : f.OnSite) :
    Decays (spatialCov e f (R.linearPart hA ρ j p)) (h.shellRate/2) (R.spacing p)
      (h.spatialCost / R.spacing p) := by
  intro x y
  rw [spatialCov_eq]
  have hw := (gaussian_family h j p).row
  have h₀ := localized_pair (h.gaussian_localized j p) h.shellRate_pos (R.spacing_pos p)
    (mul_nonneg h.pointCost_nonneg (R.strength_pos p).le) hw (e.get x) (f.get y)
  change _ ≤ _ * SpatialHeat.profile _ _
    (foot (R.fieldPos j (e.get x))) (foot (R.fieldPos j (f.get y))) at h₀
  rw [he x,hf y] at h₀
  refine h₀.trans_eq ?_
  rw [spatialCost,div_eq_mul_inv _ (R.spacing p),← R.strength_sq p]
  ring

end Kernels

theorem heat_covariance (e f : R.Readout j) (F : R.Inputs →L[ℝ] R.Conn j)
    (K : Op (R.width j)) (x y : R.Plane j) :
    R.jointCovariance ((e.eval (matrix K) x).comp F) ((f.eval (matrix K) y).comp F) =
      smoothPair K (spatialCov e f F) x y := by
  rw [linear_covariance,smoothPair]
  simp only [ContinuousLinearMap.comp_apply,Readout.eval_apply,spatialCov_eq]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun a _ => by ring

end KS.Tile.Route
