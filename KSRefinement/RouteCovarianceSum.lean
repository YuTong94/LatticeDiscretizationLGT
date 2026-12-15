import KSRefinement.RouteWickPair
import KSRefinement.RouteSpatialCovariance

/-!
# Finite sums and covariance on the normal history

The two functions may be arbitrary polynomials in the common draw.
All interchanges use integrability before expanding the sums.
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


open Shell Shell.Chaos SpatialHeat

theorem joint_form_moments {I : Type} [Fintype I]
    (B : R.Inputs →L[ℝ] R.Inputs →L[ℝ] (I × Fin 3 → ℝ)) (e : I × Fin 3) :
    Shell.Moments R.joint (fun ξ => B ξ ξ e) := by
  intro m
  simp_rw [coeff_eval B e]
  have h := form_moments (R.coeff B e) m
  have hf : Shell.law R.Index 1 = R.joint.map R.flatten := R.flatten_preserves.map_eq.symm
  rw [hf] at h
  exact h.comp_measurable R.flatten_preserves.measurable

theorem covariance_sum_left {I : Type} [Fintype I] {f : I → R.Inputs → ℝ}
    {g : R.Inputs → ℝ} (hf : ∀ i, Shell.Moments R.joint (f i)) (hg : Shell.Moments R.joint g) (c : I → ℝ) :
    R.jointCovariance (fun ξ => ∑ i, c i * f i ξ) g =
      ∑ i, c i * R.jointCovariance (f i) g := by
  unfold jointCovariance
  simp_rw [sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _ => ((hf i).mul hg).integrable.const_mul _),
    integral_finset_sum _ (fun i _ => (hf i).integrable.const_mul _),sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_const_mul]
  ring

theorem covariance_symm (f g : R.Inputs → ℝ) :
    R.jointCovariance f g = R.jointCovariance g f := by
  simp only [jointCovariance,mul_comm]

theorem covariance_sum {I J : Type} [Fintype I] [Fintype J] {f : I → R.Inputs → ℝ}
    {g : J → R.Inputs → ℝ} (hf : ∀ i, Shell.Moments R.joint (f i))
    (hg : ∀ j, Shell.Moments R.joint (g j)) (c : I → ℝ) (d : J → ℝ) :
    R.jointCovariance (fun ξ => ∑ i, c i * f i ξ) (fun ξ => ∑ j, d j * g j ξ) =
      ∑ i, ∑ j, c i * d j * R.jointCovariance (f i) (g j) := by
  have h : Shell.Moments R.joint (fun ξ => ∑ j, d j * g j ξ) :=
    Shell.Moments.sum (g := fun j ξ => d j * g j ξ) univ
      fun j => (Shell.Moments.const (d j)).mul (hg j)
  rw [covariance_sum_left hf h]
  refine sum_congr rfl fun i _ => ?_
  rw [covariance_symm,covariance_sum_left hg (hf i),mul_sum]
  exact sum_congr rfl fun j _ => by rw [covariance_symm (g j),mul_assoc]

theorem covariance_apply {f g : R.Plane j → R.Inputs → ℝ}
    (hf : ∀ x, Shell.Moments R.joint (f x)) (hg : ∀ y, Shell.Moments R.joint (g y))
    (K : Op (R.width j)) (x y : R.Plane j) :
    R.jointCovariance (fun ξ => K (fun z => f z ξ) x) (fun ξ => K (fun w => g w ξ) y) =
      smoothPair K (fun z w => R.jointCovariance (f z) (g w)) x y := by
  have h := covariance_sum hf hg (matrix K x) (matrix K y)
  simp_rw [matrix_apply] at h
  exact h

end KS.Tile.Route
