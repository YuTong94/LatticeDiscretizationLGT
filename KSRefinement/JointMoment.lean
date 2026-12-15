import KSRefinement.SmoothedProduct

/-!
# Moments of scalar tests on the physical history

After the exact pushforward to the independent scalar normals, only
the Euclidean coefficient bounds and the diagonal condition enter.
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
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
open Averaging
variable {X Y : Type} [Fintype X] [Fintype Y] {H G U V : ℝ}
open Shell (CoefficientBound)
variable {K : X → R.Plane j → ℝ} {L : Y → R.Plane j → ℝ} {W : X → Y → ℝ}
variable {K L : Y → R.Plane j → ℝ} {B : ℝ}
open Shell.Chaos
variable {m : ℕ}

def Moment (R : Route N T n k) (f : R.Inputs → ℝ) (m : ℕ) (C : ℝ) :=
  0 ≤ C ∧ Integrable (fun x => f x ^ (2*m)) R.joint ∧
    (∫ x, f x ^ (2*m) ∂R.joint) ≤ C^(2*m)

theorem moment_pull {g : R.Inputs → ℝ} {f : Shell.Row R.Index → ℝ}
    (he : ∀ x, g x = f (R.flatten x)) (hc : 0 ≤ C)
    (hi : Integrable (fun x => f x ^ (2*m)) (Shell.law R.Index 1))
    (hb : (∫ x, f x ^ (2*m) ∂Shell.law R.Index 1) ≤ C^(2*m)) :
    R.Moment g m C := by
  have hf : Shell.law R.Index 1 = R.joint.map R.flatten := R.flatten_preserves.map_eq.symm
  rw [hf] at hi hb
  rw [integral_map R.flatten_preserves.measurable.aemeasurable hi.aestronglyMeasurable] at hb
  simp only [Moment,he]
  exact ⟨hc,hi.comp_measurable R.flatten_preserves.measurable,hb⟩

theorem linear_moment (F : R.Inputs →L[ℝ] ℝ) (hm : 0 < m)
    (hc : CoefficientBound (fun a => F (R.impulse a)) C) :
    R.Moment F m (6*m*C) := by
  have hp := hc.nonneg
  apply moment_pull (row_eval F) (by positivity) (Shell.moments_pair _ _ _)
  apply (linear_even _ _).trans
  rw [pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (Shell.squares_nn _))
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [mul_pow]
  exact mul_le_mul (by nlinarith) hc.bound (Shell.squares_nn _) (sq_nonneg _)

abbrev ScalarPair (R : Route N T n k) := R.Inputs →L[ℝ] R.Inputs →L[ℝ] ℝ

def entries (R : Route N T n k) (L : R.ScalarPair) (a b : R.Index) :=
  L (R.impulse a) (R.impulse b)

theorem entries_eval (L : R.ScalarPair) (x : R.Inputs) :
    L x x = form (R.entries L) (R.flatten x) := by
  conv_lhs => rw [input_expansion x]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,form,Shell.pair,entries,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

theorem bilinear_moment (L : R.ScalarPair) (m : ℕ)
    (hd : ∀ a, L (R.impulse a) (R.impulse a) = 0)
    (hc : CoefficientBound (fun a : R.Index × R.Index => L (R.impulse a.1) (R.impulse a.2)) C) :
    R.Moment (fun x => L x x) m (6*m*C) := by
  have hp := hc.nonneg
  apply moment_pull (entries_eval L) (by positivity) (form_moments _ _)
  apply (quadratic_even (R.entries L) hd m).trans
  rw [pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (mass_nonneg _))
  rw [mul_pow]
  exact mul_le_mul (by nlinarith) hc.mass (mass_nonneg _) (sq_nonneg _)

end KS.Tile.Route
