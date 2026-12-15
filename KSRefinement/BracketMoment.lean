import KSRefinement.BandMoment

/-!
# Moment estimate for the different-color products in a bracket

An impulse can affect only its own color. Thus every ordered product
using distinct colors has zero diagonal, including after different
offsets, spatial differences and the outer heat average.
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

theorem other_color (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (hj : j ≤ R.J) (a : R.Index) (e : R.Components j) (he : e.2 ≠ a.2.2) :
    R.gaussianField hA ρ j (R.impulse a) e = 0 := by
  have ht := congrFun (gaussian_rotate hA hc ρ a.2.2 hj (R.impulse a)) e
  rw [turn_impulse,if_pos rfl,rotate,halfTurn,if_neg he] at ht
  linarith only [ht]

def productMap (R : Route N T n k) (hA : A.Regular) (ρ : ℝ)
    {j : ℕ} (e f : R.Readout j) (K L : Y → R.Plane j → ℝ) (W : X → Y → ℝ) (z : X) :
    R.ScalarPair :=
  ∑ b, W z b • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    ((e.eval K b).comp (R.gaussianField hA ρ j)) ((f.eval L b).comp (R.gaussianField hA ρ j))

omit [Fintype X] in
theorem productMap_apply (hA : A.Regular) (ρ : ℝ)
    (e f : R.Readout j) (K L : Y → R.Plane j → ℝ) (W : X → Y → ℝ) (z : X) (x y : R.Inputs) :
    R.productMap hA ρ e f K L W z x y = R.productTest hA ρ e f K L W z x y := by
  simp only [productMap,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rfl

def Separated (e f : R.Readout j) := ∀ y z, (e.get y).2 ≠ (f.get z).2

omit [Fintype X] in
theorem product_diagonal (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (hj : j ≤ R.J) {e f : R.Readout j} (he : Separated e f)
    (K L : Y → R.Plane j → ℝ) (W : X → Y → ℝ) (z : X) (a : R.Index) :
    R.productMap hA ρ e f K L W z (R.impulse a) (R.impulse a) = 0 := by
  rw [productMap_apply,productTest]
  refine sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
  rw [Readout.eval_apply,Readout.eval_apply]
  by_cases hy : ∀ y, (e.get y).2 ≠ a.2.2
  · exact mul_eq_zero_of_left (sum_eq_zero fun y _ =>
      mul_eq_zero_of_right _ (other_color hA hc ρ hj a _ (hy y))) _
  push_neg at hy
  obtain ⟨y,hy⟩ := hy
  exact mul_eq_zero_of_right _ (sum_eq_zero fun w _ =>
    mul_eq_zero_of_right _ (other_color hA hc ρ hj a _ fun h => he y w (hy.trans h.symm)))

theorem bracket_moment (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hj : j ≤ R.J) {e f : R.Readout j} (he : Separated e f)
    (hk : Kernel K (R.spacing j) U H) (hl : Kernel L (R.spacing j) U G)
    (hw : Kernel W (R.spacing j) V B) (m : ℕ) (z : X) :
    R.Moment (fun x => R.productTest hA ρ e f K L W z x x) m
      (6*m*productCost h H G B U V) := by
  have hb := product_bound h e f hj hk hl hw z
  simp only [← productMap_apply] at hb ⊢
  exact bilinear_moment _ m (product_diagonal hA hc ρ hj he K L W z) hb

end KS.Tile.Route
