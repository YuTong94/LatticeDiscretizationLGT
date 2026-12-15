import KSRefinement.SmoothedBands

/-!
# Outer average of products of linear evolutions

The two factors may use different colors, offsets, and inner
matrices. The common spatial scale U controls both inner averages.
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

def productTest (R : Route N T n k) (hA : A.Regular) (ρ : ℝ)
    {j : ℕ} (e f : R.Readout j)
    (K L : Y → R.Plane j → ℝ) (W : X → Y → ℝ) (z : X) (x y : R.Inputs) :=
  ∑ b, W z b * (e.eval K b (R.gaussianField hA ρ j x) *
    f.eval L b (R.gaussianField hA ρ j y))

omit [Fintype X] in
theorem product_sum (hA : A.Regular) (ρ : ℝ) (e f : R.Readout j)
    (K L : Y → R.Plane j → ℝ) (W : X → Y → ℝ) (z : X) (hj : j ≤ R.J) (x y : R.Inputs) :
    R.productTest hA ρ e f K L W z x y =
      ∑ p ∈ R.band j R.J, ∑ q ∈ R.band j R.J, ∑ b, W z b *
        (e.eval K b (R.linearPart hA ρ j p x) * f.eval L b (R.linearPart hA ρ j q y)) := by
  unfold productTest
  rw [← linear_full hA ρ hj x,← linear_full hA ρ hj y]
  simp only [linearBand,map_sum,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def productCost (h : Kernels hA k ρ) (H G B U V : ℝ) :=
  B * H * G * h.linearNorm^2 *
    (bracketCost * U⁻¹ * min 1 (U ^ (2/5:ℝ) / V ^ (2/5:ℝ)))

theorem product_bound (h : Kernels hA k ρ) (e f : R.Readout j) (hj : j ≤ R.J)
    (hk : Kernel K (R.spacing j) U H) (hl : Kernel L (R.spacing j) U G)
    (hw : Kernel W (R.spacing j) V B) (z : X) :
    CoefficientBound (fun a : R.Index × R.Index =>
      R.productTest hA ρ e f K L W z (R.impulse a.1) (R.impulse a.2))
      (productCost h H G B U V) := by
  have h₁ := hk.cost
  have h₂ := hl.cost
  have h₃ := hw.cost
  apply CoefficientBound.mono _ (mul_le_mul_of_nonneg_left
    (R.bracket_series hk.scale hw.scale j R.J) (by positivity :
      0 ≤ B * H * G * h.linearNorm^2))
  simp only [product_sum _ _ _ _ _ _ _ _ hj,mul_sum]
  let F (p q : Fin R.J) (a : R.Index × R.Index) :=
    ∑ b, W z b * (e.eval K b (R.linearPart hA ρ j p (R.impulse a.1)) *
      f.eval L b (R.linearPart hA ρ j q (R.impulse a.2)))
  exact CoefficientBound.sum (F := fun p a => ∑ q ∈ R.band j R.J, F p q a) fun p _ =>
    CoefficientBound.sum (F := F p) fun q _ => smoothed_product h e f hk hl hw p q z

end KS.Tile.Route
