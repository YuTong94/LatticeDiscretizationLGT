import KSRefinement.RouteReadout
import KSRefinement.CoefficientBound

/-!
# Coefficient estimates after one or two spatial averages

The two inner matrices in the product estimate can be different.
In particular either one may include a spatial difference.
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

theorem smoothed_linear (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (p : Fin R.J) (z : X) :
    CoefficientBound
      (fun a => e.eval K z (R.linearPart hA ρ j p (R.impulse a)))
      (H * h.linearNorm * R.atten U p) := by
  have ht := e.average_profile (linear_part_family h j p) hk
  have hh := hk.cost
  have hc := h.linearNorm_nonneg
  have hp := R.atten_nonneg hk.scale p
  refine ⟨by positivity,(ht.square z).trans_eq ?_⟩
  unfold Kernels.linearNorm atten
  ring

theorem smoothed_pair (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (hr : j ≤ r.val) (p q : Fin R.J) (z : X) :
    CoefficientBound
      (fun a : R.Index × R.Index => e.eval K z
        (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2)))
      (H * h.pairNorm * (R.spacing r * R.atten U p * R.strength q)) := by
  have ht := e.average_profile (pair_part_family h hr p q) hk
  have hh := hk.cost
  have hc := h.pairNorm_nonneg
  have hp := R.atten_nonneg hk.scale p
  have hq := R.strength_pos q
  have hs := R.spacing_pos r
  refine ⟨by positivity,(ht.square z).trans_eq ?_⟩
  unfold Kernels.pairNorm atten
  ring

theorem smoothed_product (h : Kernels hA k ρ) (e f : R.Readout j)
    {K L : Y → R.Plane j → ℝ} {B : ℝ}
    (hk : Kernel K (R.spacing j) U H) (hl : Kernel L (R.spacing j) U G)
    (hw : Kernel W (R.spacing j) V B) (p q : Fin R.J) (z : X) :
    CoefficientBound
      (fun a : R.Index × R.Index => ∑ y, W z y *
        (e.eval K y (R.linearPart hA ρ j p (R.impulse a.1)) *
          f.eval L y (R.linearPart hA ρ j q (R.impulse a.2))))
      (B * H * G * h.linearNorm^2 *
        (R.atten U p * gain (max U (R.spacing p)) V * R.atten U q)) := by
  have ht := e.average_profile (linear_part_family h j p) hk
  have hs := f.average_profile (linear_part_family h j q) hl
  have hh := ((ht.tensor hs).smooth hw).square z
  have h₁ := hk.cost
  have h₂ := hl.cost
  have h₃ := hw.cost
  have hp := R.atten_nonneg hk.scale p
  have hq := R.atten_nonneg hk.scale q
  have hv := gain_nonneg (le_max_of_le_left hk.scale.le : 0 ≤ max U (R.spacing p)) hw.scale
  refine ⟨by positivity,hh.trans_eq ?_⟩
  unfold Kernels.linearNorm atten
  ring

end KS.Tile.Route
