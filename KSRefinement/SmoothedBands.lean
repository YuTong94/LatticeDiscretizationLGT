import KSRefinement.SmoothedParts

/-!
# Coefficient norm bounds on a whole band

These estimates hold on the joint product with every dependence
between different sources preserved.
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

variable {η : ℝ}

theorem linear_band_bound (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (l : ℕ) (z : X) :
    CoefficientBound (fun a => e.eval K z (R.linearBand hA ρ j l (R.impulse a)))
      (H * h.linearNorm * ∑ p ∈ R.band j l, R.atten U p) := by
  simp only [linearBand,map_sum,mul_sum]
  exact CoefficientBound.sum (F := fun p a =>
    e.eval K z (R.linearPart hA ρ j p (R.impulse a))) (fun p _ => smoothed_linear h e hk p z)

theorem linear_bound (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (hj : j ≤ R.J) (z : X) :
    CoefficientBound (fun a => e.eval K z (R.gaussianField hA ρ j (R.impulse a)))
      (H * h.linearNorm * (gainCost (1/2) * U ^ (-(1/2):ℝ))) := by
  have ht := (linear_band_bound h e hk R.J z).mono (mul_le_mul_of_nonneg_left
    (R.atten_full hk.scale j R.J) (mul_nonneg hk.cost h.linearNorm_nonneg))
  simpa only [linear_full _ _ hj] using ht

theorem linear_cut_bound (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (hl : l ≤ R.J) (z : X) :
    CoefficientBound (fun a => e.eval K z (R.linearBand hA ρ j l (R.impulse a)))
      (H * h.linearNorm * (series (1/2) * R.spacing l ^ (1/2:ℝ) / U)) :=
  (linear_band_bound h e hk l z).mono (mul_le_mul_of_nonneg_left
    (atten_fine hk.scale hl j) (mul_nonneg hk.cost h.linearNorm_nonneg))

theorem pair_band_bound (h : Kernels hA k ρ) (e : R.Readout j)
    (hk : Kernel K (R.spacing j) U H) (hl : l ≤ R.J) (hη : 0 < η) (he : η ≤ 1/2) (z : X) :
    CoefficientBound (fun a : R.Index × R.Index =>
      e.eval K z (R.pairBand hA ρ j l (R.impulse a.1) (R.impulse a.2)))
      (H * h.pairNorm * (pairCost * series η * (R.spacing l ^ η / U ^ η))) := by
  apply CoefficientBound.mono _ (mul_le_mul_of_nonneg_left
    (pair_series hk.scale hη he hl j) (mul_nonneg hk.cost h.pairNorm_nonneg))
  simp only [pairBand,map_sum,mul_sum]
  refine CoefficientBound.sum (F := fun (r : Fin R.J) (a : R.Index × R.Index) => ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J,
    e.eval K z (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2))) fun r hr => ?_
  refine CoefficientBound.sum (F := fun (p : Fin R.J) (a : R.Index × R.Index) => ∑ q ∈ R.band r R.J,
    e.eval K z (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2))) fun p _ => ?_
  exact CoefficientBound.sum (F := fun (q : Fin R.J) (a : R.Index × R.Index) =>
    e.eval K z (R.pairPart hA ρ j r p q (R.impulse a.1) (R.impulse a.2)))
    (fun q _ => smoothed_pair h e hk (mem_band.mp hr).1 p q z)

end KS.Tile.Route
