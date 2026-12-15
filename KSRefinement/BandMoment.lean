import KSRefinement.JointMoment

/-!
# Linear and quadratic moments at a spatial readout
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
open Shell.Chaos
variable {m : ℕ}

theorem gaussian_moment (h : Kernels hA k ρ) (e : R.Readout j) (hj : j ≤ R.J)
    (hk : Kernel K (R.spacing j) U H) (hm : 0 < m) (z : X) :
    R.Moment (fun x => e.eval K z (R.gaussianField hA ρ j x)) m
      (6*m*(H * h.linearNorm * (gainCost (1/2) * U ^ (-(1/2):ℝ)))) :=
  linear_moment ((e.eval K z).comp (R.gaussianField hA ρ j)) hm (linear_bound h e hk hj z)

theorem cut_moment (h : Kernels hA k ρ) (e : R.Readout j) (hl : l ≤ R.J)
    (hk : Kernel K (R.spacing j) U H) (hm : 0 < m) (z : X) :
    R.Moment (fun x => e.eval K z (R.linearBand hA ρ j l x)) m
      (6*m*(H * h.linearNorm * (series (1/2) * R.spacing l ^ (1/2:ℝ) / U))) := by
  let F := (e.eval K z).comp (∑ p ∈ R.band j l, R.linearPart hA ρ j p)
  have he (x : R.Inputs) : F x = e.eval K z (R.linearBand hA ρ j l x) := by
    simp only [F,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sum_apply,linearBand]
  have hh := linear_cut_bound h e hk hl z
  simp only [← he] at hh ⊢
  exact linear_moment F hm hh

def pairMap (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ) :
    R.Inputs →L[ℝ] R.Inputs →L[ℝ] R.Conn j :=
  ∑ r ∈ R.band j l, ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J, R.pairPart hA ρ j r p q

theorem pairMap_apply (hA : A.Regular) (ρ : ℝ) (j l : ℕ) (x y : R.Inputs) :
    R.pairMap hA ρ j l x y = R.pairBand hA ρ j l x y := by
  simp only [pairMap,ContinuousLinearMap.sum_apply,pairBand]

theorem pairMap_diagonal (hA : A.Regular) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (ρ : ℝ) (j l : ℕ) (a : R.Index) :
    R.pairMap hA ρ j l (R.impulse a) (R.impulse a) = 0 := by
  rw [pairMap_apply,pairBand]
  refine sum_eq_zero fun r _ => sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  exact funext fun e => (pair_color hA hc ρ j r p q).diagonal e a

theorem pair_moment (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (e : R.Readout j) (hl : l ≤ R.J) (hk : Kernel K (R.spacing j) U H)
    {η : ℝ} (hη : 0 < η) (he : η ≤ 1/2) (m : ℕ) (z : X) :
    R.Moment (fun x => e.eval K z (R.pairBand hA ρ j l x x)) m
      (6*m*(H * h.pairNorm * (pairCost * series η * (R.spacing l ^ η / U ^ η)))) := by
  let B : R.ScalarPair := (ContinuousLinearMap.compL ℝ _ _ _ (e.eval K z)).comp
    (R.pairMap hA ρ j l)
  have hb := pair_band_bound h e hk hl hη he z
  simp only [← pairMap_apply] at hb ⊢
  refine bilinear_moment B m ?_ hb
  intro a
  change e.eval K z (R.pairMap hA ρ j l (R.impulse a) (R.impulse a)) = 0
  rw [pairMap_diagonal hA hc,map_zero]

end KS.Tile.Route
