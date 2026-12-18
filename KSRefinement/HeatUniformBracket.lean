import KSRefinement.HeatAttenuation

/-!
# Uniform bound for a distinct-color quadratic stencil term

There is one spatial difference across the two factors. The
spatial readouts can be independently shifted. The exceptional
event is simultaneous in both heat times and in the spatial site.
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
open Spatial Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}

def Kernels.bracketPrice (h : Kernels hA k ρ) :=
  1 + 2*32768*16*h.mixedCost

theorem Kernels.bracketPrice_pos (h : Kernels hA k ρ) : 0 < h.bracketPrice := by
  have := h.mixedCost_nn
  unfold bracketPrice
  positivity

def Kernels.bracketBudget (h : Kernels hA k ρ) (m : ℕ) :=
  2*((heatPrice h.gaussianCost*m)*(heatPrice h.gaussianCost*m)) + h.bracketPrice*m

def Readout.Bracket (e f : R.Readout j) (hA : A.Regular) (ρ B : ℝ)
    (a₁ a₂ : List (R.Plane j)) (x : R.Inputs) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    length (R.width j) u^(103/50:ℝ) *
      ‖heat (R.width j) v (mixed a₁ a₂ (e.normal hA ρ) (f.normal hA ρ) u x)‖ ≤
        B * attenuation (length (R.width j) u) (length (R.width j) v)

theorem bracket_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hj : j ≤ R.J) (he : Separated e f) (hm : 300 ≤ m)
    (h₁ : SpatialHeat.Steps a₁) (h₂ : SpatialHeat.Steps a₂) (hn : a₁.length + a₂.length = 1) :
    WithFailure R.joint (11*exp (-(m:ℝ)))
      (e.Bracket f hA ρ (h.bracketBudget m) a₁ a₂) := by
  have hD := (gaussian_products h hc hj he m).data (by omega)
    (e.normal_cont _ _) (f.normal_cont _ _) h₁ h₂ hn
  have hb := hD.maximum hm
  have hM := Moment.of_budget (mul_nonneg (by norm_num) hD.cost) hb
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := mul_pos h.bracketPrice_pos hm'
  have ha := hM.outside hD.double_cont hp (by
    unfold Kernels.bracketPrice
    linarith only [hm'])
  have hz := ((gaussian_uniform h e hj hm).and (gaussian_uniform h f hj hm)).and ha
  refine (hz.weaken (by apply le_of_eq; ring)).imp ?_
  rintro x ⟨⟨hx,hy⟩,hz'⟩ u hu v hv
  exact hD.bracket h₁ h₂ hn (x := x) hx hy hp.le hz' hu hv

end KS.Tile.Route
