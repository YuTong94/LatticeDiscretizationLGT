import KSRefinement.HeatMixedControl
import KSRefinement.HeatCorrection

/-!
# Spatial heat and quadratic estimates for controlled physical fields

These bounds apply to all reconstructions on a single good event.
The two readouts have distinct colors and may use different offsets.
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
variable {w : R.Fields} {C D : ℝ}

def Kernels.normalSize (h : Kernels hA k ρ) (m : ℕ) := heatPrice h.gaussianCost * m

def fullSize (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (D C : ℝ) :=
  h.normalSize m + 2*R.correctionSize h m D C

def mixedSize (R : Route N T n k) (h : Kernels hA k ρ) (m : ℕ) (D C : ℝ) :=
  R.correctionSize h m D C * R.fullSize h m D C + h.normalSize m * R.correctionSize h m D C

def Readout.Product (e f : R.Readout j) (a₁ a₂ : List (R.Plane j)) (y : R.Conn j)
    (B E : ℝ) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    let U := length (R.width j) u
    let V := length (R.width j) v
    ‖heat (R.width j) v (evolve a₁ u (e.pick y) * evolve a₂ u (f.pick y))‖ ≤
      B * attenuation U V / U^(103/50:ℝ) + E / U^(77/50:ℝ)

structure Readout.ControlledAt (e : R.Readout j) (h : Kernels hA k ρ)
    (m : ℕ) (D C : ℝ) (x : R.Inputs) : Prop where
  normal : Control (e.normal hA ρ x) (51/100) (h.normalSize m)
  correction : ∀ w : R.Fields, R.Controlled hA ρ D C w x →
    Control (e.correction hA ρ w x) (3/100) (R.correctionSize h m D C)

theorem Readout.ControlledAt.full (he : e.ControlledAt h m D C x)
    (hw : R.Controlled hA ρ D C w x) :
    Control (e.pick (w j)) (51/100) (R.fullSize h m D C) :=
  he.normal.extend (he.correction w hw)

theorem Readout.ControlledAt.product (he : e.ControlledAt h m D C x)
    (hf : f.ControlledAt h m D C x) (hw : R.Controlled hA ρ D C w x)
    (hb : e.Bracket f hA ρ (h.bracketBudget m) a₁ a₂ x)
    (h₁ : SpatialHeat.Steps a₁) (h₂ : SpatialHeat.Steps a₂) (hn : a₁.length+a₂.length=1) :
    e.Product f a₁ a₂ (w j) (h.bracketBudget m) (R.mixedSize h m D C) := by
  intro u hu v hv
  have hp := length_pos (R.width j) hu.1
  have hh := he.normal.product_error hf.normal (F := e.pick (w j)) (G := f.pick (w j))
    (he.correction w hw) (hf.correction w hw) h₁ h₂ hn hu hv.1
  have ha := hb u hu v hv
  let z := heat (R.width j) v (mixed a₁ a₂ (e.normal hA ρ) (f.normal hA ρ) u x)
  have ht (a : SpatialHeat.Field (R.width j)) : ‖a‖ ≤ ‖z‖ + ‖a-z‖ := by
    simpa only [add_sub_cancel] using norm_add_le z (a-z)
  refine (ht _).trans ?_
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact ha
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hh

theorem controlled_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (e : R.Readout j)
    (hj : j ≤ R.J) (hm : 300 ≤ m) (D : ℝ) (hC : 0 ≤ C) :
    WithFailure R.joint (10*exp (-(m:ℝ))) (e.ControlledAt h m D C) := by
  have ht := (gaussian_uniform h e hj hm).and (correction_uniform h hc e hj hm D hC)
  exact (ht.weaken (by apply le_of_eq; ring)).imp fun _ hx => ⟨hx.1,hx.2⟩

theorem physical_product_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hj : j ≤ R.J)
    (he : Separated e f) (hm : 300 ≤ m) (D : ℝ) (hC : 0 ≤ C)
    (h₁ : SpatialHeat.Steps a₁) (h₂ : SpatialHeat.Steps a₂) (hn : a₁.length+a₂.length=1) :
    WithFailure R.joint (31*exp (-(m:ℝ))) (fun x =>
      ∀ w : R.Fields, R.Controlled hA ρ D C w x →
        Control (e.pick (w j)) (51/100) (R.fullSize h m D C) ∧
        Control (f.pick (w j)) (51/100) (R.fullSize h m D C) ∧
        e.Product f a₁ a₂ (w j) (h.bracketBudget m) (R.mixedSize h m D C)) := by
  have ht := ((controlled_uniform h hc e hj hm D hC).and
    (controlled_uniform h hc f hj hm D hC)).and (bracket_uniform h hc hj he hm h₁ h₂ hn)
  refine (ht.weaken (by apply le_of_eq; ring)).imp ?_
  rintro x ⟨⟨hx,hy⟩,hb⟩ w hw
  exact ⟨hx.full hw,hy.full hw,hx.product hy hw hb h₁ h₂ hn⟩

end KS.Tile.Route
