import KSRefinement.RotationVolume
import KSRefinement.GaugeSelection

/-!
# The physical effect of rotating the free variables
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Wilson MeasureTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}
  {b c ε t : ℝ}
local notation "Φ" => sourceSpin N T k g

def extendFrame (N T k : ℕ) (g : Frame) :=
  Grid.restrict (N*2^k) (T*2^k) (g ∘ Cover.cell (2^k))

theorem lift_extendFrame (hg : Period N T g) (V : SpaceTime (N*2^k) (T*2^k)) :
    lift (spacetimeGauge (extendFrame N T k g) V) =
      Axial.gauge (g ∘ Cover.cell (2^k)) (lift V) := by
  have hp : Period (N*2^k) (T*2^k) (g ∘ Cover.cell (2^k)) :=
    fun _ _ h => hg _ _ (Cube.split (by positivity : 0 < (2:ℕ)^k) h).1
  rw [lift_gauge,extendFrame,extend_restrict hp]

theorem spin_cancel (x : Source N T k → ℝ) :
    (sourceSpin N T k g⁻¹).op ((Φ).op x) = x := by
  change spin (fineFrame N T k g)⁻¹ (spin (fineFrame N T k g) x) = _
  simpa only [inv_inv] using spin_right (fineFrame N T k g)⁻¹ x

structure GaugePair (Q : ShellChart A k) (m : ℕ) (U W : SpaceTime N T)
    (g : Frame) (b c ε : ℝ) : Prop where
  left : Q.FrameComparison m U W g
  right : Q.FrameComparison m W U g⁻¹
  coarse : 2*c ≤ Q.R.σ^2
  source : U ∈ Trial.support _ _ c
  target : W ∈ Trial.support _ _ c
  pos : 0 < ε
  fine : 2*b ≤ ε^2
  small : sharpCost k * ε ≤ Q.R.d/8

namespace GaugePair
variable (h : Q.GaugePair m U W g b c ε)
include h

theorem selected_iff :
    (Φ).op x ∈ Q.R.selected (readB W) b ↔ x ∈ Q.R.selected (readB U) b := by
  refine ⟨fun hx => ?_,fun hx =>
    (h.left.selected h.coarse h.source h.target h.pos h.fine h.small hx).1⟩
  have he := (h.right.selected h.coarse h.target h.source h.pos h.fine h.small hx).1
  rwa [spin_cancel] at he

theorem point (hx : x ∈ Q.R.selected (readB U) b) :
    Q.selectedPoint W ((Φ).op x) = (Φ).op (Q.selectedPoint U x) :=
  (h.left.selected h.coarse h.source h.target h.pos h.fine h.small hx).2

theorem links (hx : x ∈ Q.R.selected (readB U) b) :
    insertFree (linksAt (freeReference k (readB W)) (Q.selectedPoint W ((Φ).op x))) =
      spacetimeGauge (extendFrame N T k g)
        (insertFree (linksAt (freeReference k (readB U)) (Q.selectedPoint U x))) := by
  apply lift_injective
  rw [lift_extendFrame h.left.periodic]
  change freeField k _ = Axial.gauge _ (freeField k _)
  rw [planted_field,planted_field,h.point hx,h.left.change]
  exact background_spin h.left.periodic _ _

theorem read (hx : x ∈ Q.R.selected (readB U) b) :
    insertFree (Q.R.readout (readB W) ((Φ).op x)) =
      spacetimeGauge (extendFrame N T k g) (insertFree (Q.R.readout (readB U) x)) := by
  rw [Radii.readout,Radii.readout,fiberRead_eq _ _ ((h.selected_iff.mpr hx).1),
    fiberRead_eq _ _ hx.1]
  exact h.links hx

theorem trial (hx : x ∈ Q.R.selected (readB U) b) (t : ℝ) :
    trialFree N T k S.μ t (A.atRatio m)
      (linksAt (freeReference k (readB W)) (Q.selectedPoint W ((Φ).op x))) =
    trialFree N T k S.μ t (A.atRatio m)
      (linksAt (freeReference k (readB U)) (Q.selectedPoint U x)) := by
  rw [h.left.color.tree,h.left.color.tree,h.links hx,h.left.color.action]

end GaugePair
end KS.Tile.ShellChart
