import KSRefinement.ReplayConditional

/-!
# Transporting the sharp free-link event by a coarse gauge change

The whole retained event has a small physical coordinate. The normal
coordinate can be unbounded, since it does not affect the constraint
or physical readout.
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

theorem selected_of_solve {R : Radii k} {B : Torus.Bond N T → SU2}
    (hc : 2*c ≤ R.σ^2) (hu : B ∈ retainedOutput N T c)
    {y z : Source N T k → ℝ} (hz : ‖z‖ < R.d)
    (he : Binary.raw^[k] (background N T k (coarseField B) z) = coarseField B)
    (hk : hardKernel N T k (coarseField B) *ᵥ z = hardKernel N T k (coarseField B) *ᵥ y)
    (hv : linksAt (freeReference k B) z ∈ retainedFree N T k b) :
    y ∈ R.selected B b ∧ hardSolve N T k (coarseField B) R.r y = z := by
  have hh := R.valid.localChart hc hu
  have ha := hz.le.trans R.valid.size.outer
  have hf := (hh.exact _ ha).mpr he
  have eq : hardSolve N T k (coarseField B) R.r y = z := by
    rw [hardSolve,levelMap,← (rectify_iff _ _ hh.chart.right z y (f := hard N T k (coarseField B))).mpr
      ⟨hf,hk⟩,hh.chart.undo ha]
  refine ⟨(R.selected_iff hc hu).mpr ?_,eq⟩
  dsimp only
  rw [eq]
  exact ⟨hz,he,hk,hv⟩

def selectedPoint (Q : ShellChart A k) (U : SpaceTime N T) :=
  hardSolve N T k (coarseField (readB U)) Q.R.r

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h

theorem selected (hc : 2*c ≤ Q.R.σ^2)
    (hu : U ∈ Trial.support _ _ c) (hw : W ∈ Trial.support _ _ c)
    (he : 0 < ε) (hb : 2*b ≤ ε^2) (hs : sharpCost k * ε ≤ Q.R.d/8)
    (hx : x ∈ Q.R.selected (readB U) b) :
    (Φ).op x ∈ Q.R.selected (readB W) b ∧
    Q.selectedPoint W ((Φ).op x) = (Φ).op (Q.selectedPoint U x) := by
  have h₁ := Q.R.selected_size hc (readB_mem hu) he hb hx
  obtain ⟨_,h₂,h₃,h₄⟩ := (Q.R.selected_iff hc (readB_mem hu)).mp hx
  have hsmall : ‖(Φ).op (Q.selectedPoint U x)‖ < Q.R.d :=
    (spin_bound _ _).trans_lt (by
      rw [selectedPoint]
      linarith [Q.R.valid.size.box.pos])
  refine selected_of_solve hc (readB_mem hw) hsmall ?_ ?_ ?_
  · rw [h.change]
    change Binary.raw^[k] (background N T k _ (spin (fineFrame N T k g) _)) = _
    rw [background_spin h.periodic,Binary.raw_iterate,pull_coarse]
    exact congrArg (Axial.gauge g) h₂
  · rw [h.kernel.apply,h.kernel.apply]
    exact congrArg (Φ).op h₃
  change freeField k _ ∈ Tile.good b
  change freeField k _ ∈ Tile.good b at h₄
  rw [planted_field,h.change]
  rw [planted_field] at h₄
  exact (show background N T k _ _ ∈ Tile.good b from by
    rw [show (Φ).op = spin (fineFrame N T k g) from rfl,background_spin h.periodic,good_gauge]
    exact h₄)

end FrameComparison
end KS.Tile.ShellChart
