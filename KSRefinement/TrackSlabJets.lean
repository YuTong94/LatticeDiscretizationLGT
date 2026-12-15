import KSRefinement.TrackSlabBox
import KSRefinement.ParameterLinks

/-!
# Volume-independent derivatives of the cubic approximants

The terminal endpoint is a three-link word. Evaluation on a bounded
logarithm field has norm at most one, also for wrapped links. This
gives a constant majorant at each derivative order.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Filter Topology Set Finset Function Grid Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U W : SpaceTime N T} {V : SpaceTime M P}
  {z : Point N T} {y : Point M P}
  {c r s t A B C D R η : ℝ} {l n : ℕ}
open Tile Tile.ShellChart Decay
open Axial (LogField edgeL edgeL_le angles_small)

def rootSlice (c : ℝ) (i : ℕ) (x : LogField) :=
  sliceData c (cubeInput i x) 0

theorem log_link_bounds (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : LogField, ‖x‖ ≤ 1 →
    ∀ e : Cover.Edge, AtBound n (fun y => (Cube.rotate (edgeL e y) : Quat)) x C := by
  obtain ⟨C,hc,h⟩ := AtBound.of_compact (n := n)
    (f := fun a => (Cube.rotate a : Quat))
    (isCompact_closedBall (0 : Cube.Color) 1) (fun a _ => Flat.rotate_smooth n a)
  refine ⟨AtBound.compCost n C 1,by unfold AtBound.compCost; positivity,?_⟩
  intro x hx e
  exact (h (edgeL e x) (mem_closedBall_zero_iff.mpr ((edgeL_le _ _).trans hx))).comp
    ((AtBound.unitBall hx n).contraction (edgeL e) (edgeL_le e))

theorem rootSlice_bounds (c : ℝ) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i, ∀ x : LogField, ‖x‖ ≤ 1 → AtBound n (rootSlice c i) x C := by
  obtain ⟨A,ha,hh⟩ := log_link_bounds n
  refine ⟨max A (max (2^n * (2^n * A * A) * A) ‖c‖),by positivity,?_⟩
  intro i x hx
  have hl (t : ZMod (i+1)) (a : Vertex (i+1)) (j : Fin 2) :
      AtBound n (fun y => ((cubeInput i y).1 t a j : Quat)) x A :=
    hh x hx (Flat.signedSite ((t,a)-0),j.succ)
  have ht (a : Vertex (i+1)) :
      AtBound n (fun y => ((cubeInput i y).2 0 a : Quat)) x A :=
    hh x hx (Flat.signedSite (((0:ZMod (i+1)),a)-0),0)
  have hu : AtBound n (fun y => base ((cubeInput i y).1 0)) x A :=
    AtBound.pi ha fun e => hl 0 e.1 e.2
  have hw : AtBound n (fun y => base (lastSlice (cubeInput i y) 0)) x
      (2^n * (2^n * A * A) * A) := by
    refine AtBound.pi (by positivity) fun e => ?_
    exact ((ht e.1).ringMul (hl (0+1) e.1 e.2)).ringMul
      ((ht (e.1 + axis e.2)).contraction starQ (fun q => (norm_star q).le))
  exact hu.prod (hw.prod (AtBound.const (le_refl ‖c‖)))

theorem rootSlice_zone (hc : |c| < radius) (i : ℕ) {x : LogField} (hx : ‖x‖ ≤ slabRadius/12) :
    Zone (1/1024) (rootSlice c i x) :=
  slice_zone ((angles_small hx).regular 0) hc 0

theorem slab_derivatives (hc : |c| < radius) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ l ∈ range 6, ∀ i, ∀ x : LogField, ‖x‖ < s →
      AtBound n (fun y => slabRoot c (cubeInput i y) 0 l) x C := by
  obtain ⟨A,ha,hA⟩ := rootSlice_bounds c n
  obtain ⟨η,B,_,hb,hB⟩ := density_bounds c n 6
  have := zero_le_one.trans hb
  refine ⟨min 1 (slabRadius/12),lt_min zero_lt_one (by have := slabRadius_pos; positivity),
    AtBound.compCost n B A,by unfold AtBound.compCost; positivity,?_⟩
  intro l hl i x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  exact ((hB l (mem_range.mp hl).le).1 (rootSlice_zone hc i h₂.le) 0).comp (hA i x h₁.le)

end KS.Microscopic.Path
