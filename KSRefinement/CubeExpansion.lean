import KSRefinement.CubeBackward

/-!
# Reconstructed logarithms on a product neighborhood

The field here is the absolute angle in the tree frame. Both the
background and the Morse coordinate vary. The bound in this file
can still grow subexponentially with the side of the torus.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real

def cubeAngles (m i : ℕ) (p : CubeData i k) :=
  absolute i k (p.1,Q.cubeFree m i p)

theorem displaced_free (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeFree m i) p (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_free_graph hA n zero_lt_one
  exact ⟨s,hs,u,hu,fun m i p hp => (h m i p hp).2.snd⟩

theorem displaced_angles (hA : A.Regular) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ m i p, ‖p‖ < s → AtBound n (Q.cubeAngles m i) p (u i) := by
  obtain ⟨s,hs,u,hu,h⟩ := Q.displaced_free_graph hA n zero_lt_one
  obtain ⟨C,hc,hf⟩ := absolute_bound n
  refine ⟨s,hs,_,(Subexponential.const hc).compose hu n,fun m i p hp => ?_⟩
  obtain ⟨hr,hg⟩ := h m i p hp
  exact AtBound.comp (f := fun y => (y.1,Q.cubeFree m i y)) (x := p)
    (hf i k _ hr.le) hg

end KS.Tile.ShellChart
