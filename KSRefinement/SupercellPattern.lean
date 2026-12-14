import KSRefinement.CopyIndex

/-!
# A selected tile event in every supercell

The reflected copy stays in its assigned supercell in fine units.
The pattern can be used on the first or the second label of a
chessboard, including when the two levels have different spacings.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Binary Torus Trial

namespace Partition
variable {N T n M L s : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero L]
  {A : Layout N T} {a : Phase} {v w : Site} (H : Partition A M L s v)
include H

theorem pattern (hi : A.i ≤ n) (hw : Fits s v w) (d : ℝ) :
    Pattern (A.factor n • v) (s*A.factor n)
      (fun z : Point M L => A.test n d (copy s v w (site z))) := by
  constructor
  · exact fun z => A.measured _ _ _
  · intro z U V huv
    exact A.test_depends hi d _ (huv.mono (hw.fine (site z) _))
  intro P z
  rw [← P.scale_placed v s (A.factor n),A.test_reflected hi]
  have h := copy_congr H.even (project_site (P.send 1 z)) s v w
  rw [copy_box]
  apply A.test_congr
  rw [H.width,H.height]
  exact h.symm

theorem selected (hi : A.i ≤ n) (ha : Aligned a w) (hw : Fits s v w) (d : ℝ) :
    Pattern (A.factor n • v) (s*A.factor n)
      (fun z : Point M L => A.test n d (corner a (A.number a (copy s v w (site z))))) := by
  have h (z : Point M L) := A.test_congr n d
    (A.center_number (ha.copy H.origin H.divides (site z)))
  simp_rw [h]
  exact H.pattern hi hw d

theorem event (hi : A.i ≤ n) {b : Fin 8} (ha : Aligned (phase b) w) (hw : Fits s v w) (d : ℝ) :
    Pattern (A.factor n • v) (s*A.factor n)
      (fun z : Point M L => A.event n d b
        (A.index.symm (A.number (phase b) (copy s v w (site z))))) := by
  simp only [Layout.event,Equiv.apply_symm_apply]
  exact H.selected hi ha hw d

end Partition
end KS.Tile
