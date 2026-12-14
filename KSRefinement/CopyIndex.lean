import KSRefinement.CopyPeriod

/-!
# Periodic indices of selected tiles

A supercell is described in the units of the level being selected.
The same set of supercell indices can thus be used at two different
dyadic meshes. Each selected tile is indexed in its original tiling.
-/

noncomputable section
namespace KS.Tile
open Grid Cover Torus

def decode (a : Phase) (w : Site) : Site := fun i => (w i-4*(a i).val)/8

theorem decode_origin (a : Phase) (t : Site) : decode a (origin a t) = t := by
  funext i
  rw [decode,origin_apply]
  omega

def Aligned (a : Phase) (w : Site) := ∃ t, w = origin a t

theorem Aligned.copy {w v : Site} {s : ℕ} {a : Phase} (hw : Aligned a w)
    (hv : ∀ i, (4:ℤ) ∣ v i) (hs : 8 ∣ s) (x : Site) : Aligned a (Tile.copy s v w x) := by
  obtain ⟨t,rfl⟩ := hw
  exact copy_same_phase hs hv a t x

variable {N T M L s : ℕ}

structure Partition (A : Layout N T) (M L s : ℕ) (v : Site) : Prop where
  even : EvenSizes M L
  positive : 0 < s
  divides : 8 ∣ s
  origin : ∀ i, (4:ℤ) ∣ v i
  width : A.space*4*8 = M*s
  height : A.time*4*8 = L*s

namespace Layout
variable (A : Layout N T)

def number (a : Phase) (w : Site) : A.Tiles :=
  project (A.space*4) (A.time*4) (decode a w)

variable [NeZero N] [NeZero T]

theorem center_number {a : Phase} {w : Site} (h : Aligned a w) :
    project (A.space*4*8) (A.time*4*8) (corner a (A.number a w)) =
      project (A.space*4*8) (A.time*4*8) w := by
  obtain ⟨t,rfl⟩ := h
  rw [number,decode_origin]
  exact (periodic_origin _ _).symm

@[simp] theorem number_corner (a : Phase) (t : A.Tiles) : A.number a (corner a t) = t := by
  rw [number,corner,decode_origin,project_site]

omit [NeZero N] [NeZero T] in
theorem number_eq {a : Phase} {x y : Site} (hx : Aligned a x) (hy : Aligned a y)
    (he : project (A.space*4*8) (A.time*4*8) x = project (A.space*4*8) (A.time*4*8) y) :
    A.number a x = A.number a y := by
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  rw [origin,origin,project_add,project_add,add_right_inj] at he
  rw [number,number,decode_origin,decode_origin]
  have hh := project_cancel (v := z-w) (N := A.space*4) (T := A.time*4)
    (s := 8) (by decide) (by rw [smul_sub,project_sub,he,sub_self])
  rwa [project_sub,sub_eq_zero] at hh

end Layout
namespace Partition
variable {A : Layout N T} {a : Phase} {v w : Site} (H : Partition A M L s v)

include H in
theorem number_injective [NeZero N] [NeZero T] [NeZero M] [NeZero L]
    (ha : Aligned a w) (hw : Fits s v w) :
    Function.Injective (fun z : Point M L => A.number a (copy s v w (site z))) := by
  intro x y h
  have hx := A.center_number (ha.copy H.origin H.divides (site x))
  have hy := A.center_number (ha.copy H.origin H.divides (site y))
  have hh := hx.symm.trans ((congrArg (fun t =>
    project (A.space*4*8) (A.time*4*8) (corner a t)) h).trans hy)
  rw [H.width,H.height] at hh
  simpa only [project_site] using hw.unique H.positive hh

end Partition
end KS.Tile
