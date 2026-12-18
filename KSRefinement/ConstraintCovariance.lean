import KSRefinement.ColorTransport
import KSRefinement.ConstraintBox
import KSRefinement.TrialContinuity

/-!
# Gauge and translation covariance of the exact logarithmic equation

Flatness on the cover allows arbitrary holonomies on a quotient. The
frame used here need not descend to the quotient.
-/
noncomputable section
namespace KS
open Cover Wilson Axial

theorem Axial.Regular.trivialize {B : Links} (h : Axial.Regular 0 B) :
    ∃ g : Frame, Axial.gauge g B = 1 := by
  refine ⟨treeFrame 0 B,funext fun e => ?_⟩
  have he := h.tree le_rfl 0 e
  rw [mul_zero,← tree_gauge,show shift 0 e = e by cases e; simp [shift_apply]] at he
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _))))

theorem Axial.path_identity (z x : Site) : Axial.path z 1 x = 1 := by
  have he (i : ℤ) : walk i (fun _ => 1) = 1 := by
    refine Int.inductionOn' i 0 rfl ?_ ?_
    · intro j _ ih
      rw [walk_succ,ih,mul_one]
    intro j _ ih
    rw [walk_pred,ih,inv_one,mul_one]
  simp only [Axial.path,Pi.one_apply,he,one_mul]

theorem Axial.path_pure {g : Frame} {B : Links} (h : Axial.gauge g B = 1) (z x : Site) :
    Axial.path z B (x-z) = (g z)⁻¹ * g x := by
  have he := path_gauge z g B (x-z)
  rw [h,path_identity,add_sub_cancel] at he
  calc
    _ = (g z)⁻¹ * (g z * Axial.path z B (x-z) * (g x)⁻¹) * g x := by group
    _ = _ := by rw [← he,mul_one]

namespace Cube

def action (g : Frame) (Z : Coordinates) : Coordinates :=
  fun e => transport (g e.1) (Z e)

def moveBy (v : Site) (Z : Coordinates) : Coordinates := fun e => Z (shift v e)

theorem realize_action {s : ℕ} (hs : 0 < s) (g : Frame) (B : Links) (Z : Coordinates) :
    realize s (Axial.gauge g B) (action (g ∘ cell s) Z) =
      Axial.gauge (g ∘ cell s) (realize s B Z) := by
  funext e
  simp only [realize,action,rotate_transport,ref_gauge hs,Axial.gauge,Function.comp_apply]
  group

theorem constraint_action (k : ℕ) (g : Frame) (B : Links) (Z : Coordinates) :
    constraint k (Axial.gauge g B) (action (g ∘ cell (2^k)) Z) = action g (constraint k B Z) := by
  funext e
  rw [constraint,realize_action (by positivity),Binary.raw_iterate,pull_coarse,action,constraint,
    transport_angle]
  unfold Axial.gauge
  apply congrArg angle
  group

theorem realize_move {s : ℕ} (hs : 0 < s) (v : Site) (B : Links) (Z : Coordinates) :
    realize s (Binary.translate v B) (moveBy (s • v) Z) =
      Binary.translate (s • v) (realize s B Z) := by
  funext ⟨x,i⟩
  simp only [realize, Binary.translate,moveBy,shift_apply,reference,crosses,
    Flat.offset_add, Flat.cell_add hs]
  congr 2

theorem constraint_move (k : ℕ) (v : Site) (B : Links) (Z : Coordinates) :
    constraint k (Binary.translate v B) (moveBy ((2^k:ℕ) • v) Z) =
      moveBy v (constraint k B Z) := by
  funext e
  rw [constraint,realize_move (by positivity),Binary.translate_iterate Binary.translate_raw]
  rfl

end Cube
end KS
