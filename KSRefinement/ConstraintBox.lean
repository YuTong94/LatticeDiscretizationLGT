import KSRefinement.CubeChart
import KSRefinement.SurfaceBox

/-!
# A product box where the group-valued constraint and its logarithm agree

Use a coarse tree gauge at one anchor and pull it back to the cubes.
The regularity of the coarse field is needed only within four coarse
steps of the link being evaluated.
-/
noncomputable section
namespace KS.Cube
open Cover Axial
open Wilson (SU2)

variable {B U : Links} {Z : Coordinates} {s : ℕ} {δ r : ℝ}

theorem gauge_realize (hs : 0 < s) (B : Links) (Z : Coordinates) (g : Frame) (e : Edge) :
    gap (Axial.gauge (g ∘ cell s) (realize s B Z) e) ≤
      3 * ‖Z e‖ + gap (reference s (Axial.gauge g B) e) := by
  have he : Axial.gauge (g ∘ cell s) (realize s B Z) e =
      g (cell s e.1) * rotate (Z e) * (g (cell s e.1))⁻¹ *
      reference s (Axial.gauge g B) e := by
    rw [ref_gauge hs]
    simp only [Axial.gauge,Function.comp_apply,realize]
    group
  rw [he]
  exact (gap_mul _ _).trans (add_le_add ((gap_conj _ _).trans_le (rotate_gap _)) le_rfl)

theorem gauge_reference (hs : 0 < s) {z : Site} (h : FlatBox z 4 δ B) (hd : 0 ≤ δ)
    (a : Edge) (ha : size (a.1 - s • z) ≤ 3*(s-1)) :
    gap (reference s (Axial.gauge (treeFrame z B) B) a) ≤ 8*δ := by
  have hh := Block.near_iff.mp (Block.cell_near hs (s • z)
    (d := a.1 - s • z) (ha.trans (by omega)))
  rw [add_sub_cancel,anchor_cell hs] at hh
  unfold reference
  split
  · exact (h.gauged hd (cell s a.1,a.2) hh).trans_eq (by norm_num)
  rw [gap_one]
  positivity

theorem pull_coarse (k : ℕ) (g : Frame) :
    Binary.pull^[k] (g ∘ cell (2^k)) = g := by
  funext z
  rw [Binary.pull_apply,Function.comp_apply,anchor_cell (by positivity)]

theorem constraint_gauge (k : ℕ) (B U : Links) (g : Frame) (e : Edge) :
    gap (Binary.raw^[k] (Axial.gauge (g ∘ cell (2^k)) U) e * (Axial.gauge g B e)⁻¹) =
      gap (Binary.raw^[k] U e * (B e)⁻¹) := by
  rw [Binary.raw_iterate,pull_coarse,← gap_conj (g e.1) (Binary.raw^[k] U e * (B e)⁻¹)]
  unfold Axial.gauge
  congr 1
  group

theorem tree_initial (z : Site) (B : Links) (i : Fin 3) :
    Axial.gauge (treeFrame z B) B (z,i) = 1 := by
  have ht : onTree (0,i) := by
    fin_cases i <;> simp [onTree]
  simpa only [← tree_gauge,shift_apply,add_zero] using tree_identity ht z B

theorem constraint_small (k : ℕ) (e : Edge) (h : FlatBox e.1 4 δ B) (hd : 0 ≤ δ)
    (hr : 0 ≤ r) (hz : ∀ a, ‖Z a‖ ≤ r) :
    gap (Binary.raw^[k] (realize (2^k) B Z) e * (B e)⁻¹) ≤ 16^k*(3*r + 8*δ) := by
  let s := (2:ℕ)^k
  have hs : 0 < s := by unfold s; positivity
  let g := treeFrame e.1 B
  let V := Axial.gauge (g ∘ cell s) (realize s B Z)
  have hv : Binary.Small (3*r+8*δ) (Binary.cut (s • e.1) (3*(s-1)) V) := by
    intro a
    rw [Binary.cut]
    split
    · exact (gauge_realize hs B Z g a).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hz _) (by norm_num)) (gauge_reference hs h hd a ‹_›))
    rw [gap_one]
    positivity
  have he : Binary.raw^[k] V e =
      Binary.raw^[k] (Binary.cut (s • e.1) (3*(s-1)) V) e :=
    Binary.cut_eq (Binary.iterate_reach Binary.raw_reach k e) V
  rw [← constraint_gauge k B _ g e,show Axial.gauge g B e = 1 from tree_initial _ _ _,
    inv_one,mul_one]
  exact (congrArg gap he).trans_le (hv.grouped k e)

theorem box_iff (k : ℕ) (h : Axial.Regular δ B) (hd : 0 ≤ δ)
    (hr : 0 ≤ r) (hz : ∀ a, ‖Z a‖ ≤ r) (hc : 16^k * (3*r+8*δ) < Chart.width/4) :
    constraint k B Z = 0 ↔ Binary.raw^[k] (realize (2^k) B Z) = B :=
  constraint_iff fun e => (constraint_small k e (fun _ _ => h _) hd hr hz).trans_lt hc

end KS.Cube
