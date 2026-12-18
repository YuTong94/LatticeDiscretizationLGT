import KSRefinement.OutputGauge
import KSRefinement.TaperPatch

/-!
# A periodic representative of the axial tree coordinates

Use the positive link orientation of the stored tensor indices.
A cutoff selects edges by the distance of their initial vertex on
the cover. One extra vertex layer in the gauge patch gives both
endpoints of every selected edge their correct frames.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial Trial Block Filter Topology Decay
open scoped Classical
variable {N T M P : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {R r δ s : ℝ} {z : Point N T} {y : Point M P} {U : SpaceTime N T}

abbrev Angles := Edge → Color

def periodic (z : Point N T) (V : Angles) : SpaceTime N T :=
  pack fun x i => rotate (V (signedSite (x-z),i))

def Small (s : ℝ) (V : Angles) := ∀ e, ‖V e‖ ≤ s

theorem Small.scale {V : Angles} (h : Small s V) {u : ℝ} (hu : |u| ≤ 1) : Small s (u • V) := by
  intro e
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (h e)

omit [NeZero N] [NeZero T] in
theorem Small.regular {V : Angles} (h : Small (s/12) V) (z : Point N T) :
    Axial.Regular s (lift (periodic z V)) := by
  refine (chord_regular (d := 3*(s/12)) ?_).weaken (by linarith)
  intro e
  rw [lift,periodic,oriented_pack]
  exact (rotate_gap _).trans (mul_le_mul_of_nonneg_left (h _) (by norm_num))

theorem periodic_read (hz : Fits N T R) (z : Point N T) (V : Angles)
    (e : Edge) (he : (size e.1:ℝ) ≤ R) :
    Binary.translate (site z) (lift (periodic z V)) e = rotate (V e) := by
  rcases e with ⟨x,i⟩
  change oriented (periodic z V) (project N T (site z + x)) i = _
  rw [periodic,oriented_pack,project_add,project_site,add_sub_cancel_left,signed_of_size hz he]

theorem periodic_match (hz : Fits N T R) (hy : Fits M P R) (z : Point N T) (y : Point M P)
    {V X : Angles} (he : ∀ e : Edge, (size e.1:ℝ) ≤ R → V e = X e) :
    Agrees z y R (lift (periodic z V)) (lift (periodic y X)) := by
  intro e h
  rw [periodic_read hz z V e h,periodic_read hy y X e h,he e h]

theorem frame_read (hz : Fits N T (R+1)) (z : Point N T) (B : Links)
    (e : Edge) (he : (size e.1:ℝ) ≤ R) :
    Binary.translate (site z) (Axial.gauge (patchFrame z B)⁻¹ B) e = loop (site z) B e := by
  rcases e with ⟨x,i⟩
  have hv : (size (step x i):ℝ) ≤ R+1 := by
    have ht : (size (step x i):ℝ) ≤ size x + (1:ℝ) := by exact_mod_cast Axial.step_size x i
    exact ht.trans (add_le_add he le_rfl)
  have hh (w : Site) (hw : (size w:ℝ) ≤ R+1) :
      (patchFrame z B)⁻¹ (site z + w) = path (site z) B w := by
    rw [Pi.inv_apply,patchFrame,project_add,project_site,add_sub_cancel_left,signed_of_size hz hw,
      inv_inv]
  have hx : (size x : ℝ) ≤ R+1 := he.trans (le_add_of_nonneg_right zero_le_one)
  simp only [Binary.translate,Axial.gauge,shift_apply,← shift_step,hh x hx,hh _ hv,loop]

def treeInput (R : ℝ) (z : Site) (B : Links) : Angles :=
  fun e => if (size e.1:ℝ) ≤ R then angle (loop z B e) else 0

theorem tree_small {B : Links} (h : Axial.Regular δ B) (hd : 0 ≤ δ) (hr : 0 ≤ R)
    (z : Site) : Small (coordCost * (2*R*δ)) (treeInput R z B) := by
  intro e
  rw [treeInput]
  split
  next he =>
    exact (angle_le _).trans (mul_le_mul_of_nonneg_left ((h.tree hd z e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he zero_le_two) hd)) coordCost_nonneg)
  rw [norm_zero]
  exact mul_nonneg coordCost_nonneg (by positivity)

theorem tree_match (hz : Fits N T (R+1)) (hy : Fits M P R) (z : Point N T) (y : Point M P)
    {B : Links} (h : Axial.Regular δ B) (hd : 0 ≤ δ) (hc : 2*R*δ < Chart.width/4) :
    Agrees z y R (Axial.gauge (patchFrame z B)⁻¹ B)
      (lift (periodic y (treeInput R (site z) B))) := by
  intro e he
  rw [frame_read hz z B e he,periodic_read hy _ _ _ he,treeInput,ite_eq_left he]
  exact (rotate_angle (((h.tree hd _ e).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he zero_le_two) hd)).trans_lt hc)).symm

end KS.Tile.Box
