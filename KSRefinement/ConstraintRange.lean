import KSRefinement.RectangularDecay
import KSRefinement.MatrixEntries

/-!
# Finite range of the genuine Jacobian

Changing one free variable simultaneously changes every periodic copy.
A nonzero entry implies that some such copy lies in the dependency box.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Axial Decay
open Grid (site project project_site)
open scoped Classical Matrix

theorem variation_zero (k : ℕ) (B : Links) (X Y : Coordinates) (e : Edge) (i : Fin 3)
    (h : ∀ a : Edge, size (a.1 - (2^k:ℕ) • e.1) ≤ 3*(2^k-1) → Y a = 0) :
    variation k B X Y e i = 0 := by
  have he (t : ℝ) : Binary.raw^[k] (realize (2^k) B (X + t • Y)) e =
      Binary.raw^[k] (realize (2^k) B X) e := by
    apply Binary.iterate_reach Binary.raw_reach
    intro a ha
    simp only [realize,Pi.add_apply,Pi.smul_apply,h a ha,smul_zero,add_zero]
  have hc : (fun t : ℝ => constraint k B (X + t • Y) e i) =
      (fun _ => constraint k B X e i) := by
    funext t
    rw [constraint,he]
    rfl
  rw [variation,hc,deriv_const']

variable {N T k : ℕ} [NeZero N] [NeZero T]

omit [NeZero N] [NeZero T] in
theorem array_unit_zero (a : Source N T k) (e : Edge)
    (h : project (N*2^k) (T*2^k) e.1 ≠ a.1.val.1) : array (unit a) e = 0 := by
  funext i
  simp only [array,inflate,unit,Pi.single_apply]
  split
  · rfl
  dsimp only
  split
  · rename_i he
    exact False.elim (h (congrArg (fun j : Source N T k => j.1.val.1) he))
  rfl

theorem coarse_center (i : Target N T) :
    coarsePos N T i = position (project N T (site i.1.1)) := by rw [project_site]; rfl

theorem hard_band {B : Links} {x : Source N T k → ℝ} (h : DifferentiableAt ℝ (hard N T k B) x) :
    Band (coarsePos N T) (finePos N T k) 4 (hardMatrix N T k B x) := by
  intro i j hij
  rw [hardMatrix_entry h] at hij
  by_contra! hfar
  refine hij (variation_zero _ _ _ _ _ _ (fun a ha => array_unit_zero _ a ?_))
  intro he
  have hr := Block.near_iff.mp (Block.cell_near (by positivity : 0 < (2:ℕ)^k)
    ((2^k:ℕ) • site i.1.1) (d := a.1 - (2^k:ℕ) • site i.1.1)
    (ha.trans (by omega)))
  rw [add_sub_cancel,anchor_cell (by positivity)] at hr
  rw [coarse_center,fine_center he,dist_comm] at hfar
  exact (not_le.mpr hfar) ((dist_project N T _ _).trans (by exact_mod_cast hr))

end KS.Flat
