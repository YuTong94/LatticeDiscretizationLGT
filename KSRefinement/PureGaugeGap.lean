import KSRefinement.RotatedTrial

/-!
# Uniform gap throughout the periodic orbit of the identity
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
    {A : Interaction S} {g : Frame} {m : ℕ} {w b : ℝ}

theorem rotated_penalty (hA : A.Regular) (hg : Grid.Period N T g)
    (x : Source N T k → ℝ) :
    quad (penalty N T k A m (Axial.gauge g 1) w) (spin (fineFrame N T k g) x) =
      quad (penalty N T k A m 1 w) x := by
  obtain ⟨r,_,hr,_,h⟩ := jacobian_rows k
  have hd := (h N T 1 (identity_flat.weaken hr.le) 0 (by simpa using hr.le)).1
  have he := (h N T (Axial.gauge g 1) ((identity_flat.gauge g).weaken hr.le)
    0 (by simpa using hr.le)).1
  rw [penalty,penalty,penalized_quad,penalized_quad,rotated_hessian A hA m hg,
    base_spin hg hd he,spin_mass]

theorem rotate_penalty_gap (hA : A.Regular) (hg : Grid.Period N T g)
    (h : Gap b (penalty N T k A m 1 w)) :
    Gap b (penalty N T k A m (Axial.gauge g 1) w) := by
  intro x
  have he := rotated_penalty (m := m) (w := w) hA hg (spin (fineFrame N T k g)⁻¹ x)
  rw [spin_right] at he
  have hl := h (spin (fineFrame N T k g)⁻¹ x)
  rw [spin_mass] at hl
  exact hl.trans_eq he.symm

theorem pure_penalty (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ w e : ℝ, 0 < w ∧ 0 < e ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m g,
      Grid.Period N T g → Gap e (penalty N T k A m (Axial.gauge g 1) w) := by
  obtain ⟨w,e,hw,he,h⟩ := penalty_gap A hA k
  exact ⟨w,e,hw,he,fun N T _ _ m _ hg => rotate_penalty_gap hA hg (h N T m)⟩

theorem pure_reference (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ e : ℝ, 0 < e ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m g,
      Grid.Period N T g → Gap e
        (referenceHessian N T k (Axial.gauge g 1) (freeEnergy A m 0 (Axial.gauge g 1))) := by
  obtain ⟨_,e,_,he,h⟩ := pure_penalty A hA k
  obtain ⟨_,_,_,_,hr,_,_,_,_,hc⟩ := hard_chart k
  refine ⟨min e 1,lt_min he one_pos,?_⟩
  intro N T _ _ m g hg
  have hs := hc N T _ (pure_repeats hg) ((identity_flat.gauge g).weaken hr.le)
  exact hs.reference_gap (h N T m g hg)

end KS.Flat
