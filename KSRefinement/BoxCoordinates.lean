import KSRefinement.BoxAlignment

/-!
# Coordinates on corresponding boxes

The matched increments are exactly equal at each corresponding axis of
any larger common box. Componentwise trimming preserves this equality.
The coarse labels have the same matching for the Gram determinant.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay
open scoped Classical

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R r : ℝ}

omit [NeZero N] [NeZero T] in
theorem target_dist (hy : Fits M P R) (i : Target N T)
    (hi : dist (Flat.position z) (coarsePos N T i) ≤ R) (y : Point M P) :
    dist (Flat.position y) (coarsePos M P (copyTarget z y i)) =
      dist (Flat.position z) (coarsePos N T i) :=
  copy_dist hy hi y

omit [NeZero N] [NeZero T] in
theorem target_back (hy : Fits M P R) (i : Target N T)
    (hi : dist (Flat.position z) (coarsePos N T i) ≤ R) (y : Point M P) :
    copyTarget y z (copyTarget z y i) = i :=
  Prod.ext (Prod.ext (copy_back hy hi y) rfl) rfl

abbrev LocalTarget (z : Point N T) (R : ℝ) :=
  Shell.LocalIndex (coarsePos N T) (Flat.position z) R

def targets (z : Point N T) (y : Point M P) (hz : Fits N T R) (hy : Fits M P R) :
    LocalTarget z R ≃ LocalTarget y R where
  toFun i := ⟨copyTarget z y i.val,(target_dist hy i.val i.property y).trans_le i.property⟩
  invFun i := ⟨copyTarget y z i.val,(target_dist hz i.val i.property z).trans_le i.property⟩
  left_inv i := Subtype.ext (target_back hy i.val i.property y)
  right_inv i := Subtype.ext (target_back hz i.val i.property z)

theorem axis_inj (hy : Fits M P R) {i j : Source N T k}
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R)
    (hj : dist (Flat.position z) (finePos N T k j) ≤ R) :
    copyAxis k z y i = copyAxis k z y j ↔ i = j := by
  refine ⟨fun h => ?_,congrArg _⟩
  rw [← axis_back hy i hi y,← axis_back hy j hj y,h]

theorem unit_axis (hy : Fits M P R) {i j : Source N T k}
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R)
    (hj : dist (Flat.position z) (finePos N T k j) ≤ R) :
    unit (copyAxis k z y i) (copyAxis k z y j) = unit i j := by
  simp only [unit,Pi.single_apply,axis_inj hy hj hi]

theorem paired_eq (hr : 0 ≤ r) (hz : Fits N T (2*r)) (hy : Fits M P (2*r))
    (hl : r ≤ R) (hp : Fits M P R) {x : Source N T k → ℝ} {w : Source M P k → ℝ}
    (hw : PairedInputs (alignment k z y hr hz hy).rel x w)
    (i : Source N T k) (hi : dist (Flat.position z) (finePos N T k i) ≤ R) :
    w (copyAxis k z y i) = x i := by
  induction hw with
  | zero => rfl
  | @add x w h j l hj t ih =>
    obtain ⟨ha,rfl⟩ := (alignment_rel _ _ _ _ _ _ _ _).mp hj
    simp only [Pi.add_apply,Pi.smul_apply,ih,unit_axis hp (ha.trans hl) hi]

theorem paired_trim (hr : 0 ≤ r) (hz : Fits N T (2*r)) (hy : Fits M P (2*r))
    (hl : r ≤ R) (hp : Fits M P R) {x : Source N T k → ℝ} {w : Source M P k → ℝ}
    (hw : PairedInputs (alignment k z y hr hz hy).rel x w)
    (u : ℝ) (i : Source N T k) (hi : dist (Flat.position z) (finePos N T k i) ≤ R) :
    trimBox u w (copyAxis k z y i) = trimBox u x i :=
  congrArg (trim u) (paired_eq hr hz hy hl hp hw i hi)

theorem paired_support {x : Source N T k → ℝ} {w : Source M P k → ℝ}
    {b : Alignment k z y r} (hw : PairedInputs b.rel x w) :
    (∀ i, r < dist (Flat.position z) (finePos N T k i) → x i = 0) ∧
      (∀ j, r < dist (Flat.position y) (finePos M P k j) → w j = 0) := by
  induction hw with
  | zero => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | @add x w h i j hij t ih =>
    obtain ⟨hi,hj⟩ := b.within i j hij
    constructor
    · intro a ha
      have he : a ≠ i := fun e => (not_lt.mpr hi) (e ▸ ha)
      simp [ih.1 a ha,unit,Pi.single_apply,he]
    intro a ha
    have he : a ≠ j := fun e => (not_lt.mpr hj) (e ▸ ha)
    simp [ih.2 a ha,unit,Pi.single_apply,he]

end KS.Tile.Box
