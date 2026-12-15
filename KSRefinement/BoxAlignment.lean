import KSRefinement.CellTransfer

/-!
# Canonical identification of axes and sites in a common lattice box

The retained positions are reversible, including all directions and colors
on the free bonds. The tree predicate is determined by the cube residue.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay
open scoped Classical

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}

omit [NeZero N] [NeZero T] in
def copyFree (k : ℕ) (z : Point N T) (y : Point M P) (i : Fine N T k) : Fine M P k :=
  ⟨(copyFine k z y i.val.1,i.val.2),by
    have he := (copyFine_parts k z y i.val.1).2
    unfold residueAt at he
    simp only [isTree,Cube.Tree,crosses,he]
    exact i.property⟩

def copyAxis (k : ℕ) (z : Point N T) (y : Point M P) (i : Source N T k) : Source M P k :=
  (copyFree k z y i.1,i.2)

def copyTarget (z : Point N T) (y : Point M P) (i : Target N T) : Target M P :=
  ((copy z y i.1.1,i.1.2),i.2)

def copyRoot (k : ℕ) (z : Point N T) (y : Point M P) : TiltRoot N T k → TiltRoot M P k :=
  Sum.map (copyAxis k z y) (Sum.map (copyFree k z y) (copyFine k z y))

omit [NeZero N] [NeZero T] in
theorem pairRoot_copy (z : Point N T) (y : Point M P) (i : Source N T k) :
    pairRoot M P k (copyAxis k z y i) = copy z y (pairRoot N T k i) :=
  (copyFine_parts _ _ _ _).1

omit [NeZero N] [NeZero T] in
theorem tiltRoot_copy (z : Point N T) (y : Point M P) (i : TiltRoot N T k) :
    tiltRoot M P k (copyRoot k z y i) = copy z y (tiltRoot N T k i) := by
  rcases i with i|i|i
  · exact pairRoot_copy z y i
  · exact pairRoot_copy z y (i,0)
  exact (copyFine_parts _ _ _ i).1

omit [NeZero N] [NeZero T] in
theorem axis_dist (hy : Fits M P R) (i : Source N T k)
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R) (y : Point M P) :
    dist (Flat.position y) (finePos M P k (copyAxis k z y i)) =
      dist (Flat.position z) (finePos N T k i) := by
  change dist _ (Flat.position (pairRoot M P k _)) = _
  rw [pairRoot_copy]
  exact copy_dist hy hi y

omit [NeZero N] [NeZero T] in
theorem axis_center (hy : Fits M P R) (i : Source N T k)
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R) (y : Point M P) :
    pairRoot N T k i = z ↔ pairRoot M P k (copyAxis k z y i) = y := by
  rw [pairRoot_copy]
  exact (copy_eq_center hy hi y).symm

theorem root_dist (hy : Fits M P R) (i : TiltRoot N T k)
    (hi : dist (Flat.position z) (tiltPos N T k i) ≤ R) (y : Point M P) :
    dist (Flat.position y) (tiltPos M P k (copyRoot k z y i)) =
      dist (Flat.position z) (tiltPos N T k i) := by
  rw [← tiltRoot_pos] at hi
  rw [← tiltRoot_pos,tiltRoot_copy,← tiltRoot_pos,copy_dist hy hi]

theorem root_center (hy : Fits M P R) (i : TiltRoot N T k)
    (hi : dist (Flat.position z) (tiltPos N T k i) ≤ R) (y : Point M P) :
    tiltRoot N T k i = z ↔ tiltRoot M P k (copyRoot k z y i) = y := by
  rw [← tiltRoot_pos] at hi
  rw [tiltRoot_copy]
  exact (copy_eq_center hy hi y).symm

theorem axis_back (hy : Fits M P R) (i : Source N T k)
    (hi : dist (Flat.position z) (finePos N T k i) ≤ R) (y : Point M P) :
    copyAxis k y z (copyAxis k z y i) = i :=
  Prod.ext (Subtype.ext (Prod.ext (copyFine_back hy i.1.val.1 hi y) rfl)) rfl

theorem root_back (hy : Fits M P R) (i : TiltRoot N T k)
    (hi : dist (Flat.position z) (tiltPos N T k i) ≤ R) (y : Point M P) :
    copyRoot k y z (copyRoot k z y i) = i := by
  rcases i with i|i|i
  · exact congrArg Sum.inl (axis_back hy i hi y)
  · exact congrArg Sum.inr (congrArg Sum.inl (congrArg Prod.fst (axis_back hy (i,0) hi y)))
  exact congrArg Sum.inr (congrArg Sum.inr (copyFine_back hy i hi y))

def axes (k : ℕ) (z : Point N T) (y : Point M P) (hz : Fits N T R) (hy : Fits M P R) :
    LocalAxis k z R ≃ LocalAxis k y R where
  toFun i := ⟨copyAxis k z y i.val,(axis_dist hy i.val i.property y).trans_le i.property⟩
  invFun i := ⟨copyAxis k y z i.val,(axis_dist hz i.val i.property z).trans_le i.property⟩
  left_inv i := Subtype.ext (axis_back hy i.val i.property y)
  right_inv i := Subtype.ext (axis_back hz i.val i.property z)

def roots (k : ℕ) (z : Point N T) (y : Point M P)
    (hz : Fits N T (2*R)) (hy : Fits M P (2*R)) :
    LocalRoot k z R ≃ LocalRoot k y R where
  toFun i := ⟨copyRoot k z y i.val,(root_dist hy i.val i.property y).trans_le i.property⟩
  invFun i := ⟨copyRoot k y z i.val,(root_dist hz i.val i.property z).trans_le i.property⟩
  left_inv i := Subtype.ext (root_back hy i.val i.property y)
  right_inv i := Subtype.ext (root_back hz i.val i.property z)

def alignment (k : ℕ) (z : Point N T) (y : Point M P) (hr : 0 ≤ R)
    (hz : Fits N T (2*R)) (hy : Fits M P (2*R)) : Alignment k z y R where
  axis := axes k z y (hz.lower (by linarith)) (hy.lower (by linarith))
  roots := roots k z y hz hy
  center i := axis_center (hy.lower (by linarith : R ≤ 2*R)) i.val i.property y

theorem alignment_centered (k : ℕ) (z : Point N T) (y : Point M P) (hr : 0 ≤ R)
    (hz : Fits N T (2*R)) (hy : Fits M P (2*R)) :
    (alignment k z y hr hz hy).centered :=
  fun i => root_center hy i.val i.property y

theorem alignment_rel (k : ℕ) (z : Point N T) (y : Point M P) (hr : 0 ≤ R)
    (hz : Fits N T (2*R)) (hy : Fits M P (2*R)) (i : Source N T k) (j : Source M P k) :
    (alignment k z y hr hz hy).rel i j ↔
      dist (Flat.position z) (finePos N T k i) ≤ R ∧ copyAxis k z y i = j := by
  constructor
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨a.property,rfl⟩
  rintro ⟨hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl,rfl⟩

end KS.Tile.Box
