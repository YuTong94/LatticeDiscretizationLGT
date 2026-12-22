import KSRefinement.BoxCoordinates
import KSRefinement.BoxMatrix

/-!
# Matching local fields on the common cover

The unwrapped displacement is independent of the periods. A free
coordinate copied between cubes therefore affects precisely the same
bonds in the matching region, including copies across a periodic seam.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay
open scoped Classical Matrix

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ}

def fineMap (k : ℕ) (z : Point N T) (y : Point M P) (hz : Fits N T R) (hy : Fits M P R) :
    BoxMap (finePos N T k) (finePos M P k) (Flat.position z) (Flat.position y) R :=
  ⟨copyAxis k z y,copyAxis k y z,fun i hi => axis_dist hy i hi _,
    fun i hi => axis_dist hz i hi _,fun i hi => axis_back hy i hi _,
    fun i hi => axis_back hz i hi _⟩

def coarseMap (z : Point N T) (y : Point M P) (hz : Fits N T R) (hy : Fits M P R) :
    BoxMap (coarsePos N T) (coarsePos M P) (Flat.position z) (Flat.position y) R :=
  ⟨copyTarget z y,copyTarget y z,fun i hi => target_dist hy i hi _,
    fun i hi => target_dist hz i hi _,fun i hi => target_back hy i hi _,
    fun i hi => target_back hz i hi _⟩

def Agrees (z : Point N T) (y : Point M P) (R : ℝ) (B V : Links) :=
  ∀ a : Edge, (size a.1:ℝ) ≤ R → Binary.translate (site z) B a = Binary.translate (site y) V a

def Matches (z : Point N T) (y : Point M P) (R : ℝ)
    (x : Source N T k → ℝ) (w : Source M P k → ℝ) :=
  ∀ i, dist (Flat.position z) (finePos N T k i) ≤ R → x i = w (copyAxis k z y i)

omit [NeZero M] [NeZero P] in
theorem copy_origin (hz : Fits N T R) (z : Point N T) (y : Point M P) {v : Site}
    (hv : (size v:ℝ) ≤ R) :
    copy z y (project N T (site z+v)) = y + project M P v := by
  rw [copy,project_add,project_site,add_sub_cancel_left,signed_of_size hz hv]

def fineSite (k : ℕ) (z : Point N T) (v : Site) : SmallPoint N T k :=
  project _ _ ((2^k:ℕ) • site z + v)

theorem fineSite_dist (k : ℕ) (z : Point N T) (v : Site) :
    dist (Flat.position z) (rootPos N T k (fineSite k z v)) ≤ (size (cell (2^k) v):ℝ) := by
  change dist _ (Flat.position (coarseRoot N T k (place k z v))) ≤ _
  rw [(place_split k z v).1,dist_comm]
  have h := dist_project N T (site z+cell (2^k) v) (site z)
  rwa [project_add,project_site,add_sub_cancel_left] at h

theorem copyFine_origin (hz : Fits N T R) (z : Point N T) (y : Point M P) {v : Site}
    (hv : (size (cell (2^k) v):ℝ) ≤ R) :
    copyFine k z y (fineSite k z v) = fineSite k y v := by
  change copyFine k z y (place k z v) = place k y v
  have he := place_split k z v
  rw [copyFine,he.1,he.2,copy,add_sub_cancel_left,signed_of_size hz hv]
  have hh := place_self (place k y v)
  rwa [(place_split k y v).1,(place_split k y v).2] at hh

theorem tree_fine (k : ℕ) (z : Point N T) (v : Site) (i : Fin 3) :
    isTree (2^k) (fineSite k z v,i) ↔ Cube.Tree (2^k) (v,i) := by
  have he := (place_split k z v).2
  unfold residueAt place at he
  simp only [isTree,Cube.Tree,crosses,fineSite,he]

variable {x : Source N T k → ℝ} {w : Source M P k → ℝ}

theorem Matches.array (h : Matches z y R x w) (hz : Fits N T R)
    (a : Edge) (ha : (size (cell (2^k) a.1):ℝ) ≤ R) :
    moveBy ((2^k:ℕ) • site z) (Flat.array x) a =
      moveBy ((2^k:ℕ) • site y) (Flat.array w) a := by
  rcases a with ⟨v,i⟩
  change (size (cell (2^k) v):ℝ) ≤ R at ha
  have ht := (tree_fine k z v i).trans (tree_fine k y v i).symm
  by_cases he : isTree (2^k) (fineSite k z v,i)
  · simp only [moveBy,Flat.array,inflate,shift_apply]
    have he' := ht.mp he
    unfold fineSite at he he'
    erw [dite_eq_left he,dite_eq_left he']
  have he' := mt ht.mpr he
  let a : Fine N T k := ⟨(fineSite k z v,i),he⟩
  let b : Fine M P k := ⟨(fineSite k y v,i),he'⟩
  have hb : copyFree k z y a = b := Subtype.ext (Prod.ext (copyFine_origin hz z y ha) rfl)
  simp only [moveBy,Flat.array,inflate,shift_apply]
  unfold fineSite at he he'
  erw [dite_eq_right he,dite_eq_right he']
  funext c
  have hc := h (a,c) ((fineSite_dist k z v).trans ha)
  simp only [copyAxis,hb] at hc
  exact hc

end KS.Tile.Box
