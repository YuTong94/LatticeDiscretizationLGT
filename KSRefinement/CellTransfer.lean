import KSRefinement.OutputComparison
import KSRefinement.PatchFrame
import KSRefinement.FlatCovariance

/-!
# Copying a box between periodic lattices

Use the shortest signed displacement from the anchor. The transfer is
an inverse on the box when twice its radius is less than both periods.
Fine coordinates retain their complete offset within the coarse cube.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay
open scoped Classical

variable {N T M P k : ℕ} {z x : Point N T} {y : Point M P} {R : ℝ}

def Fits (N T : ℕ) (R : ℝ) := 2*R < (N:ℝ) ∧ 2*R < (T:ℝ)

theorem Fits.lower (h : Fits N T R) {r : ℝ} (hr : r ≤ R) : Fits N T r :=
  ⟨(mul_le_mul_of_nonneg_left hr zero_le_two).trans_lt h.1,
    (mul_le_mul_of_nonneg_left hr zero_le_two).trans_lt h.2⟩

theorem signed_dist (x z : Point N T) :
    (size (signedSite (x-z)):ℝ) = dist (Flat.position z) (Flat.position x) := by
  rw [dist_comm]
  let a := (x.1-z.1).valMinAbs.natAbs
  let b := (x.2.1-z.2.1).valMinAbs.natAbs
  let c := (x.2.2-z.2.2).valMinAbs.natAbs
  have he : size (signedSite (x-z)) = max a (max b c) := by
    refine le_antisymm (point_le (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..))) ?_
    exact max_le (coord_le (signedSite (x-z)) 0) (max_le (coord_le (signedSite (x-z)) 1) (coord_le (signedSite (x-z)) 2))
  rw [he,Nat.cast_max,Nat.cast_max]
  rfl

def copy (z : Point N T) (y : Point M P) (x : Point N T) :=
  y + project M P (signedSite (x-z))

theorem copy_center (z : Point N T) (y : Point M P) : copy z y z = y := by
  rw [copy,sub_self]
  have he : signedSite (0 : Point N T) = 0 := by
    funext i
    fin_cases i <;> simp [signedSite,point]
  simp [he,project]

variable [NeZero N] [NeZero T] [NeZero M] [NeZero P]

theorem signed_of_size (h : Fits N T R) {v : Site} (hv : (size v:ℝ) ≤ R) :
    signedSite (project N T v) = v := by
  have hn : 2*(size v:ℝ) < N := (mul_le_mul_of_nonneg_left hv zero_le_two).trans_lt h.1
  have ht : 2*(size v:ℝ) < T := (mul_le_mul_of_nonneg_left hv zero_le_two).trans_lt h.2
  exact signed_small (by exact_mod_cast hn) (by exact_mod_cast ht) le_rfl

omit [NeZero N] [NeZero T] in
theorem copy_signed (h : Fits M P R) (hx : dist (Flat.position z) (Flat.position x) ≤ R)
    (y : Point M P) : signedSite (copy z y x-y) = signedSite (x-z) := by
  rw [copy,add_sub_cancel_left]
  exact signed_of_size h ((signed_dist x z).trans_le hx)

omit [NeZero N] [NeZero T] in
theorem copy_dist (h : Fits M P R) (hx : dist (Flat.position z) (Flat.position x) ≤ R)
    (y : Point M P) : dist (Flat.position y) (Flat.position (copy z y x)) =
      dist (Flat.position z) (Flat.position x) := by
  rw [← signed_dist,← signed_dist,copy_signed h hx]

omit [NeZero N] [NeZero T] in
theorem copy_back (h : Fits M P R) (hx : dist (Flat.position z) (Flat.position x) ≤ R)
    (y : Point M P) : copy y z (copy z y x) = x := by
  rw [copy,copy_signed h hx,project_signed,add_sub_cancel]

omit [NeZero N] [NeZero T] in
theorem copy_eq_center (h : Fits M P R) (hx : dist (Flat.position z) (Flat.position x) ≤ R)
    (y : Point M P) : copy z y x = y ↔ x = z := by
  constructor
  · intro e
    rw [← copy_back h hx y,e,copy_center]
  rintro rfl
  exact copy_center _ _

abbrev SmallPoint (N T k : ℕ) := Point (N*2^k) (T*2^k)

def residueAt (k : ℕ) (i : SmallPoint N T k) := offset (2^k) (site i)

def place (k : ℕ) (x : Point N T) (v : Site) : SmallPoint N T k :=
  project _ _ ((2^k:ℕ) • site x + v)

theorem place_split (k : ℕ) (x : Point N T) (v : Site) :
    coarseRoot N T k (place k x v) = x + project N T (cell (2^k) v) ∧
      residueAt k (place k x v) = offset (2^k) v := by
  have he := Cube.split (by positivity : 0 < (2:ℕ)^k)
    (show project (N*2^k) (T*2^k) (site (place k x v)) =
      project _ _ ((2^k:ℕ) • site x + v) from project_site _)
  rw [cell_add (by positivity : 0 < (2:ℕ)^k),project_add,project_site,offset_add] at he
  exact he

omit [NeZero N] [NeZero T] in
theorem residue_cell (i : SmallPoint N T k) : cell (2^k) (residueAt k i) = 0 := by
  have hh := cell_add (by positivity : 0 < (2:ℕ)^k) (cell (2^k) (site i)) (residueAt k i)
  rw [show (2^k:ℕ) • cell (2^k) (site i) + residueAt k i = site i from origin_add ..] at hh
  exact (add_left_cancel ((add_zero _).trans hh)).symm

omit [NeZero N] [NeZero T] in
theorem residue_offset (i : SmallPoint N T k) : offset (2^k) (residueAt k i) = residueAt k i := by
  rw [← Cube.residue,Cube.origin,residue_cell,smul_zero,sub_zero]

theorem place_self (i : SmallPoint N T k) :
    place k (coarseRoot N T k i) (residueAt k i) = i := by
  have he := same_scale (project_site (coarseRoot N T k i)) (2^k)
  rw [place,project_add,he]
  change project _ _ ((2^k:ℕ) • cell (2^k) (site i)) + project _ _ (offset (2^k) (site i)) = i
  rw [← project_add,← Cube.origin,origin_add,project_site]

def copyFine (k : ℕ) (z : Point N T) (y : Point M P) (i : SmallPoint N T k) :=
  place k (copy z y (coarseRoot N T k i)) (residueAt k i)

omit [NeZero N] [NeZero T] in
theorem copyFine_parts (k : ℕ) (z : Point N T) (y : Point M P) (i : SmallPoint N T k) :
    coarseRoot M P k (copyFine k z y i) = copy z y (coarseRoot N T k i) ∧
      residueAt k (copyFine k z y i) = residueAt k i := by
  have he := place_split k (copy z y (coarseRoot N T k i)) (residueAt k i)
  simpa only [residue_cell,residue_offset,show project M P 0 = 0 by simp [project],add_zero] using! he

theorem copyFine_back (h : Fits M P R) (i : SmallPoint N T k)
    (hi : dist (Flat.position z) (rootPos N T k i) ≤ R) (y : Point M P) :
    copyFine k y z (copyFine k z y i) = i := by
  obtain ⟨hp,hr⟩ := copyFine_parts k z y i
  rw [copyFine,hp,hr,copy_back (x := coarseRoot N T k i) h hi,place_self]

end KS.Tile.Box
