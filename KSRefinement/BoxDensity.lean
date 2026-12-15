import KSRefinement.ShellSolutionTransfer

/-!
# Comparing fine interaction densities

A fine site is lifted at its nearest coarse displacement with the same
residue. The tail of the interaction is removed on both tori using the
same tensor, so all remaining terms agree exactly in the common box.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay Real Trial Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R μ t D : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ}

def placeMap (k : ℕ) (z : Point N T) (y : Point M P) (hz : Fits N T R) (hy : Fits M P R) :
    BoxMap (rootPos N T k) (rootPos M P k) (Flat.position z) (Flat.position y) R where
  send := copyFine k z y
  back := copyFine k y z
  radial i hi := by
    change dist _ (Flat.position (coarseRoot M P k (copyFine k z y i))) = _
    rw [(copyFine_parts ..).1]
    exact copy_dist hy hi _
  reverse i hi := by
    change dist _ (Flat.position (coarseRoot N T k (copyFine k y z i))) = _
    rw [(copyFine_parts ..).1]
    exact copy_dist hz hi _
  left i hi := copyFine_back hy i hi _
  right i hi := copyFine_back hz i hi _

def relative (k : ℕ) (z : Point N T) (i : SmallPoint N T k) :=
  (2^k:ℕ) • signedSite (coarseRoot N T k i-z) + residueAt k i

omit [NeZero N] [NeZero T] in
theorem relative_size (z : Point N T) (i : SmallPoint N T k) :
    (size (cell (2^k) (relative k z i)):ℝ) = dist (Flat.position z) (rootPos N T k i) := by
  rw [relative,cell_add (by positivity),residue_cell,add_zero,signed_dist]
  rfl

theorem relative_place (z : Point N T) (i : SmallPoint N T k) :
    fineSite k z (relative k z i) = i := by
  have he : place k z (relative k z i) = place k (coarseRoot N T k i) (residueAt k i) := by
    have hh : project N T (site z + signedSite (coarseRoot N T k i-z)) = coarseRoot N T k i := by
      rw [project_add,project_site,project_signed,add_sub_cancel]
    rw [place,relative,← add_assoc,← smul_add,project_add,place,project_add,
      same_scale (hh.trans (project_site _).symm)]
  exact he.trans (place_self _)

omit [NeZero N] [NeZero T] in
theorem clipped_period (hb : Repeats N T B) (x : Source N T k → ℝ) :
    Repeats (N*2^k) (T*2^k) (clipped N T k B x) := by
  have hz : PeriodicCoords (N*2^k) (T*2^k) (Flat.array x) := inflate_period _
  intro a b h i
  simp only [clipped,hz _ _ h,ref_period (by positivity : 0 < (2:ℕ)^k) hb _ _ h]

theorem scaled_move (v : Jets) (μ t : ℝ) (a b : Site) (B : Links) :
    scaledRoot μ t v a (Binary.translate b B) = scaledRoot μ t v (b+a) B := by
  simp only [scaledRoot,Axial.density,series,summand,iter,Axial.monomial,Axial.color,
    SlabTime.move_loop]

theorem root_place (hb : Repeats N T B) (x : Source N T k → ℝ)
    (v : Jets) (μ t : ℝ) (z : Point N T) (a : Site) :
    clippedRoot N T k μ t v B (fineSite k z a) x =
      scaledRoot μ t v a (Binary.translate ((2^k:ℕ) • site z) (clipped N T k B x)) := by
  rw [clippedRoot,scaled_move]
  exact root_periodic (clipped_period hb x) _ _ _ _ _ (project_site _)

theorem Agrees.clipped (h : Agrees z y R B V) (hz : Fits N T R) (he : Matches z y R x w)
    (a : Edge) (ha : (size (cell (2^k) a.1):ℝ) ≤ R) :
    Binary.translate ((2^k:ℕ) • site z) (Flat.clipped N T k B x) a =
      Binary.translate ((2^k:ℕ) • site y) (Flat.clipped M P k V w) a := by
  have hx := he.array hz a ha
  have hb := h (cell (2^k) a.1,a.2) ha
  rcases a with ⟨u,i⟩
  simp only [moveBy,Binary.translate,shift_apply] at hx hb
  simp only [Flat.clipped,Binary.translate,shift_apply,hx,reference,crosses,
    Flat.offset_add,Flat.cell_add (by positivity : 0 < (2:ℕ)^k),hb]

theorem Agrees.truncate (h : Agrees z y R B V) (hz : Fits N T R)
    (hb : Repeats N T B) (hv : Repeats M P V) (i : SmallPoint N T k)
    (hi : dist (Flat.position z) (rootPos N T k i) ≤ R)
    {v : Jets} (hμ : 0 < μ) (hd : ∀ d, ‖v d‖ ≤ D) :
    ∃ u : Jets, (∀ d, ‖u d‖ ≤ D * (exp (μ/2) *
      exp (-(μ/2) * (R - dist (Flat.position z) (rootPos N T k i))))) ∧
    ∀ (t : ℝ) (x : Source N T k → ℝ) (w : Source M P k → ℝ), Matches z y R x w →
      clippedRoot N T k μ t v B i x - clippedRoot N T k (μ/2) t u B i x =
      clippedRoot M P k μ t v V (copyFine k z y i) w -
        clippedRoot M P k (μ/2) t u V (copyFine k z y i) w := by
  let a := relative k z i
  obtain ⟨u,hu,ht⟩ := root_tail hμ (R - dist (Flat.position z) (rootPos N T k i)) hd
  refine ⟨u,hu,?_⟩
  intro t x w he
  have hx : fineSite k z a = i := relative_place z i
  have hw : copyFine k z y i = fineSite k y a := by
    have hh := copyFine_origin (k := k) (v := a) hz z y ((relative_size z i).trans_le hi)
    rwa [hx] at hh
  rw [hw,← hx,root_place hb,root_place hb,root_place hv,root_place hv]
  apply ht
  intro e hd'
  apply h.clipped hz he
  have hs := size_add (cell (2^k) e.1 - cell (2^k) a) (cell (2^k) a)
  rw [sub_add_cancel] at hs
  have hh := hs.trans (Nat.add_le_add_right (cell_dist (by positivity) _ _) _)
  have hl : (size (cell (2^k) e.1):ℝ) ≤ (size (e.1-a):ℝ) + (size (cell (2^k) a):ℝ) :=
    by exact_mod_cast hh
  exact hl.trans (by rw [show (size (cell (2^k) a):ℝ) = _ from relative_size z i]; linarith)

end KS.Tile.Box
