import KSRefinement.BoxFields

/-!
# Equality of the hard map and its entries in the common interior

The same four-cell bound works for the nonlinear constraint and its
derivative at any two exactly matching coordinate arrays.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Cube Axial ShellChart Decay
open scoped Classical Matrix

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ}

theorem Agrees.background (h : Agrees z y R B V) (hz : Fits N T R) (he : Matches z y R x w)
    (a : Edge) (ha : (size (cell (2^k) a.1):ℝ) ≤ R) :
    Binary.translate ((2^k:ℕ) • site z) (Flat.background N T k B x) a =
      Binary.translate ((2^k:ℕ) • site y) (Flat.background M P k V w) a := by
  rw [Flat.background,Flat.background,← realize_move (by positivity : 0 < (2:ℕ)^k),
    ← realize_move (by positivity : 0 < (2:ℕ)^k)]
  simp only [realize,he.array hz a ha,reference,h (cell (2^k) a.1,a.2) ha]

omit [NeZero N] [NeZero T] [NeZero M] [NeZero P] in
theorem cell_reach {v : Site} (hv : (size v:ℝ)+4 ≤ R) {u : Site}
    (hu : size (u - (2^k:ℕ) • v) ≤ 3*(2^k-1)) :
    (size (cell (2^k) u):ℝ) ≤ R := by
  have hh := Block.near_iff.mp (Block.cell_near (by positivity : 0 < (2:ℕ)^k)
    ((2^k:ℕ) • v) (d := u - (2^k:ℕ) • v) (hu.trans (by omega)))
  rw [add_sub_cancel,anchor_cell (by positivity)] at hh
  have hb := size_add (cell (2^k) u-v) v
  rw [sub_add_cancel] at hb
  have hk : size (cell (2^k) u) ≤ size v + 4 := by omega
  exact (by exact_mod_cast hk : (size (cell (2^k) u):ℝ) ≤ (size v:ℝ)+4).trans hv

theorem Agrees.constraint (h : Agrees z y R B V) (hz : Fits N T R) (he : Matches z y R x w)
    (a : Edge) (ha : (size a.1:ℝ)+4 ≤ R) :
    moveBy (site z) (Cube.constraint k B (Flat.array x)) a =
      moveBy (site y) (Cube.constraint k V (Flat.array w)) a := by
  have hr : Binary.raw^[k] (Binary.translate ((2^k:ℕ) • site z) (Flat.background N T k B x)) a =
      Binary.raw^[k] (Binary.translate ((2^k:ℕ) • site y) (Flat.background M P k V w)) a := by
    apply Binary.iterate_reach Binary.raw_reach
    exact fun b hb => h.background hz he b (cell_reach ha hb)
  rw [← constraint_move,← constraint_move,Cube.constraint,Cube.constraint,
    realize_move (by positivity),realize_move (by positivity),h a (by linarith)]
  rw [Flat.background,Flat.background] at hr
  rw [hr]

theorem hard_lift (hb : Repeats N T B) (x : Source N T k → ℝ)
    (z : Point N T) (v : Site) (i c : Fin 3) :
    Flat.hard N T k B x ((z + project N T v,i),c) =
      moveBy (site z) (Cube.constraint k B (Flat.array x)) (v,i) c := by
  have hp : PeriodicCoords (N*2^k) (T*2^k) (Flat.array x) := inflate_period _
  have he : project N T (site (z + project N T v)) = project N T (site z+v) := by
    rw [project_add,project_site,project_site]
  exact congrFun (constraint_period hb hp _ _ he i) c

theorem Agrees.hard (h : Agrees z y R B V) (hz : Fits N T R) (he : Matches z y R x w)
    (hb : Repeats N T B) (hv : Repeats M P V) (i : Target N T)
    (hi : dist (Flat.position z) (coarsePos N T i)+4 ≤ R) :
    Flat.hard N T k B x i = Flat.hard M P k V w (copyTarget z y i) := by
  rcases i with ⟨⟨a,i⟩,c⟩
  let v := signedSite (a-z)
  have hu : (size v:ℝ)+4 ≤ R := by rw [show (size v:ℝ) = _ from signed_dist _ _]; exact hi
  have hx : z + project N T v = a := by rw [show project N T v = _ from project_signed _,add_sub_cancel]
  have hl := hard_lift hb x z v i c
  rw [hx] at hl
  exact hl.trans ((congrFun (h.constraint hz he (v,i) hu) c).trans (hard_lift hv w y v i c).symm)

theorem Matches.line (h : Matches z y R x w) (hy : Fits M P R) (j : Source N T k)
    (hj : dist (Flat.position z) (finePos N T k j) ≤ R) (t : ℝ) :
    Matches z y R (x+t • unit j) (w+t • unit (copyAxis k z y j)) := by
  intro i hi
  simp only [Pi.add_apply,Pi.smul_apply,h i hi,unit_axis hy hj hi]

theorem Agrees.entry (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (he : Matches z y R x w) (hb : Repeats N T B) (hv : Repeats M P V)
    (i : Target N T) (hi : dist (Flat.position z) (coarsePos N T i)+4 ≤ R)
    (j : Source N T k) (hj : dist (Flat.position z) (finePos N T k j) ≤ R)
    (hx : DifferentiableAt ℝ (Flat.hard N T k B) x)
    (hw : DifferentiableAt ℝ (Flat.hard M P k V) w) :
    hardMatrix N T k B x i j =
      hardMatrix M P k V w (copyTarget z y i) (copyAxis k z y j) := by
  rw [hardMatrix_entry hx,hardMatrix_entry hw,variation,variation]
  apply congrArg (fun f : ℝ → ℝ => deriv f 0)
  funext t
  rw [← array_line,← array_line]
  exact h.hard hz (he.line hy j hj t) hb hv i hi

end KS.Tile.Box
