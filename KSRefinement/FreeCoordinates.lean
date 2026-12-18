import KSRefinement.TreeHaar

/-!
# Scalar coordinates on the free bonds

The lift is zero on the cube trees. Restriction and lift are inverses
on the periodic arrays with these zeros. No dimension on the trees
will enter the real change of variables.
-/
noncomputable section
namespace KS.Cube
open Cover Axial Grid
open scoped Classical

abbrev FreeCoords (N T s : ℕ) := Free N T s → Color

variable {N T s : ℕ}

def inflate (X : FreeCoords N T s) : Coordinates := fun e =>
  let j := (project N T e.1,e.2)
  if h : isTree s j then 0 else X ⟨j,h⟩

def squeeze (N T s : ℕ) (Z : Coordinates) : FreeCoords N T s :=
  fun i => Z (site i.val.1,i.val.2)

def TreeZero (s : ℕ) (Z : Coordinates) := ∀ e, Tree s e → Z e = 0

theorem inflate_period (X : FreeCoords N T s) : PeriodicCoords N T (inflate X) := by
  intro x y h i
  simp only [inflate,h]

theorem inflate_interior {r : ℝ} (hr : 0 < r) (X : FreeCoords N T s)
    (hx : ∀ e, ‖X e‖ < r) : Interior r (inflate X) := by
  intro e
  simp only [inflate]
  split
  · rwa [norm_zero]
  exact hx _

theorem squeeze_interior {r : ℝ} {Z : Coordinates} (hz : Interior r Z) (e : Free N T s) :
    ‖squeeze N T s Z e‖ < r := hz _

variable [NeZero N] [NeZero T]

theorem squeeze_inflate (X : FreeCoords N T s) : squeeze N T s (inflate X) = X := by
  funext e
  simp only [squeeze,inflate,project_site,Prod.mk.eta,dite_eq_right e.2]

theorem inflate_squeeze {Z : Coordinates} (hp : PeriodicCoords N T Z)
    (hz : TreeZero s Z) : inflate (squeeze N T s Z) = Z := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [inflate,squeeze]
  split
  · rename_i h
    exact (hz _ h).symm.trans (hp _ _ (project_site _) _)
  exact hp _ _ (project_site _) _

theorem inflate_tree (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (X : FreeCoords N T s) : TreeZero s (inflate X) := by
  rintro ⟨x,i⟩ hi
  have he : isTree s (project N T x,i) :=
    (isTree_of_project hs hn ht (project_site _) i).mpr hi
  simp only [inflate,dite_eq_left he]

theorem realize_fixed (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (B : Links) (X : FreeCoords N T s) : Fixed s (realize s B (inflate X)) := by
  rintro ⟨x,i⟩ hi
  rw [realize,inflate_tree hs hn ht X _ hi,ref_inside _ _ hi.1,rotate_zero,one_mul]

end KS.Cube
