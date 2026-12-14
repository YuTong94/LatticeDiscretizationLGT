import KSRefinement.AxialWalk

/-!
# Actual rooted coordinates on the SU(2) covering lattice

Positions in a tree path are offsets from the assigned root. All three
segments use coordinates in their fixed order. The tree transformation
is an actual gauge transformation and has identity links on the tree.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover

abbrev Frame := Site → SU2

def gauge (g : Frame) (U : Links) : Links :=
  fun e => g e.1 * U e * (g (step e.1 e.2))⁻¹

def path (z : Site) (U : Links) (x : Site) :=
  walk (x 0) (fun i => U (z + point i 0 0,0)) *
  walk (x 1) (fun i => U (z + point (x 0) i 0,1)) *
  walk (x 2) (fun i => U (z + point (x 0) (x 1) i,2))

def loop (z : Site) (U : Links) (e : Edge) :=
  path z U e.1 * U (shift z e) * (path z U (step e.1 e.2))⁻¹

theorem path_at (z : Site) (U : Links) (a b c : ℤ) :
    path z U (point a b c) =
      walk a (fun i => U (z + point i 0 0,0)) *
      walk b (fun i => U (z + point a i 0,1)) *
      walk c (fun i => U (z + point a b i,2)) := rfl

@[simp] theorem path_zero (z : Site) (U : Links) : path z U 0 = 1 := by simp [path]

theorem path_gauge (z : Site) (g : Frame) (U : Links) (x : Site) :
    path z (gauge g U) x = g z * path z U x * (g (z+x))⁻¹ := by
  rw [← point_eta x]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  rw [path_at,path_at]
  have h₀ := walk_frame a (fun i => U (z + point i 0 0,0)) (fun i => g (z + point i 0 0))
  have h₁ := walk_frame b (fun i => U (z + point a i 0,1)) (fun i => g (z + point a i 0))
  have h₂ := walk_frame c (fun i => U (z + point a b i,2)) (fun i => g (z + point a b i))
  have h : point 0 0 0 = 0 := point_eta 0
  simp only [gauge,← shift_step,step0,step1,step2,h₀,h₁,h₂,h,add_zero]
  group

theorem loop_gauge (z : Site) (g : Frame) (U : Links) (e : Edge) :
    loop z (gauge g U) e = g z * loop z U e * (g z)⁻¹ := by
  rcases e with ⟨x,i⟩
  simp only [loop,path_gauge,shift_apply,gauge,← shift_step]
  group

def treeFrame (z : Site) (U : Links) : Frame := fun y => path z U (y-z)

theorem tree_gauge (z : Site) (U : Links) (e : Edge) :
    gauge (treeFrame z U) U (shift z e) = loop z U e := by
  rcases e with ⟨x,i⟩
  simp only [gauge,shift_apply,treeFrame,← shift_step,add_sub_cancel_left,loop]

theorem tree_identity {e : Edge} (he : onTree e) (z : Site) (U : Links) :
    loop z U e = 1 := by
  rcases e with ⟨x,i⟩
  rcases he with h|⟨h,hz⟩|⟨h,hy,hz⟩
  · change i = 2 at h
    rw [h,← point_eta x]
    simp only [loop,shift_apply,step2,path_at,walk_succ]
    group
  · change i = 1 at h
    change x 2 = 0 at hz
    rw [h,← point_eta x,hz]
    simp only [loop,shift_apply,step1,path_at,walk_succ,walk_zero]
    group
  change i = 0 at h
  change x 1 = 0 at hy
  change x 2 = 0 at hz
  rw [h,← point_eta x,hy,hz]
  simp only [loop,shift_apply,step0,path_at,walk_succ,walk_zero]
  group

end KS.Axial
