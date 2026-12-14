import KSRefinement.SignedLine

/-!
# Linearized rooted tree coordinates on the three-dimensional cover

Use the coordinate order 0, 1, 2, and store positive edges. The linear
tree coordinate is the circulation around the edge closed by its two
root paths. A coordinate-ordered tree needs at most two plaquette strips
to fill this loop. There is no shortest-period or small-field hypothesis.
-/

noncomputable section
namespace KS.Cover
open Finset

abbrev Site := Fin 3 → ℤ
abbrev Edge := Site × Fin 3
abbrev Face := Site × Fin 3 × Fin 3
abbrev Field := Edge → ℝ

def point (a b c : ℤ) : Site := ![a,b,c]

theorem point_eta (x : Site) : point (x 0) (x 1) (x 2) = x := by
  funext i
  fin_cases i <;> rfl

def step (x : Site) (i : Fin 3) : Site := x + Pi.single i 1

@[simp] theorem step0 (a b c : ℤ) : step (point a b c) 0 = point (a+1) b c := by
  funext i
  fin_cases i <;> norm_num [step,point,Pi.single_apply]

@[simp] theorem step1 (a b c : ℤ) : step (point a b c) 1 = point a (b+1) c := by
  funext i
  fin_cases i <;> norm_num [step,point,Pi.single_apply]

@[simp] theorem step2 (a b c : ℤ) : step (point a b c) 2 = point a b (c+1) := by
  funext i
  fin_cases i <;> norm_num [step,point,Pi.single_apply] <;> decide

def grad (g : Site → ℝ) : Field := fun e => g (step e.1 e.2) - g e.1

def curl (A : Field) (f : Face) : ℝ :=
  A (f.1,f.2.1) + A (step f.1 f.2.1,f.2.2) - A (step f.1 f.2.2,f.2.1) - A (f.1,f.2.2)

theorem curl_grad (g : Site → ℝ) (f : Face) : curl (grad g) f = 0 := by
  simp only [curl,grad,step,add_right_comm f.1 (Pi.single f.2.1 1) (Pi.single f.2.2 1)]
  abel

def path (A : Field) (x : Site) : ℝ :=
  line (x 0) (fun i => A (point i 0 0,0)) +
  line (x 1) (fun i => A (point (x 0) i 0,1)) +
  line (x 2) (fun i => A (point (x 0) (x 1) i,2))

def tree (A : Field) : Field := A - grad (path A)

theorem tree_apply (A : Field) (e : Edge) :
    tree A e = path A e.1 + A e - path A (step e.1 e.2) := by
  simp only [tree,Pi.sub_apply,grad]
  abel

theorem path_at (A : Field) (a b c : ℤ) :
    path A (point a b c) = line a (fun i => A (point i 0 0,0)) +
      line b (fun i => A (point a i 0,1)) + line c (fun i => A (point a b i,2)) := rfl

theorem path_grad (g : Site → ℝ) (x : Site) : path (grad g) x = g x - g 0 := by
  unfold path
  simp only [grad,step0,step1,step2]
  rw [line_diff _ (fun i => g (point i 0 0)),line_diff _ (fun i => g (point (x 0) i 0)),
    line_diff _ (fun i => g (point (x 0) (x 1) i)),point_eta]
  have hz : point 0 0 0 = 0 := by funext i; fin_cases i <;> rfl
  rw [hz]
  abel

theorem tree_grad (g : Site → ℝ) : tree (grad g) = 0 := by
  funext e
  rw [tree_apply,path_grad,path_grad]
  simp only [grad,Pi.zero_apply]
  abel

theorem tree_sub (A B : Field) : tree (A-B) = tree A - tree B := by
  have he (x : Site) : path (A-B) x = path A x - path B x := by
    simp only [path,Pi.sub_apply,line_sub]
    abel
  funext e
  rw [Pi.sub_apply,tree_apply,tree_apply,tree_apply,he,he,Pi.sub_apply]
  abel

theorem tree_tree (A : Field) : tree (tree A) = tree A := by
  change tree (A-grad (path A)) = _
  rw [tree_sub,tree_grad,sub_zero]

theorem tree0 (A : Field) (a b c : ℤ) :
    tree A (point a b c,0) =
      -line b (fun i => curl A (point a i 0,0,1)) -
       line c (fun i => curl A (point a b i,0,2)) := by
  simp only [tree_apply,step0,path_at,line_succ,curl,step1,step2]
  have h := strip b (fun i => A (point a i 0,0))
    (fun i => A (point a i 0,1)) (fun i => A (point (a+1) i 0,1))
  have h' := strip c (fun i => A (point a b i,0))
    (fun i => A (point a b i,2)) (fun i => A (point (a+1) b i,2))
  linear_combination h + h'

theorem tree1 (A : Field) (a b c : ℤ) :
    tree A (point a b c,1) =
      -line c (fun i => curl A (point a b i,1,2)) := by
  simp only [tree_apply,step1,path_at,line_succ,curl,step2]
  have h := strip c (fun i => A (point a b i,1))
    (fun i => A (point a b i,2)) (fun i => A (point a (b+1) i,2))
  linear_combination h

theorem tree2 (A : Field) (a b c : ℤ) : tree A (point a b c,2) = 0 := by
  simp only [tree_apply,step2,path_at,line_succ]
  abel

end KS.Cover
