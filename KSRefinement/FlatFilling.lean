import KSRefinement.FlatTrees

/-!
# A finite filling for the deviation of a fixed edge

The discrepancy from the lifted endpoint vanishes on exact gradients.
For an edge at a fixed offset we may therefore subtract the gradient
of its global ordered path potential. The resulting real tree cochain
is a finite sum of plaquette strips.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Stencil Finset
open scoped Classical

abbrev Curvature := Face → ℝ

def copy (s : ℕ) (B : Cochain) (e : Edge) :=
  if crosses s e.1 e.2 then B (cell s e.1,e.2) else 0

def error (k : ℕ) (A : Cochain) : Cochain :=
  fix (2^k) A - copy (2^k) (raw^[k] A)

theorem copy_rows (s : ℕ) : Rows (copy s) := by
  intro e
  by_cases h : crosses s e.1 e.2
  · simp only [copy,ite_eq_left h]
    exact Form.read _
  simp only [copy,ite_eq_right h]
  exact Form.zero

theorem error_rows (k : ℕ) : Rows (error k) :=
  fun i => ((fix_rows (2^k)) i).sub (((copy_rows _).comp (raw_rows.iterate k)) i)

theorem copy_grad {s : ℕ} (hs : 0 < s) (g : Site → ℝ) :
    copy s (grad g) = grad (fun x => g (cell s x)) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases h : crosses s x i
  · simp only [copy,ite_eq_left h,grad,across hs h]
  simp only [copy,ite_eq_right h,grad,inside hs h,sub_self]

theorem error_grad (k : ℕ) (g : Site → ℝ) : error k (grad g) = 0 := by
  rw [error,fix_grad,raw_group_grad,copy_grad (by positivity)]
  exact sub_self _

def strips (C : Curvature) (e : Edge) :=
  let x := e.1
  if e.2 = 0 then
    -line (x 1) (fun i => C (point (x 0) i 0,0,1)) -
      line (x 2) (fun i => C (point (x 0) (x 1) i,0,2))
  else if e.2 = 1 then
    -line (x 2) (fun i => C (point (x 0) (x 1) i,1,2))
  else 0

theorem strips_rows : Rows strips := by
  rintro ⟨x,i⟩
  simp only [strips]
  split_ifs
  · exact (line_form _ (fun j => (point (x 0) j 0,0,1))).neg.sub
      (line_form _ (fun j => (point (x 0) (x 1) j,0,2)))
  · exact (line_form _ (fun j => (point (x 0) (x 1) j,1,2))).neg
  exact Form.zero

theorem strips_curl (A : Cochain) : strips (curl A) = tree A := by
  funext e
  rcases e with ⟨x,i⟩
  rw [← point_eta x]
  fin_cases i
  · exact (tree0 A (x 0) (x 1) (x 2)).symm
  · exact (tree1 A (x 0) (x 1) (x 2)).symm
  exact (tree2 A (x 0) (x 1) (x 2)).symm

def filling (k : ℕ) (C : Curvature) := error k (strips C)

theorem filling_rows (k : ℕ) : Rows (filling k) := (error_rows k).comp strips_rows

theorem fill_curl (k : ℕ) (A : Cochain) : filling k (curl A) = error k A := by
  rw [filling,strips_curl,tree,(error_rows k).minus,error_grad,sub_zero]

end KS.Flat
