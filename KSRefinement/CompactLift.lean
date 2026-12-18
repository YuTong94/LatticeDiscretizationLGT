import KSRefinement.FlatRule

/-!
# A finitely supported dyadic lift

For each direction, keep just the lines with even transverse coordinates.
On such a line the two fine values in a cell are three times the cell
value minus its left and right neighbor respectively. The side lobes
of the averaged two-link sum then cancel.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil
open scoped Classical

def lineSite (x : Site) (i : Fin 3) := ∀ j, j ≠ i → x j % 2 = 0
def prev (x : Site) (i : Fin 3) := x - Pi.single i 1

def pulse (A : Cochain) (e : Edge) : ℝ :=
  let z := cell 2 e.1
  if lineSite e.1 e.2 then
    3 * A (z,e.2) - A ((if e.1 e.2 % 2 = 0 then prev z e.2 else step z e.2),e.2)
  else 0

theorem pulse_rows : Rows pulse := by
  rintro ⟨x,i⟩
  by_cases h : lineSite x i
  · simp only [pulse,ite_eq_left h]
    exact (Form.mul _ (Form.read _)).sub (Form.read _)
  simp only [pulse,ite_eq_right h]
  exact Form.zero

theorem step_prev (x : Site) (i : Fin 3) : step (prev x i) i = x := sub_add_cancel _ _
theorem prev_step (x : Site) (i : Fin 3) : prev (step x i) i = x := add_sub_cancel_right _ _

theorem step_line (x : Site) (i : Fin 3) : lineSite (step x i) i ↔ lineSite x i := by
  have he (j : Fin 3) (hj : j ≠ i) : step x i j = x j := by
    simp [step,hj]
  exact ⟨fun h j hj => by rw [← he j hj]; exact h _ hj,
    fun h j hj => by rw [he j hj]; exact h _ hj⟩

theorem even_site (x : Site) (i : Fin 3) : (2 • x) i % 2 = 0 := by
  change ((2:ℕ) • x i) % 2 = 0
  rw [two_smul]
  omega

theorem even_line (x : Site) (i : Fin 3) : lineSite (2 • x) i := fun j _ => even_site x j

theorem pulse_even (A : Cochain) (x : Site) (i : Fin 3) :
    pulse A (2 • x,i) = 3*A (x,i) - A (prev x i,i) := by
  simp only [pulse,even_line,even_site,ite_true,Cube.anchor_cell (by decide : 0 < 2)]

theorem pulse_odd (A : Cochain) (x : Site) (i : Fin 3) :
    pulse A (step (2 • x) i,i) = 3*A (x,i) - A (step x i,i) := by
  have he : ¬Cube.crosses 2 (2 • x) i := by
    rw [Cube.crosses,Cube.anchor_offset]
    norm_num
  have ho : step (2 • x) i i % 2 ≠ 0 := by
    rw [step,Pi.add_apply,Pi.single_eq_same]
    have := even_site x i
    omega
  simp only [pulse,step_line,even_line,ite_true,ite_eq_right ho,Cube.inside (by decide) he,
    Cube.anchor_cell (by decide : 0 < 2)]

theorem double_step (x : Site) (i : Fin 3) :
    step (step (2 • x) i) i = 2 • step x i := by
  simp only [step,two_smul]
  abel

theorem one_before (x : Site) (i : Fin 3) :
    prev (2 • x) i = step (2 • prev x i) i := by
  simp only [step,prev,two_smul]
  abel

theorem pulse_off {x : Site} {i : Fin 3} (h : ¬lineSite x i) (A : Cochain) :
    pulse A (x,i) + pulse A (step x i,i) = 0 := by
  simp only [pulse,step_line,ite_eq_right h,add_zero]

end KS.Flat
