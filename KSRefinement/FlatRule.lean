import KSRefinement.FiniteStencil

/-!
# Real flat block rule including the connector correction

Use angular units, with no division by the blocking ratio. In each color
component the end corrections are the gradient of an average of signed
open paths.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Finset
open Block (Offset weight)
open Binary (base)

abbrev Cochain := Cover.Field

def move (z : Site) (A : Cochain) : Cochain := A ∘ shift z
def transport (A : Cochain) (z x : Site) := path (move z A) x

def straight (A : Cochain) (e : Edge) : ℝ :=
  ∑ b : Offset, weight b * (A (base e.1 b,e.2) + A (step (base e.1 b) e.2,e.2))

def mean (A : Cochain) (z : Site) :=
  ∑ b : Offset, weight b * transport A (2 • z) (Binary.offset b)

def raw (A : Cochain) : Cochain := straight A - grad (mean A)

theorem move_apply (z : Site) (A : Cochain) (x : Site) (i : Fin 3) :
    move z A (x,i) = A (z+x,i) := rfl

theorem move_add (z y : Site) (A : Cochain) : move z (move y A) = move (y+z) A := by
  funext e
  rcases e with ⟨x,i⟩
  rw [move_apply,move_apply,move_apply,add_assoc]

theorem line_form {I : Type} (z : ℤ) (g : ℤ → I) : Form I (fun A => line z (fun i => A (g i))) := by
  have h := Form.sum (u := fun i (A : I → ℝ) => A (g i)) (segment z)
    (fun _ => Form.read _)
  unfold line
  split <;> first | exact h | exact h.neg

theorem path_form (x : Site) : Form Edge (fun A => path A x) :=
  ((line_form _ (fun i => (point i 0 0,0))).add
    (line_form _ (fun i => (point (x 0) i 0,1)))).add
    (line_form _ (fun i => (point (x 0) (x 1) i,2)))

theorem transport_form (z x : Site) : Form Edge (fun A => transport A z x) :=
  (path_form x).plug (u := move z) (fun i => Form.read (shift z i))

theorem straight_rows : Rows straight := by
  intro e
  exact Form.sum (u := fun b (A : Cochain) =>
    weight b * (A (base e.1 b,e.2) + A (step (base e.1 b) e.2,e.2))) _
    (fun b => Form.mul _ ((Form.read _).add (Form.read _)))

theorem mean_rows : Rows mean := by
  intro z
  exact Form.sum (u := fun b A => weight b * transport A (2 • z) (Binary.offset b)) _
    (fun b => Form.mul _ (transport_form _ _))

theorem raw_rows : Rows raw := fun e =>
  (straight_rows e).sub ((mean_rows (step e.1 e.2)).sub (mean_rows e.1))

theorem raw_apply (A : Cochain) (z : Site) (i : Fin 3) :
    raw A (z,i) = mean A z + straight A (z,i) - mean A (step z i) := by
  simp only [raw,Pi.sub_apply,grad]
  ring

theorem transport_grad (g : Site → ℝ) (z x : Site) :
    transport (grad g) z x = g (z+x) - g z := by
  have he : move z (grad g) = grad (fun v => g (z+v)) := by
    funext e
    rcases e with ⟨y,i⟩
    simp only [move_apply,grad,step,add_assoc]
  rw [transport,he,path_grad,add_zero]

theorem raw_grad (g : Site → ℝ) : raw (grad g) = grad (fun x => g (2 • x)) := by
  funext e
  rcases e with ⟨z,i⟩
  rw [raw_apply]
  simp only [mean,straight,transport_grad,grad,← sum_add_distrib,← sum_sub_distrib]
  refine (sum_congr rfl (g := fun b => weight b * (g (2 • step z i) - g (2 • z))) ?_).trans ?_
  · intro b _
    rw [Binary.base_step]
    unfold Binary.base
    ring
  rw [← sum_mul,Block.weight_sum,one_mul]

theorem raw_group_grad (g : Site → ℝ) (k : ℕ) :
    raw^[k] (grad g) = grad (fun x => g ((2^k:ℕ) • x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,raw_grad]
    simp only [← mul_smul,pow_succ]

end KS.Flat
