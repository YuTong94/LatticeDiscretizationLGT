import KSRefinement.CompactIdentity

/-!
# Right inverse of the flat raw rule with the trees fixed

The first gradient restores the desired endpoint convention.
The last gradient vanishes at anchors and kills the tree links.
The two operations use different vertex functions.
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube

def correction (A : Cochain) (x : Site) := mean (pulse A) (cell 2 x)
def rise (A : Cochain) := pulse A + grad (correction A)

theorem rise_rows : Rows rise := by
  have h : Rows correction := fun x => (mean_rows (cell 2 x)).plug pulse_rows
  exact fun e => (pulse_rows e).add ((h (step e.1 e.2)).sub (h e.1))

theorem raw_rise (A : Cochain) : raw (rise A) = A := by
  have hadd : raw (rise A) = raw (pulse A) + raw (grad (correction A)) :=
    map_add raw_rows.linear _ _
  rw [hadd,raw_grad]
  have he : (fun x => correction A (2 • x)) = mean (pulse A) := by
    funext x
    rw [correction,anchor_cell (by decide : 0 < 2)]
  rw [he,raw,straight_pulse,sub_add_cancel]

theorem raw_rise_group (k : ℕ) (A : Cochain) : raw^[k] (rise^[k] A) = A := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply' rise,raw_rise,ih]

def potential (s : ℕ) (A : Cochain) (x : Site) :=
  transport A (origin s x) (offset s x)

def fix (s : ℕ) (A : Cochain) : Cochain := A - grad (potential s A)

def sectionMap (k : ℕ) (A : Cochain) := fix (2^k) (rise^[k] A)

def OnSlice (s : ℕ) (A : Cochain) := ∀ e, Tree s e → A e = 0

theorem fix_rows (s : ℕ) : Rows (fix s) := by
  have h : Rows (potential s) := fun _ => transport_form _ _
  exact fun e => (Form.read e).sub ((h (step e.1 e.2)).sub (h e.1))

theorem section_rows (k : ℕ) : Rows (sectionMap k) :=
  (fix_rows _).comp (rise_rows.iterate k)

theorem potential_anchor (s : ℕ) (A : Cochain) (x : Site) :
    potential s A (s • x) = 0 := by
  rw [potential,anchor_offset]
  simp [transport,path]

theorem raw_fix (k : ℕ) (A : Cochain) :
    raw^[k] (fix (2^k) A) = raw^[k] A := by
  rw [fix,(raw_rows.iterate k).minus,raw_group_grad]
  funext e
  simp only [Pi.sub_apply,grad,potential_anchor,sub_zero]

theorem raw_section (k : ℕ) (A : Cochain) :
    raw^[k] (sectionMap k A) = A := by
  rw [sectionMap,raw_fix,raw_rise_group]

theorem fix_tree {s : ℕ} (hs : 0 < s) (A : Cochain) : OnSlice s (fix s A) := by
  rintro ⟨x,i⟩ ⟨hi,he⟩
  change ¬crosses s x i at hi
  have h := onTree_zero (move (origin s x) A) he
  have ho : origin s (step x i) = origin s x := by rw [origin,origin,inside hs hi]
  simp only [tree_apply,move_apply,origin_add] at h
  simp only [fix,Pi.sub_apply,grad,potential,transport,ho,inside_offset hs hi]
  linarith only [h]

theorem section_tree (k : ℕ) (A : Cochain) : OnSlice (2^k) (sectionMap k A) :=
  fix_tree (by positivity) _

theorem fix_grad (s : ℕ) (g : Site → ℝ) :
    fix s (grad g) = grad (fun x => g (origin s x)) := by
  funext e
  have he (x : Site) : potential s (grad g) x = g x - g (origin s x) := by
    rw [potential,transport_grad,origin_add]
  simp only [fix,Pi.sub_apply,grad,he]
  abel

end KS.Flat
