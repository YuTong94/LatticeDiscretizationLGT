import KSRefinement.FlatEnergy
import KSRefinement.FreeCoordinates
import KSRefinement.FlatGap

/-!
# Scalar coordinates on finite periodic cochains
-/
noncomputable section
namespace KS.Flat
open Cover Stencil Cube Torus Finset
open Grid (Point project site project_site)
open scoped Classical

variable {N T s : ℕ} {I : Type}

def readGrid (N T : ℕ) (A : Site × I → ℝ) (e : Point N T × I) :=
  A (site e.1,e.2)

def liftGrid (A : Point N T × I → ℝ) (e : Site × I) :=
  A (project N T e.1,e.2)

def readFree (N T s : ℕ) (A : Cochain) (e : Free N T s) :=
  readGrid N T A e.val

def includeFree (A : Free N T s → ℝ) (e : Bond N T) :=
  if h : isTree s e then 0 else A ⟨e,h⟩

def extend (A : Free N T s → ℝ) := liftGrid (includeFree A)

theorem lift_periodic (A : Point N T × I → ℝ) : Periodic N T (liftGrid A) := by
  intro x y h i
  simp only [liftGrid,h]

theorem read_rows (I : Type) (N T : ℕ) : Rows (readGrid (I := I) N T) :=
  fun i => Form.read (site i.1,i.2)
theorem lift_rows (I : Type) (N T : ℕ) : Rows (liftGrid (I := I) (N := N) (T := T)) :=
  fun i => Form.read (project N T i.1,i.2)
theorem readFree_rows (N T s : ℕ) : Rows (readFree N T s) :=
  fun i => Form.read (site i.val.1,i.val.2)
theorem includeFree_rows (N T s : ℕ) :
    Rows (includeFree (N := N) (T := T) (s := s)) := by
  intro e
  by_cases h : isTree s e
  · simp only [includeFree,dite_eq_left h]
    exact Form.zero
  simp only [includeFree,dite_eq_right h]
  exact Form.read _

theorem extend_rows (N T s : ℕ) : Rows (extend (N := N) (T := T) (s := s)) :=
  (lift_rows _ _ _).comp (includeFree_rows _ _ _)

variable [NeZero N] [NeZero T]

theorem read_lift (A : Point N T × I → ℝ) : readGrid N T (liftGrid A) = A := by
  funext e
  simp only [readGrid,liftGrid,project_site]

theorem lift_read {A : Site × I → ℝ} (h : Periodic N T A) : liftGrid (readGrid N T A) = A :=
  funext fun e => h.sample e.1 e.2

theorem read_extend (A : Free N T s → ℝ) : readFree N T s (extend A) = A := by
  funext e
  rw [readFree,extend,read_lift,includeFree,dite_eq_right e.2]

theorem extend_read {A : Cochain} (h : Periodic N T A) (ha : OnSlice s A) :
    extend (readFree N T s A) = A := by
  have he : includeFree (readFree N T s A) = readGrid N T A := by
    funext e
    by_cases hi : isTree s e
    · rw [includeFree,dite_eq_left hi]
      exact (ha _ hi).symm
    rw [includeFree,dite_eq_right hi]
    rfl
  rw [extend,he,lift_read h]

theorem extend_slice (hs : 0 < s) (hn : s ∣ N) (ht : s ∣ T)
    (A : Free N T s → ℝ) : OnSlice s (extend A) := by
  rintro ⟨x,i⟩ hi
  have he : isTree s (project N T x,i) :=
    (isTree_of_project hs hn ht (project_site _) i).mpr hi
  simp only [extend,liftGrid,includeFree,dite_eq_left he]

theorem lift_mass [Fintype I] (A : Point N T × I → ℝ) :
    energy N T (liftGrid A) = Decay.mass A := by
  change Decay.mass (readGrid N T (liftGrid A)) = _
  rw [read_lift]

theorem include_mass (A : Free N T s → ℝ) :
    Decay.mass (includeFree A) = Decay.mass A := by
  unfold Decay.mass
  rw [← Fintype.sum_subtype_add_sum_subtype (isTree s)]
  have ht (e : {e : Bond N T // isTree s e}) : includeFree A e = 0 := dite_eq_left e.2
  have hf (e : Free N T s) : includeFree A e = A e := dite_eq_right e.2
  simp only [ht,hf,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,zero_add]

theorem extend_mass (A : Free N T s → ℝ) : energy N T (extend A) = Decay.mass A := by
  rw [extend,lift_mass,include_mass]

end KS.Flat
