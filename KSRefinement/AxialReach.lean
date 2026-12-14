import KSRefinement.AxialPath

/-!
# Length and reach of rooted loops

Ordered derivatives are local to the original loop. The support bound
holds for every field, including arbitrary periodic lifts. The length
bound is linear in the distance to the assigned root.
-/

noncomputable section
namespace KS.Axial
open Cover
open scoped Classical

variable {E : Type} {z : Site} {r : ℕ} {f : Links → E}

def Within (z : Site) (r : ℕ) (f : Links → E) : Prop :=
  ∀ U V : Links, (∀ e : Edge, size (e.1-z) ≤ r → U e = V e) → f U = f V

theorem Within.mono (h : Within z r f) {s : ℕ} (hs : r ≤ s) : Within z s f :=
  fun U V hv => h U V fun e he => hv e (he.trans hs)

theorem Within.comp {F : Type} (h : Within z r f) (g : E → F) :
    Within z r (fun U => g (f U)) := fun U V hv => congrArg g (h U V hv)

section Derivatives
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Within.deriv (h : Within z r f) (e : Component) : Within z r (D e f) := by
  intro U V hv
  have he : (fun t => f (turn e t U)) = fun t => f (turn e t V) := by
    funext t
    apply h
    intro b hb
    simp only [turn,hv b hb]
  rw [D,D,he]

theorem Within.vanish (h : Within z r f) (e : Component) (he : r < size (e.1.1-z)) :
    D e f = 0 := by
  funext U
  have hh : (fun t => f (turn e t U)) = fun _ => f U := by
    funext t
    apply h
    intro b hb
    have hne : b ≠ e.1 := by rintro rfl; exact (not_le.mpr he) hb
    rw [turn,if_neg hne]
  rw [D,hh]
  exact deriv_const _ _

theorem iter_zero (l : List Component) : iter l (0 : Links → E) = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he : D e (0 : Links → E) = 0 := funext fun _ => deriv_const _ _
    rw [iter,he,ih]

theorem Within.support (h : Within z r f) (l : List Component) {U : Links}
    (hu : iter l f U ≠ 0) (e : Component) (he : e ∈ l) : size (e.1.1-z) ≤ r := by
  induction l generalizing f with
  | nil => simp at he
  | cons b l ih =>
    rcases List.mem_cons.mp he with rfl|he
    · by_contra! hbad
      rw [iter,h.vanish _ hbad,iter_zero] at hu
      exact hu rfl
    exact ih (h.deriv b) hu he

end Derivatives

theorem step_size (x : Site) (i : Fin 3) : size (step x i) ≤ size x + 1 := by
  apply (size_add _ _).trans
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro j _
  by_cases h : j = i
  · subst j
    change ((Pi.single i (1:ℤ) : Site) i).natAbs ≤ 1
    simp
  change ((Pi.single i (1:ℤ) : Site) j).natAbs ≤ 1
  simp [Pi.single_apply,h]

theorem path_reach (z x : Site) : Within z (size x) (fun U => path z U x) := by
  intro U V hv
  have eq (y : Site) (i : Fin 3) (hh : size y ≤ size x) : U (z+y,i) = V (z+y,i) :=
    hv _ (by simpa)
  have h₀ := walk_eq (f := fun i => U (z + point i 0 0,0))
    (g := fun i => V (z + point i 0 0,0)) (x 0) (fun i hi => eq _ _
      (point_le ((segment_abs hi).trans (coord_le x 0)) (Nat.zero_le _) (Nat.zero_le _)))
  have h₁ := walk_eq (f := fun i => U (z + point (x 0) i 0,1))
    (g := fun i => V (z + point (x 0) i 0,1)) (x 1) (fun i hi => eq _ _
      (point_le (coord_le x 0) ((segment_abs hi).trans (coord_le x 1)) (Nat.zero_le _)))
  have h₂ := walk_eq (f := fun i => U (z + point (x 0) (x 1) i,2))
    (g := fun i => V (z + point (x 0) (x 1) i,2)) (x 2) (fun i hi => eq _ _
      (point_le (coord_le x 0) (coord_le x 1) ((segment_abs hi).trans (coord_le x 2))))
  change path z U x = path z V x
  rw [path,path,h₀,h₁,h₂]

theorem loop_reach (z : Site) (e : Edge) : Within z (edgeRadius e+1) (fun U => loop z U e) := by
  intro U V hv
  have he := hv (shift z e) (by
    change size (z+e.1-z) ≤ size e.1 + 1
    rw [add_sub_cancel_left]
    omega)
  have h₁ : path z U e.1 = path z V e.1 := (path_reach z e.1).mono (Nat.le_succ _) U V hv
  have h₂ : path z U (step e.1 e.2) = path z V (step e.1 e.2) :=
    (path_reach z (step e.1 e.2)).mono (step_size _ _) U V hv
  change loop z U e = loop z V e
  rw [loop,loop,he,h₁,h₂]

theorem path_length (n : ℕ) (z x : Site) : Word n (fun U => path z U x) (3*size x) := by
  have h (i : Fin 3) : ((x i).natAbs:ℝ) ≤ size x := Nat.cast_le.mpr (coord_le x i)
  exact (((Word.walk (x 0) _ (fun i => Word.link n (z + point i 0 0,0))).mul
    (Word.walk (x 1) _ (fun i => Word.link n (z + point (x 0) i 0,1)))).mul
    (Word.walk (x 2) _ (fun i => Word.link n (z + point (x 0) (x 1) i,2)))).mono
      (by positivity) (by linarith only [h 0,h 1,h 2])

theorem loop_length (n : ℕ) (z : Site) (e : Edge) :
    Word n (fun U => loop z U e) (6 * (1+(edgeRadius e:ℝ))) := by
  have h : (size (step e.1 e.2):ℝ) ≤ size e.1 + (1:ℝ) := by exact_mod_cast step_size e.1 e.2
  exact (((path_length n z e.1).mul (Word.link n (shift z e))).mul
    (path_length n z (step e.1 e.2)).inv).mono (by positivity)
      (by unfold edgeRadius; linarith only [h,Nat.cast_nonneg (α := ℝ) (size e.1)])

end KS.Axial
