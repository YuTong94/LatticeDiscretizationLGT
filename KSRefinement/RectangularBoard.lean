import KSRefinement.RectangularFaces
import KSRefinement.HalfSpaceBoard

/-!
# A rectangular chessboard on the exact slab law

The orientation condition refers to copies on the original link space.
A cut of the board acts on their indices by the reflection of lower
corners. The corresponding fine plane may depend on the cut.
-/

noncomputable section
namespace KS.Reflection.Shape
open Cover Torus MeasureTheory
variable (s : Shape) (P : Plane)

theorem move_same (x : s.Cells) {i : Fin 3} (hi : i = P.dir) :
    s.move (s.send P (s.move x i)) i = s.send P x := by
  subst i
  change s.move (s.send P (s.project (step (s.site x) P.dir))) P.dir = _
  rw [s.send_project,s.move_project,send]
  apply congrArg s.project
  funext j
  by_cases h : j = P.dir
  · subst j
    rw [step_dir,Plane.box_apply,Plane.box_apply,step_dir,ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw [step_other _ h,Plane.box_apply,Plane.box_apply,ite_eq_right h,ite_eq_right h,step_other _ h]

theorem move_diff (x : s.Cells) {i : Fin 3} (hi : i ≠ P.dir) :
    s.move (s.send P x) i = s.send P (s.move x i) := by
  change s.move (s.send P x) i = s.send P (s.project (step (s.site x) i))
  rw [s.send_project,send,s.move_project]
  apply congrArg s.project
  funext j
  by_cases h : j = i
  · subst j
    rw [step_dir,Plane.box_apply,Plane.box_apply,step_dir,ite_eq_right hi,ite_eq_right hi]
  rw [step_other _ h,Plane.box_apply,Plane.box_apply,step_other _ h]

def faceImage (a : s.Cells × Fin 3) : s.Cells × Fin 3 :=
  (if a.2 = P.dir then s.send P (s.move a.1 a.2) else s.send P a.1,a.2)

theorem faceImage_twice (a : s.Cells × Fin 3) : s.faceImage P (s.faceImage P a) = a := by
  rcases a with ⟨x,i⟩
  by_cases hi : i = P.dir
  · simp only [faceImage,ite_eq_left hi,s.move_same P x hi,s.twice]
  simp only [faceImage,ite_eq_right hi,s.twice]

def cut : s.faces.Cut where
  side := s.side P
  mirror := ⟨s.send P,s.send P,s.twice P,s.twice P⟩
  invol := s.twice P
  flip := s.flip P
  perm := ⟨s.faceImage P,s.faceImage P,s.faceImage_twice P,s.faceImage_twice P⟩
  maps := by
    rintro ⟨x,i⟩
    by_cases hi : i = P.dir
    · right
      change (s.faceImage P (x,i)).1 = s.send P (s.move x i) ∧
        s.move (s.faceImage P (x,i)).1 (s.faceImage P (x,i)).2 = s.send P x
      simp [faceImage,hi,s.move_same P x rfl]
    left
    change (s.faceImage P (x,i)).1 = s.send P x ∧
      s.move (s.faceImage P (x,i)).1 (s.faceImage P (x,i)).2 = s.send P (s.move x i)
    simp [faceImage,hi,s.move_diff P x hi]
  crosses := fun a => s.crosses P a.1 a.2

variable {N T : ℕ} [NeZero N] [NeZero T] {A : Type} [Fintype A]

/-- Each axis has twice an arbitrary positive number of tiles. A label
is specified by its oriented, bounded measurable copies on those tiles.
Each copy on the positive half is carried to the opposite copy by the
given fine reflection. -/
theorem chessboard {μ : Measure (SpaceTime N T)} [IsFiniteMeasure μ]
    (h : Plane.Positive μ) (f : s.Cells → A → SpaceTime N T → ℝ)
    (hn : ∀ i a U, 0 ≤ f i a U)
    (hc : ∀ Q : Plane, ∃ P : Plane, ∀ i, s.side Q i = true →
      ∀ a, P.Half (f i a) ∧ ∀ U, f i a (P.onGrid U) = f (s.send Q i) a U)
    (v : s.Cells → A) :
    (∫ U, ∏ i, f i (v i) U ∂μ) ≤
      ∏ i, (∫ U, ∏ j, f j (v i) U ∂μ) ^ ((Fintype.card s.Cells : ℝ)⁻¹) := by
  refine chessboard_of_cuts f h s.faces hn ?_ v
  rintro ⟨x,d⟩
  obtain ⟨P,hp⟩ := hc (s.plane x d)
  exact ⟨s.cut (s.plane x d),P,s.split_at x d,hp⟩

theorem physical {n : ℕ} (M : Model N) (hn : 2 ≤ n)
    (f : s.Cells → A → Trial.States N T n → ℝ) (hf : ∀ i a U, 0 ≤ f i a U)
    (hc : ∀ Q : Plane, ∃ P : Plane, ∀ i, s.side Q i = true →
      ∀ a, P.Half (f i a) ∧ ∀ U, f i a (P.onGrid U) = f (s.send Q i) a U)
    (v : s.Cells → A) :
    (∫ U, ∏ i, f i (v i) U ∂((M.lattice T).laws n).μ) ≤
      ∏ i, (∫ U, ∏ j, f j (v i) U ∂((M.lattice T).laws n).μ) ^
        ((Fintype.card s.Cells : ℝ)⁻¹) := by
  let := ((M.lattice T).laws n).prob
  exact s.chessboard (M.reflection_positive T hn) f hf hc v

end KS.Reflection.Shape
