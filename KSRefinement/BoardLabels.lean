import KSRefinement.MixedHistory

/-!
# Copying a half-board with a finite set of labels

Use one two-valued labeling for each color. Their disagreement counts
add. Each count is nonincreasing on average and at least one decreases
strictly across a suitable face.
-/

noncomputable section
namespace KS.Reflection.Faces
open Finset

variable {I A : Type} {G : Faces I} (C : G.Cut)

def Cut.front (v : I → A) (i : I) := if C.side i then v i else v (C.mirror i)

def Cut.back (v : I → A) (i : I) := if C.side i then v (C.mirror i) else v i

theorem Cut.copy_labels (v : I → A) : Copies v (C.front v) (C.back v) := by
  refine ⟨C.mirror,fun i => ?_⟩
  cases h : C.side i <;> simp [front,back,h]

theorem Cut.no_increase (v : I → Bool) :
    G.disagreements (C.left v) + G.disagreements (C.right v) ≤ 2 * G.disagreements v := by
  have ht : 2 * G.disagreements v = ∑ e, (G.edge v e + G.edge v (C.perm e)) := by
    rw [sum_add_distrib,Equiv.sum_comp,two_mul,disagreements]
  rw [ht,disagreements,disagreements,← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  by_cases he : C.side (G.s e) = C.side (G.t e)
  · exact (C.same v e he).le
  rw [C.across v e he]
  exact Nat.zero_le _

variable [DecidableEq A]

def mark (v : I → A) (a : A) (i : I) : Bool := decide (v i = a)

theorem Cut.front_mark (v : I → A) (a : A) :
    mark (C.front v) a = C.left (mark v a) := by
  funext i
  cases h : C.side i <;> simp [mark,front,left,h]

theorem Cut.back_mark (v : I → A) (a : A) :
    mark (C.back v) a = C.right (mark v a) := by
  funext i
  cases h : C.side i <;> simp [mark,back,right,h]

variable [Fintype A]

def count (G : Faces I) (v : I → A) := ∑ a, G.disagreements (mark v a)

theorem Cut.count_lt (v : I → A) (a : A) (e : G.E)
    (hc : C.side (G.s e) ≠ C.side (G.t e))
    (hv : mark v a (G.s e) ≠ mark v a (G.t e)) :
    G.count (C.front v) + G.count (C.back v) < 2 * G.count v := by
  unfold count
  rw [← sum_add_distrib,mul_sum]
  simp only [C.front_mark,C.back_mark]
  exact sum_lt_sum (fun b _ => C.no_increase (mark v b))
    ⟨a,mem_univ _,C.decrease (mark v a) e hc hv⟩

theorem label_step [Nonempty I] (F : (I → A) → ℝ)
    (h : ∀ e : G.E, ∃ C : G.Cut, C.side (G.s e) ≠ C.side (G.t e) ∧
      ∀ v, F v ^ 2 ≤ F (C.front v) * F (C.back v)) :
    ReflectionStep F G.count := by
  intro v hv
  obtain ⟨i⟩ := ‹Nonempty I›
  have hm : ¬∃ b, mark v (v i) = fun _ => b := by
    rintro ⟨b,hb⟩
    apply hv
    refine ⟨v i,funext fun j => ?_⟩
    have hji : mark v (v i) j = mark v (v i) i := by rw [hb]
    simpa [mark] using hji
  obtain ⟨e,he⟩ := G.detects _ hm
  obtain ⟨D,hd,hh⟩ := h e
  exact ⟨D.front v,D.back v,D.copy_labels v,hh v,D.count_lt v (v i) e hd he⟩

end KS.Reflection.Faces
