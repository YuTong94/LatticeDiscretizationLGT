import KSRefinement.CubeTree

/-!
# Finite linear combinations on an infinite cover

The input index set can be infinite. Bounds for an expression depend
on its scalar coefficients and its finite construction, and apply to
every finite family of translates at once.
-/
noncomputable section
namespace KS.Stencil
open Finset

variable {I J : Type}

/-- A finite linear combination of coordinate evaluations. -/
inductive Form (I : Type) : ((I → ℝ) → ℝ) → Prop
  | zero : Form I (fun _ => 0)
  | read (i : I) : Form I (fun A => A i)
  | add {f g} : Form I f → Form I g → Form I (fun A => f A + g A)
  | mul (c : ℝ) {f} : Form I f → Form I (fun A => c * f A)

namespace Form
variable {f g : (I → ℝ) → ℝ}

theorem neg (h : Form I f) : Form I (fun A => -f A) := by
  simpa only [neg_one_mul] using mul (-1) h

theorem sub (h : Form I f) (k : Form I g) : Form I (fun A => f A - g A) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {u : J → (I → ℝ) → ℝ} (s : Finset J) (h : ∀ j, Form I (u j)) :
    Form I (fun A => ∑ j ∈ s, u j A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

theorem plug {u : (J → ℝ) → I → ℝ} (h : Form I f)
    (hu : ∀ i, Form J (fun A => u A i)) : Form J (fun A => f (u A)) := by
  induction h with
  | zero => exact zero
  | read i => exact hu i
  | add _ _ a b => exact a.add b
  | mul c _ a => exact a.mul c

theorem plus (h : Form I f) (A B : I → ℝ) : f (A+B) = f A + f B := by
  induction h with
  | zero => simp
  | read => rfl
  | add _ _ a b => simp only [a,b]; ring
  | mul c _ a => simp only [a,mul_add]

theorem scale (h : Form I f) (t : ℝ) (A : I → ℝ) : f (t • A) = t * f A := by
  induction h with
  | zero => simp
  | read => rfl
  | add _ _ a b => simp only [a,b,mul_add]
  | mul c _ a => simp only [a]; ring

theorem cont (h : Form I f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | read => exact continuous_apply _
  | add _ _ a b => exact a.add b
  | mul c _ a => exact continuous_const.mul a

theorem finite (h : Form I f) :
    ∃ s : Finset I, ∀ A B, (∀ i ∈ s, A i = B i) → f A = f B := by
  classical
  induction h with
  | zero => exact ⟨∅,fun _ _ _ => rfl⟩
  | read i => exact ⟨{i},fun _ _ he => he _ (mem_singleton_self i)⟩
  | add _ _ a b =>
    obtain ⟨s,hs⟩ := a
    obtain ⟨t,ht⟩ := b
    refine ⟨s ∪ t,fun A B he => ?_⟩
    dsimp only
    rw [hs A B (fun _ hi => he _ (mem_union_left _ hi)),
      ht A B (fun _ hi => he _ (mem_union_right _ hi))]
  | mul c _ a =>
    obtain ⟨s,hs⟩ := a
    exact ⟨s,fun A B he => congrArg (c * ·) (hs A B he)⟩

theorem energy (h : Form I f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type) [Fintype X] (A : X → I → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i, ∑ x, (A x i)^2 ≤ M) → ∑ x, (f (A x))^2 ≤ C * M := by
  induction h with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intros
    simp
  | read i =>
    refine ⟨1,zero_le_one,?_⟩
    intro X _ A M _ h
    simpa only [one_mul] using h i
  | @add f g _ _ a b =>
    obtain ⟨C,hc,ha⟩ := a
    obtain ⟨D,hd,hb⟩ := b
    refine ⟨2*(C+D),by positivity,?_⟩
    intro X _ A M hm h
    refine (sum_le_sum (g := fun x => 2 * ((f (A x))^2 + (g (A x))^2))
      (fun x _ => ?_)).trans ?_
    · dsimp only
      nlinarith only [sq_nonneg (f (A x) - g (A x))]
    rw [← mul_sum,sum_add_distrib,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha _ A M hm h) (hb _ A M hm h)) zero_le_two
  | @mul c f _ a =>
    obtain ⟨C,hc,ha⟩ := a
    refine ⟨c^2*C,by positivity,?_⟩
    intro X _ A M hm h
    simp only [mul_pow,← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha _ A M hm h) (sq_nonneg c)

end Form

def Rows (F : (I → ℝ) → J → ℝ) := ∀ j, Form I (fun A => F A j)

def Rows.linear {F : (I → ℝ) → J → ℝ} (h : Rows F) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := F
  map_add' A B := funext fun j => (h j).plus A B
  map_smul' t A := funext fun j => (h j).scale t A

theorem Rows.comp {K : Type} {F : (I → ℝ) → J → ℝ} {G : (J → ℝ) → K → ℝ}
    (hg : Rows G) (hf : Rows F) : Rows (G ∘ F) :=
  fun i => (hg i).plug hf

theorem Rows.iterate {F : (I → ℝ) → I → ℝ} (h : Rows F) (k : ℕ) : Rows (F^[k]) := by
  induction k with
  | zero => exact fun i => Form.read i
  | succ k ih => rw [Function.iterate_succ]; exact ih.comp h

theorem Rows.minus {F : (I → ℝ) → J → ℝ} (h : Rows F) (A B : I → ℝ) :
    F (A-B) = F A - F B := map_sub h.linear A B

end KS.Stencil
