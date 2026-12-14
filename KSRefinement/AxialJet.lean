import KSRefinement.ClusterGeometry
import KSRefinement.Hamiltonian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Ordered link derivatives on the unwrapped lattice

The estimate of order j is amplitude times frequency to the power j.
Products of unitary transports add frequencies, so a word of length n
has at most polynomial growth at every fixed derivative order.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover Hamiltonian
open scoped Classical

abbrev Q := Quaternion ℝ
abbrev Links := Edge → SU2

def turn (e : Component) (t : ℝ) (U : Links) : Links := fun b =>
  if b = e.1 then (⟨circle e.2 t,circle_unit _ _⟩ : SU2) * U b else U b

@[simp] theorem turn_zero (e : Component) (U : Links) : turn e 0 U = U := by
  have h : (⟨circle e.2 0,circle_unit _ _⟩ : SU2) = 1 :=
    Subtype.ext (show circle e.2 0 = 1 by simp [circle])
  funext b
  simp [turn,h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (e : Component) (f : Links → E) : Links → E :=
  fun U => deriv (fun t => f (turn e t U)) 0

def iter : List Component → (Links → E) → Links → E
  | [], f => f
  | e::l, f => iter l (D e f)

def Jet : ℕ → (Links → E) → ℝ → ℝ → Prop
  | 0, f, A, _ => ∀ U, ‖f U‖ ≤ A
  | n+1, f, A, b => (∀ U, ‖f U‖ ≤ A) ∧
      ∀ e, (∀ U, DifferentiableAt ℝ (fun t => f (turn e t U)) 0) ∧ Jet n (D e f) (A*b) b

namespace Jet
variable {n : ℕ} {f g : Links → E} {A B a b : ℝ}

theorem bound (h : Jet n f A a) (U : Links) : ‖f U‖ ≤ A := by
  cases n
  · exact h U
  exact h.1 U

theorem nonneg (h : Jet n f A a) : 0 ≤ A := (norm_nonneg _).trans (h.bound 1)

theorem order (h : Jet (n+1) f A a) : Jet n f A a := by
  induction n generalizing f A with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun e => ⟨(h.2 e).1,ih (h.2 e).2⟩⟩

theorem derivative (h : Jet (n+1) f A a) (e : Component) (U : Links) :
    HasDerivAt (fun t => f (turn e t U)) (D e f U) 0 := ((h.2 e).1 U).hasDerivAt

theorem mono (h : Jet n f A a) (hb : 0 ≤ b) (h₁ : A ≤ B) (h₂ : a ≤ b) :
    Jet n f B b := by
  induction n generalizing f A B with
  | zero => exact fun U => (h.bound U).trans h₁
  | succ n ih =>
    exact ⟨fun U => (h.bound U).trans h₁,fun e => ⟨(h.2 e).1,
      ih (h.2 e).2 ((mul_le_mul_of_nonneg_left h₂ h.nonneg).trans (mul_le_mul_of_nonneg_right h₁ hb))⟩⟩

theorem estimate (h : Jet n f A a) (l : List Component) (hl : l.length ≤ n) (U : Links) :
    ‖iter l f U‖ ≤ A * a^l.length := by
  induction l generalizing n A f with
  | nil => simpa [iter] using h.bound U
  | cons e l ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [iter,List.length_cons,pow_succ',← mul_assoc]
      exact ih (h.2 e).2 (Nat.le_of_succ_le_succ hl)

theorem add (hf : Jet n f A a) (hg : Jet n g B a) : Jet n (f+g) (A+B) a := by
  have h (U : Links) : ‖(f+g) U‖ ≤ A+B :=
    (norm_add_le _ _).trans (add_le_add (hf.bound U) (hg.bound U))
  induction n generalizing f g A B with
  | zero => exact h
  | succ n ih =>
    refine ⟨h,fun e => ?_⟩
    have he : D e (f+g) = D e f + D e g := funext fun U =>
      ((hf.derivative e U).add (hg.derivative e U)).deriv
    refine ⟨fun U => ((hf.derivative e U).add (hg.derivative e U)).differentiableAt,?_⟩
    rw [he,add_mul]
    exact ih (hf.2 e).2 (hg.2 e).2 (fun U => (norm_add_le _ _).trans
      (add_le_add ((hf.2 e).2.bound U) ((hg.2 e).2.bound U)))

theorem zero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (a : ℝ) :
    Jet n (0 : Links → E) 0 a := by
  induction n with
  | zero => exact fun _ => (norm_zero).le
  | succ n ih =>
    refine ⟨fun _ => (norm_zero).le,fun e => ⟨fun _ => differentiableAt_const _,?_⟩⟩
    have he : D e (0 : Links → E) = 0 := funext fun _ => deriv_const _ _
    rw [he,zero_mul]
    exact ih

theorem const (x : E) (n : ℕ) : Jet n (fun _ => x) ‖x‖ 0 := by
  cases n with
  | zero => exact fun _ => le_rfl
  | succ n =>
    refine ⟨fun _ => le_rfl,fun e => ⟨fun _ => differentiableAt_const _,?_⟩⟩
    have he : D e (fun _ => x) = 0 := funext fun _ => deriv_const _ _
    rw [he,mul_zero]
    exact zero _ _ _

end Jet
end KS.Axial
