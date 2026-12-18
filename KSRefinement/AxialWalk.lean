import KSRefinement.AxialLinks
import Mathlib.Tactic.Group

/-!
# Ordered transports on signed segments

In a negative segment the first link is the inverse at position -1.
Moving the terminal point one unit always appends the same positive
oriented link, even when the point moves back towards the origin.
-/

noncomputable section
namespace KS.Axial
open Wilson Cover

def forward (f : ℕ → SU2) : ℕ → SU2
  | 0 => 1
  | n+1 => forward f n * f n

def walk (z : ℤ) (f : ℤ → SU2) :=
  if 0 ≤ z then forward (fun n => f n) z.natAbs
  else forward (fun n => (f (-(n:ℤ)-1))⁻¹) z.natAbs

@[simp] theorem walk_zero (f : ℤ → SU2) : walk 0 f = 1 := rfl

theorem walk_succ (z : ℤ) (f : ℤ → SU2) : walk (z+1) f = walk z f * f z := by
  by_cases hz : 0 ≤ z
  · rw [walk,walk,ite_eq_left (by omega),ite_eq_left hz,
      show (z+1).natAbs = z.natAbs + 1 by omega,forward,show (z.natAbs:ℤ) = z by omega]
  have h : walk (z+1) f = forward (fun n => (f (-(n:ℤ)-1))⁻¹) (z+1).natAbs := by
    by_cases h : z+1 = 0
    · rw [h]
      rfl
    rw [walk,ite_eq_right (by omega)]
  rw [h,walk,ite_eq_right hz,show z.natAbs = (z+1).natAbs + 1 by omega,forward,
    show -((z+1).natAbs:ℤ)-1 = z by omega]
  group

theorem walk_pred (z : ℤ) (f : ℤ → SU2) : walk (z-1) f = walk z f * (f (z-1))⁻¹ := by
  have h := walk_succ (z-1) f
  rw [sub_add_cancel] at h
  rw [h]
  group

theorem walk_frame (z : ℤ) (f g : ℤ → SU2) :
    walk z (fun i => g i * f i * (g (i+1))⁻¹) = g 0 * walk z f * (g z)⁻¹ := by
  refine Int.inductionOn' z 0 (by simp) ?_ ?_
  · intro i _ ih
    rw [walk_succ,walk_succ,ih]
    group
  intro i _ ih
  rw [walk_pred,walk_pred,ih,sub_add_cancel]
  group

theorem walk_eq {f g : ℤ → SU2} (z : ℤ) (h : ∀ i ∈ Cover.segment z, f i = g i) :
    walk z f = walk z g := by
  revert h
  refine Int.inductionOn' z 0 (by simp) ?_ ?_
  · intro i hi ih h
    rw [walk_succ,walk_succ,ih,h]
    · simp only [Cover.segment,Finset.mem_Ico]
      omega
    intro j hj
    apply h
    simp only [Cover.segment,Finset.mem_Ico] at hj ⊢
    omega
  · intro i hi ih h
    rw [walk_pred,walk_pred,ih,h]
    · simp only [Cover.segment,Finset.mem_Ico]
      omega
    intro j hj
    apply h
    simp only [Cover.segment,Finset.mem_Ico] at hj ⊢
    omega

theorem Word.walk {n : ℕ} (z : ℤ) (f : ℤ → Links → SU2) (hf : ∀ j, Word n (f j) 1) :
    Word n (fun U => Axial.walk z (fun i => f i U)) z.natAbs := by
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · simpa only [walk_zero,Int.natAbs_zero,Nat.cast_zero] using one n
  · intro i hi ih
    simp only [walk_succ,show (i+1).natAbs = i.natAbs + 1 by omega,Nat.cast_add,Nat.cast_one]
    exact ih.mul (hf i)
  intro i hi ih
  simp only [walk_pred,show (i-1).natAbs = i.natAbs + 1 by omega,Nat.cast_add,Nat.cast_one]
  exact ih.mul (hf (i-1)).inv

end KS.Axial
