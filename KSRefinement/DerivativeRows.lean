import KSRefinement.RadialIntegral

/-!
# Absolute row bounds for a cutoff insertion

The budget for a derivative is assigned before evaluating its arguments.
This order of quantifiers permits evaluation along a random radius.
-/
noncomputable section
namespace KS.Shell
open Finset MeasureTheory

variable {J : Type} [Fintype J] [DecidableEq J]
    {F : Row J → ℝ} {C B : ℝ} {k l : ℕ}

def Rows : ℕ → (Row J → ℝ) → ℝ → Prop
  | 0, F, C => Continuous F ∧ ∀ x, |F x| ≤ C
  | n+1, F, C => Differentiable ℝ F ∧ (∀ x, |F x| ≤ C) ∧
    ∃ B : J → ℝ, (∑ i, B i) ≤ C ∧ ∀ i, Rows n (partialD i F) (B i)

namespace Rows

theorem continuous (h : Rows k F C) : Continuous F := by
  cases k with
  | zero => exact h.1
  | succ => exact h.1.continuous

theorem bound (h : Rows k F C) : ∀ x, |F x| ≤ C := by
  cases k with
  | zero => exact h.2
  | succ => exact h.2.1

theorem bounded (h : Rows k F C) : Bounded F := ⟨h.continuous.measurable,C,h.bound⟩

theorem nonneg (h : Rows k F C) : 0 ≤ C := (abs_nonneg _).trans (h.bound 0)

theorem weaken (h : Rows k F C) (he : C ≤ B) : Rows k F B := by
  have hb (x) := (h.bound x).trans he
  cases k with
  | zero => exact ⟨h.1,hb⟩
  | succ k =>
    obtain ⟨D,hd,he'⟩ := h.2.2
    exact ⟨h.1,hb,D,hd.trans he,he'⟩

theorem lower (h : Rows k F C) (hl : l ≤ k) : Rows l F C := by
  induction l generalizing k F C with
  | zero => exact ⟨h.continuous,h.bound⟩
  | succ l ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨D,hd,hr⟩ := h.2.2
      exact ⟨h.1,h.2.1,D,hd,fun i => ih (hr i) (by omega)⟩

theorem slope (h : Rows (k+1) F C) : Slope F C := by
  obtain ⟨D,hd,hr⟩ := h.2.2
  intro x i
  exact ((hr i).bound x).trans ((single_le_sum (f := D) (fun j _ => (hr j).nonneg)
    (mem_univ i)).trans hd)

theorem radial_bounded (h : Rows k F C) (m : ℕ) : Bounded (radial m F) :=
  ⟨radial_measurable h.continuous.measurable _,C,radial_bound h.bound _⟩

end Rows
end KS.Shell
