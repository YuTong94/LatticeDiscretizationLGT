import KSRefinement.LiftBound

/-!
# Finite oriented sums on the integer line

A negative segment uses reversed orientation, including its left endpoint.
All identities hold for arbitrary real edge values, also on periodic lifts.
-/

noncomputable section
namespace KS.Cover
open Finset

def segment (z : ℤ) : Finset ℤ := Ico (min 0 z) (max 0 z)

theorem card_segment (z : ℤ) : (segment z).card = z.natAbs := by
  rw [segment,Int.card_Ico]
  omega

theorem segment_abs {z i : ℤ} (h : i ∈ segment z) : i.natAbs ≤ z.natAbs := by
  rw [segment,mem_Ico] at h
  omega

def line (z : ℤ) (f : ℤ → ℝ) : ℝ :=
  if 0 ≤ z then ∑ i ∈ segment z, f i else -∑ i ∈ segment z, f i

@[simp] theorem line_zero (f : ℤ → ℝ) : line 0 f = 0 := by
  simp [line,segment]

theorem line_succ (z : ℤ) (f : ℤ → ℝ) : line (z+1) f = line z f + f z := by
  rcases le_or_gt 0 z with h|h
  · have he : segment (z+1) = insert z (segment z) := by
      ext i
      simp only [segment,mem_Ico,mem_insert]
      omega
    have hn : z ∉ segment z := by rw [segment,mem_Ico]; omega
    simp [line,h,show 0 ≤ z+1 by omega,he,sum_insert hn,add_comm]
  have he : segment z = insert z (segment (z+1)) := by
    ext i
    simp only [segment,mem_Ico,mem_insert]
    omega
  have hn : z ∉ segment (z+1) := by rw [segment,mem_Ico]; omega
  conv_rhs => rw [line,ite_eq_right (not_le.mpr h),he,sum_insert hn]
  by_cases h₀ : z+1 = 0
  · rw [h₀,line_zero]
    simp [segment]
  rw [line,ite_eq_right (by omega)]
  abel

theorem line_diff (z : ℤ) (f : ℤ → ℝ) :
    line z (fun i => f (i+1) - f i) = f z - f 0 := by
  refine Int.inductionOn' z 0 (by simp) ?_ ?_
  · intro i _ ih
    rw [line_succ,ih]
    abel
  intro i _ ih
  have he := line_succ (i-1) (fun i => f (i+1) - f i)
  rw [sub_add_cancel,ih] at he
  linarith

theorem line_add (z : ℤ) (f g : ℤ → ℝ) :
    line z (fun i => f i + g i) = line z f + line z g := by
  unfold line
  split <;> rw [sum_add_distrib]
  abel

theorem line_sub (z : ℤ) (f g : ℤ → ℝ) :
    line z (fun i => f i - g i) = line z f - line z g := by
  unfold line
  split <;> rw [sum_sub_distrib]
  abel

theorem abs_line (z : ℤ) (f : ℤ → ℝ) : |line z f| ≤ ∑ i ∈ segment z, |f i| := by
  unfold line
  split
  · exact abs_sum_le_sum_abs _ _
  rw [abs_neg]
  exact abs_sum_le_sum_abs _ _

/-- Boundary cancellation for the strip between two parallel segments. -/
theorem strip (z : ℤ) (a b c : ℤ → ℝ) :
    a z - a 0 + line z b - line z c =
      -line z (fun i => a i + c i - a (i+1) - b i) := by
  have he : (fun i => a i + c i - a (i+1) - b i) =
      (fun i => (c i - b i) - (a (i+1) - a i)) := funext fun i => by ring
  rw [he,line_sub,line_sub,line_diff]
  abel

end KS.Cover
