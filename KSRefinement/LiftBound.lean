import KSRefinement.AbsoluteRows

/-!
# The passage from the Gaussian circulation estimate (1) to (16)

The tree loop at each fine input is filled by a finite sum of plaquettes.
Only a bound on their number and a bound on their distances to the ancestor
are needed. We keep the unweighted estimate separate so the displacement
penalty is used on just one leg of the Taylor tensor.
-/

noncomputable section
namespace KS.Rooted
open Finset Real

variable {L : Type} {r : L → ℕ} {μ γ n C : ℝ} {P : L → L → ℝ}

def loss (n : ℝ) (D : ℕ) : ℝ := n ^ (-2:ℝ) * (1 + (D:ℝ))^2

def offset (μ n : ℝ) (D : ℕ) : ℝ := exp (μ * D / n)

structure LiftBound (r : L → ℕ) (μ n C : ℝ) (P : L → L → ℝ) : Prop where
  decay : 0 < μ
  scale : 2 ≤ n
  constant : 0 ≤ C
  leg : ∀ i, Leg μ r (P i) (C * loss n (r i)) (offset μ n (r i))

/-- A signed filling at one input, allowing multiplicities via distinct
indices. The plaquette-dependent distance is measured on the coarse grid. -/
structure Filling {L : Type} (r : L → ℕ) (γ n A B c : ℝ)
    (D : ℕ) (row : L → ℝ) where
  J : Type
  s : Finset J
  d : J → L → ℕ
  curl : J → L → ℝ
  count : (s.card : ℝ) ≤ A * (1+(D:ℝ))^2
  centers : ∀ j ∈ s, ∀ y, (r y : ℝ) ≤ d j y + (D:ℝ)/n + c
  gaussian : ∀ j ∈ s, Mass (fun y => weight γ (d j) y * |curl j y|) (B*n^(-2:ℝ))
  stokes : ∀ y, |row y| ≤ ∑ j ∈ s, |curl j y|

namespace Filling
variable {A B c : ℝ} {D : ℕ} {row : L → ℝ}
    (T : Filling r γ n A B c D row)

include T

theorem plain (hγ : 0 ≤ γ) (hn : 0 < n) (hB : 0 ≤ B) :
    Mass (fun y => |row y|) (A * B * loss n D) := by
  have hm (j) (hj : j ∈ T.s) : Mass (fun y => |T.curl j y|) (B*n^(-2:ℝ)) := by
    apply (T.gaussian j hj).smaller (fun _ => abs_nonneg _)
    intro y
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (by positivity))
  have h := Mass.sum (F := fun j y => |T.curl j y|) (a := fun _ => B*n^(-2:ℝ)) hm
  refine (h.smaller (fun _ => abs_nonneg _) T.stokes).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right T.count (by positivity : 0 ≤ B*n^(-2:ℝ))).trans_eq
    (by unfold loss; ring)

theorem weighted (hμ : 0 < μ) (hl : μ ≤ γ) (hn : 0 < n) (hB : 0 ≤ B) :
    Mass (fun y => weight μ r y * |row y|) (offset μ n D * (exp (μ*c)*A*B*loss n D)) := by
  let E := offset μ n D * exp (μ*c)
  have hE : 0 < E := mul_pos (exp_pos _) (exp_pos _)
  have hw (j) (hj : j ∈ T.s) (y : L) : weight μ r y ≤ E * weight γ (T.d j) y := by
    unfold E offset weight
    rw [← exp_add,← exp_add,exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (T.centers j hj y) hμ.le
    rw [mul_add,mul_add,mul_div_assoc'] at he
    linarith only [he,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (T.d j y) : (0:ℝ) ≤ _)]
  have h := Mass.sum (s := T.s) (F := fun j y => weight γ (T.d j) y * |T.curl j y|)
    (a := fun _ => B*n^(-2:ℝ)) T.gaussian
  refine ((h.scale hE.le).smaller
    (fun _ => mul_nonneg (weight_pos _ _ _).le (abs_nonneg _)) ?_).mono ?_
  · intro y
    refine (mul_le_mul_of_nonneg_left (T.stokes y) (weight_pos _ _ _).le).trans ?_
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw j hj y) (abs_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T.count
    (by positivity : 0 ≤ B*n^(-2:ℝ))) hE.le).trans_eq (by unfold E loss; ring)

theorem estimate (hμ : 0 < μ) (hl : μ ≤ γ) (hn : 0 < n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : 0 ≤ c) : Leg μ r row (exp (μ*c)*A*B*loss n D) (offset μ n D) := by
  refine ⟨(T.plain (hμ.le.trans hl) hn hB).mono ?_,T.weighted hμ hl hn hB⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hA (one_le_exp (mul_nonneg hμ.le hc))) hB)
    (by unfold loss; positivity)

end Filling

theorem from_circulations {A B c : ℝ} (hμ : 0 < μ) (hl : μ ≤ γ) (hn : 2 ≤ n)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (T : ∀ i, Filling r γ n A B c (r i) (P i)) :
    LiftBound r μ n (exp (μ*c)*A*B) P :=
  ⟨hμ,hn,by positivity,fun i => (T i).estimate hμ hl (lt_of_lt_of_le zero_lt_two hn) hA hB hc⟩

end KS.Rooted
