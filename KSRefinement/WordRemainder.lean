import KSRefinement.LogRemainder

/-!
# A quadratic error for an arbitrary signed word of unit quaternions

First approximate the imaginary part of the product. Its bilinear
cross term costs exactly twice the product of the chord lengths.
Passing to the logarithm just once avoids a loss with word length.
-/

noncomputable section
namespace KS.Axial
open Wilson Hamiltonian
open scoped RealInnerProductSpace

def tangentCoord (i : Fin 3) (q : Q) := 2 * ⟪axisQ i,q⟫

theorem tangent_le (i : Fin 3) (q : Q) : |tangentCoord i q| ≤ 2*‖q‖ := by
  have h := congrArg norm (axisQ_sq i)
  rw [norm_mul,norm_neg,norm_one] at h
  have he : ‖axisQ i‖ = 1 := by nlinarith only [h,norm_nonneg (axisQ i)]
  rw [tangentCoord,abs_mul,abs_of_pos zero_lt_two]
  have hh := abs_real_inner_le_norm (axisQ i) q
  rw [he,one_mul] at hh
  exact mul_le_mul_of_nonneg_left hh zero_le_two

@[simp] theorem tangent_one (i : Fin 3) : tangentCoord i 1 = 0 := by
  fin_cases i <;> simp [tangentCoord,axisQ,Quaternion.inner_def]

theorem tangent_inv (i : Fin 3) (p : SU2) :
    tangentCoord i ((p⁻¹:SU2):Q) = -tangentCoord i p := by
  change tangentCoord i (star (p:Q)) = _
  fin_cases i <;> simp [tangentCoord,axisQ,Quaternion.inner_def,Quaternion.mul_re]

theorem tangent_sub (i : Fin 3) (p q : Q) :
    tangentCoord i (p-q) = tangentCoord i p - tangentCoord i q := by
  rw [tangentCoord,inner_sub_right,mul_sub]; rfl

theorem tangent_mul (i : Fin 3) (p q : SU2) :
    |tangentCoord i ((p*q:SU2):Q) - (tangentCoord i p + tangentCoord i q)| ≤
      2 * gap p * gap q := by
  have h := tangent_le i (((p:Q)-1)*((q:Q)-1))
  rw [norm_mul,← mul_assoc,sub_mul,mul_sub,mul_one,one_mul,tangent_sub,tangent_sub,
    tangent_sub,tangent_one,sub_zero,sub_sub] at h
  exact h

theorem tangent_error (i : Fin 3) (p : SU2) :
    |tangentCoord i p - component i p| ≤ 2 * logCost * gap p ^ 2 := by
  have h := (tangent_le i (logQ p - ((p:Q)-1))).trans
    (mul_le_mul_of_nonneg_left (log_error p) zero_le_two)
  rw [tangent_sub,tangent_sub,tangent_one,sub_zero,← mul_assoc,abs_sub_comm] at h
  exact h

structure LinearWord (i : Fin 3) (p : SU2) (s L : ℝ) : Prop where
  length : gap p ≤ L
  remainder : |tangentCoord i p - s| ≤ 2 * logCost * L^2

namespace LinearWord
variable {i : Fin 3} {p q : SU2} {s t L M : ℝ}

theorem one (i : Fin 3) : LinearWord i 1 0 0 := by
  refine ⟨gap_one.le,?_⟩
  change |tangentCoord i 1 - 0| ≤ _
  simp

theorem letter (i : Fin 3) (h : gap p ≤ L) : LinearWord i p (component i p) L := by
  have := logCost_pos
  exact ⟨h,(tangent_error _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (gap_nonneg _) h 2) (by positivity))⟩

theorem mono (h : LinearWord i p s L) (hL : L ≤ M) : LinearWord i p s M := by
  have := logCost_pos
  exact ⟨h.length.trans hL,h.remainder.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((gap_nonneg _).trans h.length) hL 2) (by positivity))⟩

theorem inv (h : LinearWord i p s L) : LinearWord i p⁻¹ (-s) L := by
  refine ⟨(gap_inv _).le.trans h.length,?_⟩
  rw [tangent_inv,neg_sub_neg,abs_sub_comm]
  exact h.remainder

theorem mul (h : LinearWord i p s L) (k : LinearWord i q t M) :
    LinearWord i (p*q) (s+t) (L+M) := by
  refine ⟨(gap_mul _ _).trans (add_le_add h.length k.length),?_⟩
  have hl := (gap_nonneg _).trans h.length
  have hm := (gap_nonneg _).trans k.length
  have he : |tangentCoord i ((p*q:SU2):Q) - (s+t)| ≤
      2*gap p*gap q + (2*logCost*L^2 + 2*logCost*M^2) :=
    (abs_sub_le (tangentCoord i ((p*q:SU2):Q))
    (tangentCoord i p + tangentCoord i q) (s+t)).trans
    (add_le_add (tangent_mul i p q) (by
      rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add h.remainder k.remainder)))
  have hc := mul_le_mul h.length k.length (gap_nonneg _) hl
  linarith only [he,hc,mul_nonneg hl hm,mul_le_mul_of_nonneg_right logCost_ge
    (mul_nonneg hl hm)]

theorem log_bound (h : LinearWord i p s L) : |s - component i p| ≤ 4 * logCost * L^2 := by
  have hh := (letter i h.length).remainder
  rw [abs_sub_comm] at hh
  have he := (abs_sub_le (component i p) (tangentCoord i p) s).trans
    (add_le_add hh h.remainder)
  rw [abs_sub_comm]
  linarith only [he]

end LinearWord
end KS.Axial
