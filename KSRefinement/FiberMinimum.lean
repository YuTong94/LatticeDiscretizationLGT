import KSRefinement.SaddleInverse

/-!
# Constrained minimality and gauge uniqueness

For a fixed coarse link, every minimizer has the same curl. The
projection condition selects a unique representative. Both facts
follow from a quadratic identity on the kernel of the constraint.
-/

noncomputable section
namespace KS.Fiber
open Real
open scoped InnerProductSpace

variable {N : ℕ} {θ : Momentum} {a b : ℝ} {K : Links N →L[ℂ] Links N}

def value (K : Links N →L[ℂ] Links N) (x : Links N) := (⟪x,K x⟫_ℂ).re

namespace Quadratic
variable (q : Quadratic θ a b K) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
include q hN hθ

theorem perpendicular {B : Vector} {v : Links N} (hv : L N θ v = 0) :
    ⟪v,K (q.lift hN hθ B)⟫_ℂ = 0 := by
  rw [eq_neg_of_add_eq_zero_left (q.constraints hN hθ B).1,inner_neg_right,
    ← link_adjoint,hv,inner_zero_left,neg_zero]

theorem pythagoras {B : Vector} {x : Links N} (hx : L N θ x = B) :
    value K x = value K (q.lift hN hθ B) + value K (x - q.lift hN hθ B) := by
  let y := q.lift hN hθ B
  have hy : L N θ y = B := (q.constraints hN hθ B).2.1
  have h : L N θ (x-y) = 0 := by rw [map_sub,hx,hy,sub_self]
  have hp : ⟪x-y,K y⟫_ℂ = 0 := q.perpendicular hN hθ h
  have hh := cross q.symm y (x-y) 1
  rw [one_smul,add_sub_cancel,hp,Complex.zero_re,mul_zero,add_zero,one_pow,one_mul] at hh
  exact hh

theorem minimal {B : Vector} {x : Links N} (hx : L N θ x = B) :
    value K (q.lift hN hθ B) ≤ value K x := by
  rw [q.pythagoras hN hθ hx]
  exact le_add_of_nonneg_right (q.nonneg _)

theorem curl_unique {B : Vector} {x : Links N} (hx : L N θ x = B)
    (he : value K x ≤ value K (q.lift hN hθ B)) :
    curl N θ x = curl N θ (q.lift hN hθ B) := by
  rw [q.pythagoras hN hθ hx] at he
  have hh : value K (x - q.lift hN hθ B) ≤ 0 := by linarith only [he]
  have hz := (q.lower _).trans hh
  rw [map_sub] at hz
  by_contra hn
  exact not_lt.mpr hz (mul_pos q.positive (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _))

theorem minimizing_unique {B : Vector} {x : Links N} (hx : L N θ x = B)
    (he : value K x ≤ value K (q.lift hN hθ B)) (hp : P N θ (divergence N θ x) = 0) :
    x = q.lift hN hθ B := by
  have h := G1 hN hθ (x - q.lift hN hθ B)
  obtain ⟨_,hl,hd⟩ := q.constraints hN hθ B
  rw [map_sub,q.curl_unique hN hθ hx he,sub_self,map_sub,map_sub,hp,hd,sub_zero,
    map_sub,hx,hl,sub_self] at h
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] at h
  have hh := (le_add_of_nonneg_right (energy_nonneg _ _)).trans h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))))

/-- A curl-free coarse input is reproduced modulo gauge as soon as
there exists a curl-free lift of that input. -/
theorem flat {B : Vector} {x : Links N} (hx : L N θ x = B) (hc : curl N θ x = 0) :
    curl N θ (q.lift hN hθ B) = 0 := by
  rw [← q.curl_unique hN hθ hx]
  · exact hc
  rw [value,q.annihilate hc,inner_zero_right,Complex.zero_re]
  exact q.nonneg _

end Quadratic
end KS.Fiber
