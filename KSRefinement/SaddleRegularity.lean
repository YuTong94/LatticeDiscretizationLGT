import KSRefinement.SaddleInverse
import KSRefinement.TentMoment
import KSRefinement.AliasBlock

/-!
# The uniform H² × multiplier estimate for (G2)

The missing divergence term is controlled by the single derivative
moment of the vertex average. All constants are independent of N.
-/

noncomputable section
namespace KS.Fiber
open Real Finset Tent

variable {N : ℕ} {θ : Momentum} {a b : ℝ} {K : Links N →L[ℂ] Links N}

def second (θ : Momentum) (x : Links N) :=
  √(∑ m, (lambda θ m * ‖mode m x‖)^2)

def H2 (θ : Momentum) (x : Links N) := H1 θ x + second θ x

def regularity (a b : ℝ) := saddleCost a b + (1+16385*saddleCost a b) / a

theorem second_sq (θ : Momentum) (x : Links N) :
    second θ x ^ 2 = ∑ m, (lambda θ m * ‖mode m x‖)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem H2_nonneg (θ : Momentum) (x : Links N) : 0 ≤ H2 θ x :=
  add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

theorem le_H2 (θ : Momentum) (x : Links N) : ‖x‖ ≤ H2 θ x :=
  (le_H1 θ x).trans (le_add_of_nonneg_right (sqrt_nonneg _))

theorem H2_gradient (θ : Momentum) (x : Links N) :
    gradNorm θ x ≤ H2 θ x :=
  (grad_le_H1 θ x).trans (le_add_of_nonneg_right (sqrt_nonneg _))

namespace Quadratic
variable (q : Quadratic θ a b K)
include q

theorem second_bound (hd : Diagonal K) (x : Links N) :
    a * second θ x ≤ ‖full θ K x‖ := by
  have ha := q.positive
  have hs : 0 ≤ second θ x := sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,second_sq,mul_sum,sq_mode_sum]
  apply sum_le_sum
  intro m _
  rw [← mul_pow,← mul_assoc]
  have hl : 0 ≤ lambda θ m := lap_nonneg _ _
  exact pow_le_pow_left₀ (by positivity) (q.mode_bound hd _ _) 2

variable (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
include hN hθ

theorem H2_estimate (hd : Diagonal K) (x : Links N) (z : Vector) :
    H2 θ x + ‖z‖ ≤ regularity a b * (‖fixed θ K x + Lstar N θ z‖ + ‖L N θ x‖) := by
  let F := fixed θ K x + Lstar N θ z
  let D := ‖F‖ + ‖L N θ x‖
  have hs : H1 θ x + ‖z‖ ≤ saddleCost a b * D := q.saddle_bound hN hθ x z
  have hh := (q.second_bound hd x).trans (full_bound hN hθ K x z)
  have h₂ : second θ x ≤ (1+16385*saddleCost a b)/a * D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ q.positive,mul_comm]
    have hf : ‖fixed θ K x + Lstar N θ z‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    linarith only [hh,hf,hs,norm_nonneg z,grad_le_H1 θ x,
      show 0 ≤ H1 θ x from sqrt_nonneg _]
  change H1 θ x + second θ x + ‖z‖ ≤ regularity a b * D
  rw [add_right_comm,regularity,add_mul]
  exact add_le_add hs h₂

theorem G2 (hd : Diagonal K) (p : Pair N) :
    ∃! u : Pair N, saddle θ K u = p ∧
      H2 θ u.1 + ‖u.2‖ ≤ regularity a b * (‖p.1‖ + ‖p.2‖) := by
  have he := q.solve hN hθ p
  refine ⟨q.inverse hN hθ p,⟨he,?_⟩,fun u hu =>
    q.injective hN hθ (hu.1.trans he.symm)⟩
  have hh := q.H2_estimate hN hθ hd (q.inverse hN hθ p).1 (q.inverse hN hθ p).2
  rw [saddle_apply,Prod.mk.injEq] at he
  rwa [he.1,he.2] at hh

end Quadratic
end KS.Fiber
