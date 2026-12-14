import KSRefinement.FiberLift

/-!
# The gauge-fixed quadratic form in the saddle system

The Hessian bounds are expressed directly on each Fourier fiber.
Gauge annihilation follows from the bounds, including at zero frequency.
-/

noncomputable section
namespace KS.Fiber
open Real
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ} {θ : Momentum} {a b : ℝ}
    {K : Links N →L[ℂ] Links N}

/-- Normalize the comparison constants to straddle 1. -/
structure Quadratic (θ : Momentum) (a b : ℝ) (K : Links N →L[ℂ] Links N) : Prop where
  positive : 0 < a
  small : a ≤ 1
  large : 1 ≤ b
  symm : ∀ x y, ⟪K x,y⟫_ℂ = ⟪x,K y⟫_ℂ
  lower : ∀ x, a * ‖curl N θ x‖^2 ≤ (⟪x,K x⟫_ℂ).re
  upper : ∀ x, (⟪x,K x⟫_ℂ).re ≤ b * ‖curl N θ x‖^2

def fixed (θ : Momentum) (K : Links N →L[ℂ] Links N) :=
  K + (grad N θ).comp ((P N θ).comp (divergence N θ))

def full (θ : Momentum) (K : Links N →L[ℂ] Links N) :=
  K + (grad N θ).comp (divergence N θ)

theorem fixed_apply (θ : Momentum) (K : Links N →L[ℂ] Links N) (x : Links N) :
    fixed θ K x = K x + grad N θ (P N θ (divergence N θ x)) := rfl

theorem full_apply (θ : Momentum) (K : Links N →L[ℂ] Links N) (x : Links N) :
    full θ K x = K x + grad N θ (divergence N θ x) := rfl

theorem re_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

theorem cross {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} (hs : ∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ) (x y : E) (t : ℝ) :
    (⟪x + t • y,A (x + t • y)⟫_ℂ).re =
      (⟪x,A x⟫_ℂ).re + 2 * t * (⟪y,A x⟫_ℂ).re + t^2 * (⟪y,A y⟫_ℂ).re := by
  have he : (⟪x,A y⟫_ℂ).re = (⟪y,A x⟫_ℂ).re := by rw [← hs]; exact inner_re_symm (𝕜 := ℂ) (A x) y
  rw [map_add,ContinuousLinearMap.map_smul_of_tower,inner_add_left,inner_add_right,
    inner_add_right]
  simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,he]
  ring

namespace Quadratic
variable (q : Quadratic θ a b K)
include q

theorem nonneg (x : Links N) : 0 ≤ (⟪x,K x⟫_ℂ).re :=
  (mul_nonneg q.positive.le (sq_nonneg _)).trans (q.lower x)

theorem annihilate {x : Links N} (hx : curl N θ x = 0) : K x = 0 := by
  have he := q.upper x
  rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  have hz := le_antisymm he (q.nonneg x)
  by_contra hn
  let t := -((⟪K x,K (K x)⟫_ℂ).re + 1) / (2*‖K x‖^2)
  have ht := q.nonneg (K x + t • x)
  rw [cross q.symm,← q.symm x (K x),re_self,hz,mul_zero,add_zero] at ht
  have hp : 0 < ‖K x‖ := norm_pos_iff.mpr hn
  have hv : 2*t*‖K x‖^2 = -((⟪K x,K (K x)⟫_ℂ).re + 1) := by
    unfold t
    rw [mul_comm (2:ℝ),mul_assoc,div_mul_cancel₀ _ (by positivity)]
  linarith only [ht,hv]

theorem gradient (v : Scalar N) : K (grad N θ v) = 0 := q.annihilate (exact θ v)

theorem full_lower (x : Links N) :
    a * energy θ x ≤ (⟪x,full θ K x⟫_ℂ).re := by
  rw [← gradNorm_sq,hodge,full_apply,inner_add_right,Complex.add_re,← inner_conj_symm x
    (grad N θ (divergence N θ x)),angular,Complex.conj_re,re_self,mul_add]
  exact add_le_add (q.lower _) (mul_le_of_le_one_left (sq_nonneg _) q.small)

variable (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
include hN hθ

theorem fixed_symm (x y : Links N) : ⟪fixed θ K x,y⟫_ℂ = ⟪x,fixed θ K y⟫_ℂ := by
  rw [fixed_apply,fixed_apply,inner_add_left,inner_add_right,q.symm,angular,
    P_selfadjoint hN hθ,← inner_conj_symm x (grad N θ _),angular,inner_conj_symm]

omit q in
theorem fixed_value {K : Links N →L[ℂ] Links N} (x : Links N) :
    (⟪x,fixed θ K x⟫_ℂ).re = (⟪x,K x⟫_ℂ).re + ‖P N θ (divergence N θ x)‖^2 := by
  rw [fixed_apply,inner_add_right,Complex.add_re,← inner_conj_symm x (grad N θ _),
    angular,Complex.conj_re,← P_orthogonal (P_ker hN hθ _),re_self]

theorem fixed_lower (x : Links N) :
    a * (‖curl N θ x‖^2 + ‖P N θ (divergence N θ x)‖^2) ≤ (⟪x,fixed θ K x⟫_ℂ).re := by
  rw [fixed_value hN hθ,mul_add]
  exact add_le_add (q.lower _) (mul_le_of_le_one_left (sq_nonneg _) q.small)

theorem fixed_nonneg (x : Links N) : 0 ≤ (⟪x,fixed θ K x⟫_ℂ).re :=
  (mul_nonneg q.positive.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (q.fixed_lower hN hθ _)

theorem fixed_upper (x : Links N) : (⟪x,fixed θ K x⟫_ℂ).re ≤ b * energy θ x := by
  rw [fixed_value hN hθ,← gradNorm_sq,hodge,mul_add]
  exact add_le_add (q.upper _) ((pow_le_pow_left₀ (norm_nonneg _) (P_bound hN hθ _) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) q.large))

end Quadratic
end KS.Fiber
