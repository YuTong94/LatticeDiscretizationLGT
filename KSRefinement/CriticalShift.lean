import KSRefinement.Homogeneous
import KSRefinement.Minimum

/-!
# Displacement under a change of homogeneous input

Compare the old energy with the perturbed energy at the two solutions.
A quadratic gap and the first-difference estimate for the perturbation
suffice. Only the total perturbation appears in this argument.
-/

noncomputable section
namespace KS.Envelope
open Finset Metric Real KS.Decay

variable {E : Type} [NormedAddCommGroup E] {X : Type} [Fintype X]
    {R g t u J L r : ℝ} {n : ℕ} {P : E → ℝ}

theorem displacement {x y : E} (hp : Order R n J P) (hg : 0 < g)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : ‖x‖ ≤ R*t) (hy : ‖y‖ ≤ R*t)
    (h : g * ‖y-x‖^2 ≤ u * (P x - P y)) :
    ‖y-x‖ ≤ (J/g) * t^n := by
  have hj := hp.pos
  by_cases he : y = x
  · rw [he,sub_self,norm_zero]
    positivity
  have hh : u * (P x - P y) ≤ |P x - P y| := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hu).trans
      (mul_le_of_le_one_left (abs_nonneg _) hu')
  have hb := (h.trans hh).trans (hp.bound ht ht' hx hy)
  rw [norm_sub_rev x y,sq,← mul_assoc] at hb
  have hlt := le_of_mul_le_mul_right hb (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  rw [div_mul_eq_mul_div,le_div_iff₀ hg,mul_comm]
  exact hlt

theorem mass_bound (v : X → ℝ) : ‖v‖^2 ≤ mass v := by
  have hp : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _
  have hv : ‖v‖ ≤ √(mass v) := by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    apply le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (sq_sqrt hp)

/-- The chart map χ may keep all rooted coordinates at once. Its
two-point bound is used only on the pair of actual configurations. -/
theorem gap_compare {Φ : (X → ℝ) → ℝ} {χ : (X → ℝ) → E} {x y : X → ℝ}
    (hg : 0 < g) (hl : 0 < L) (hc : ‖χ y - χ x‖ ≤ L * ‖y-x‖)
    (h₀ : Φ x + g * mass (y-x)/2 ≤ Φ y)
    (h₁ : Φ y + u * P (χ y) ≤ Φ x + u * P (χ x)) :
    g / (2 * L^2) * ‖χ y - χ x‖^2 ≤ u * (P (χ x) - P (χ y)) := by
  have he : ‖χ y - χ x‖^2 ≤ L^2 * mass (y-x) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (mass_bound _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ g / (2 * L^2))).trans ?_
  rw [show g/(2*L^2)*(L^2*mass (y-x)) = g*mass (y-x)/2 by field_simp; ring]
  linarith only [h₀,h₁]

theorem critical_displacement [DecidableEq X] (Φ : (X → ℝ) → ℝ) (F : (X → ℝ) → X → ℝ)
    (A : (X → ℝ) → Matrix X X ℝ)
    (grad : ∀ z ∈ closedBall (0 : X → ℝ) r, ∃ D : (X → ℝ) →L[ℝ] ℝ,
      HasFDerivAt Φ D z ∧ ∀ v, D v = ∑ i, v i * F z i)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) r,
      HasFDerivAt F (Matrix.toLin' (A z)).toContinuousLinearMap z)
    (gap : ∀ z ∈ closedBall (0 : X → ℝ) r, Gap g (A z))
    {χ : (X → ℝ) → E} {x y : X → ℝ} (hx : x ∈ closedBall (0 : X → ℝ) r)
    (hy : y ∈ closedBall (0 : X → ℝ) r) (hfx : F x = 0)
    (hp : Order R n J P) (hg : 0 < g) (hl : 0 < L)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hc : ‖χ y - χ x‖ ≤ L * ‖y-x‖) (hcx : ‖χ x‖ ≤ R*t) (hcy : ‖χ y‖ ≤ R*t)
    (h₁ : Φ y + u * P (χ y) ≤ Φ x + u * P (χ x)) :
    ‖χ y - χ x‖ ≤ (J/(g / (2 * L^2))) * t^n :=
  displacement hp (by positivity) ht ht' hu hu' hcx hcy
    (gap_compare hg hl hc (critical_growth Φ F A grad deriv gap hx hy hfx) h₁)

end KS.Envelope
