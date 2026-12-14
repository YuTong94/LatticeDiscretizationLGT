import KSRefinement.RectangularDecay
import KSRefinement.Invertible

/-!
# A Gram gap from a local approximate section

The test vector is the uncorrected lift. An error of at most one
half in both Schur norms suffices, so no inverse is needed here.
-/
noncomputable section
namespace KS.Decay
open Finset
open scoped Matrix

variable {Z X Y : Type} [PseudoMetricSpace Z] [Fintype X] [Fintype Y]
  {p : X → Z} {q : Y → Z} {A B η : ℝ}

theorem mass_nonneg (v : X → ℝ) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_dot (v : X → ℝ) : v ⬝ᵥ v = mass v := by simp only [mass,dotProduct,sq]

theorem gram_mass (L : Matrix Y X ℝ) (v : Y → ℝ) :
    quad (L * Lᵀ) v = mass (Lᵀ *ᵥ v) := by
  rw [quad_as_mulVec]
  change v ⬝ᵥ ((L * Lᵀ) *ᵥ v) = _
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,mass_dot]

theorem ExpRows.mass_bound {R : Matrix X Y ℝ} (h : ExpRows p q η A R)
    (ht : ExpRows q p η B Rᵀ) (hη : 0 ≤ η) (ha : 0 ≤ A) (v : Y → ℝ) :
    mass (R *ᵥ v) ≤ A*B*mass v :=
  filling_mass R ha (h.plain hη) (ht.plain hη) v

theorem small_pair (u v : X → ℝ) (h : mass u ≤ (1/2)*(1/2)*mass v) :
    -(mass v / 2) ≤ v ⬝ᵥ u := by
  have he : (v ⬝ᵥ u)^2 ≤ mass v * mass u := sum_mul_sq_le_sq_mul_sq _ _ _
  have hx := he.trans (mul_le_mul_of_nonneg_left h (mass_nonneg _))
  by_contra! hn
  have hpos : 0 ≤ mass v / 2 := by exact div_nonneg (mass_nonneg _) zero_le_two
  have hs := pow_lt_pow_left₀ (show mass v / 2 < -(v ⬝ᵥ u) by linarith only [hn]) hpos
    (by decide : 2 ≠ 0)
  nlinarith only [hs,hx]

theorem approximate_gram [DecidableEq Y] {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
    (ha : 0 < A) (hb : 0 < B) (hη : 0 ≤ η)
    (hr : ExpRows p q η A R) (ht : ExpRows q p η B Rᵀ)
    (he : ExpRows q q η (1/2) (L*R-1)) (he' : ExpRows q q η (1/2) (L*R-1)ᵀ) :
    Gap (1/(4*A*B)) (L*Lᵀ) := by
  intro v
  rw [gram_mass]
  have h₀ := mass_nonneg v
  have hd := small_pair _ _ (he.mass_bound he' hη (by norm_num) v)
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,mass_dot,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose] at hd
  have hx : ((Lᵀ *ᵥ v) ⬝ᵥ (R *ᵥ v))^2 ≤ mass (Lᵀ *ᵥ v) * mass (R *ᵥ v) :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have hu := hx.trans (mul_le_mul_of_nonneg_left (hr.mass_bound ht hη ha.le v) (mass_nonneg _))
  have hl := pow_le_pow_left₀ (div_nonneg h₀ zero_le_two)
    (show mass v / 2 ≤ (Lᵀ *ᵥ v) ⬝ᵥ (R *ᵥ v) by linarith only [hd]) 2
  rcases h₀.eq_or_lt with hv|hv
  · rw [← hv,mul_zero]
    exact mass_nonneg _
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hv
  nlinarith only [hl,hu]

end KS.Decay
