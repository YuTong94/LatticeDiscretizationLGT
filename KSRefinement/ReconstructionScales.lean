import KSRefinement.RoutePowers

/-!
# Two scales for deterministic reconstruction

U and X are the two-hundredth roots of the initial and current
inverse spacings. The total and non-Gaussian fields have different
growth in X. Keeping this distinction gives a decaying mixed term.
-/
noncomputable section
namespace KS.Reconstruction
open Real
variable {U X Y C B D : ℝ}

structure ScalePair (U X : ℝ) : Prop where
  initial : 1 ≤ U
  le : U ≤ X

namespace ScalePair
set_option maxRecDepth 4096

def total (U X : ℝ) := U^160 + X^101
def drift (U X : ℝ) := U^160 + X^3
def slip (U X : ℝ) := U^160 / X^98
def price (U X : ℝ) := U^160 / X + X^2
def residue (U X : ℝ) := U^480 / X^94

variable (h : ScalePair U X)
include h

theorem fine : 1 ≤ X := h.initial.trans h.le
theorem pos : 0 < X := zero_lt_one.trans_le h.fine
theorem start : 0 < U := zero_lt_one.trans_le h.initial
theorem total_pos : 0 < total U X := by
  have := h.pos
  unfold total
  positivity

theorem drift_pos : 0 < drift U X := by
  have := h.pos
  unfold drift
  positivity

theorem slip_pos : 0 < slip U X := div_pos (pow_pos h.start _) (pow_pos h.pos _)
theorem price_pos : 0 < price U X := add_pos (div_pos (pow_pos h.start _) h.pos) (pow_pos h.pos _)
theorem residue_pos : 0 < residue U X := div_pos (pow_pos h.start _) (pow_pos h.pos _)

theorem drift_le : drift U X ≤ total U X :=
  add_le_add le_rfl (pow_le_pow_right₀ h.fine (by decide : 3 ≤ 101))

theorem slip_drift : slip U X ≤ drift U X :=
  (div_le_self (pow_nonneg h.start.le 160) (one_le_pow₀ h.fine (n := 98))).trans
    (le_add_of_nonneg_right (pow_nonneg h.pos.le _))

theorem angle_le : total U X / X^200 ≤ 2 / U := by
  have hx := h.pos
  have hm : U^160 ≤ X^160 := pow_le_pow_left₀ h.start.le h.le _
  have hn := pow_le_pow_right₀ h.fine (by decide : 101 ≤ 160)
  have hs : total U X ≤ 2 * X^199 :=
    (show total U X ≤ 2 * X^160 by unfold total; linarith only [hm,hn]).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.fine (by decide)) zero_le_two)
  apply (div_le_div_of_nonneg_right hs (pow_nonneg hx.le _)).trans
  apply le_trans _ (div_le_div_of_nonneg_left zero_le_two h.start h.le)
  exact le_of_eq (by field_simp)

theorem total_mixed : total U X ≤ 2*U^160*X^101 := by
  have h₁ := le_mul_of_one_le_right (pow_nonneg h.start.le 160) (one_le_pow₀ h.fine (n := 101))
  have h₂ := le_mul_of_one_le_left (pow_nonneg h.pos.le 101) (one_le_pow₀ h.initial (n := 160))
  unfold total
  linarith only [h₁,h₂]

theorem drift_mixed : drift U X ≤ 2*U^160*X^3 := by
  have h₁ := le_mul_of_one_le_right (pow_nonneg h.start.le 160) (one_le_pow₀ h.fine (n := 3))
  have h₂ := le_mul_of_one_le_left (pow_nonneg h.pos.le 3) (one_le_pow₀ h.initial (n := 160))
  unfold drift
  linarith only [h₁,h₂]

theorem angle_slip : total U X / X^200 ≤ 2 * slip U X := by
  have hx := h.pos
  apply (div_le_div_of_nonneg_right h.total_mixed (pow_nonneg hx.le _)).trans
  calc
    _ = 2 * (U^160 / X^99) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg h.start.le _) (pow_pos hx _)
        (pow_le_pow_right₀ h.fine (by decide))) zero_le_two

theorem slip_price : slip U X ≤ price U X :=
  (div_le_div_of_nonneg_left (pow_nonneg h.start.le 160) h.pos
    (le_self_pow₀ h.fine (by decide : (98:ℕ) ≠ 0))).trans
      (le_add_of_nonneg_right (sq_nonneg _))

theorem slip_residue : slip U X ≤ residue U X :=
  div_le_div₀ (pow_nonneg h.start.le _) (pow_le_pow_right₀ h.initial (by decide))
    (pow_pos h.pos _) (pow_le_pow_right₀ h.fine (by decide))

theorem inverse_slip : 1 / X^200 ≤ slip U X :=
  div_le_div₀ (pow_nonneg h.start.le _) (one_le_pow₀ h.initial)
    (pow_pos h.pos _) (pow_le_pow_right₀ h.fine (by decide))

end ScalePair
end KS.Reconstruction
