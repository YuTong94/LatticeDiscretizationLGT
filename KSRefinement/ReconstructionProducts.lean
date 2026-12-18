import KSRefinement.ReconstructionScales

/-!
# Products in the physical remainder

The rough square estimate retains a separate initial term for
induction. The finer estimates on the mixed and cubic terms allow
a polynomial cost in the initial inverse spacing.
-/
noncomputable section
namespace KS.Reconstruction
open Real
variable {U X Y C B D : ℝ}
namespace ScalePair
set_option maxRecDepth 4096
variable (h : ScalePair U X)
include h

theorem square_price : total U X ^ 2 / X^200 ≤ 2 * price U X := by
  have hx := h.pos
  have hu := h.start
  have he : U^160 ≤ X^199 := (pow_le_pow_left₀ hu.le h.le 160).trans
    (pow_le_pow_right₀ h.fine (by decide))
  have hh : total U X ^ 2 ≤ 2 * (U^160 * X^199 + (X^101)^2) := by
    unfold total
    nlinarith only [sq_nonneg (U^160-X^101),mul_le_mul_of_nonneg_left he (pow_nonneg hu.le 160)]
  apply (div_le_div_of_nonneg_right hh (pow_nonneg hx.le _)).trans_eq
  unfold price
  field_simp

theorem cube_residue : total U X ^ 3 / (X^200)^2 ≤ 8 * residue U X := by
  have hx := h.pos
  have hu := h.start
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ h.total_pos.le h.total_mixed 3)
    (by positivity : 0 ≤ (X^200)^2)).trans
  calc
    _ = 8 * (U^480 / X^97) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg hu.le _) (pow_pos hx _)
        (pow_le_pow_right₀ h.fine (by decide))) (by norm_num)

theorem mixed_residue : drift U X * total U X / X^200 ≤ 4 * residue U X := by
  have hx := h.pos
  have hu := h.start
  apply (div_le_div_of_nonneg_right
    (mul_le_mul h.drift_mixed h.total_mixed h.total_pos.le (by positivity))
    (by positivity : 0 ≤ X^200)).trans
  calc
    _ = 4 * (U^320 / X^96) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div₀ (pow_nonneg hu.le _) (pow_le_pow_right₀ h.initial (by decide))
        (pow_pos hx _) (pow_le_pow_right₀ h.fine (by decide))) (by norm_num)

theorem quadratic_bound {p : ℝ} (hp : 0 ≤ p)
    (hp' : X^200 * p ≤ C * total U X) :
    X^200 * p^2 ≤ 2 * C^2 * price U X := by
  have hx := h.pos
  calc
    _ = (X^200*p)^2 / X^200 := by field_simp
    _ ≤ (C*total U X)^2 / X^200 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp' _) (by positivity)
    _ = C^2 * (total U X^2 / X^200) := by rw [mul_pow,mul_div_assoc]
    _ ≤ C^2 * (2 * price U X) := mul_le_mul_of_nonneg_left h.square_price (sq_nonneg _)
    _ = _ := by ring

theorem cubic_bound {p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hp' : X^200 * p ≤ C * total U X) :
    X^200 * p^3 ≤ 8 * C^3 * residue U X := by
  have hx := h.pos
  calc
    _ = (X^200*p)^3 / (X^200)^2 := by field_simp
    _ ≤ (C*total U X)^3 / (X^200)^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp' _) (by positivity)
    _ = C^3 * (total U X^3 / (X^200)^2) := by rw [mul_pow,mul_div_assoc]
    _ ≤ C^3 * (8 * residue U X) :=
      mul_le_mul_of_nonneg_left h.cube_residue (pow_nonneg hC _)
    _ = _ := by ring

theorem mixed_bound {p q d : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : X^200 * p ≤ C * total U X) (hq' : X^200 * q ≤ C * total U X)
    (hd : X^200 * d ≤ C * drift U X) :
    X^200 * d * (p+q) ≤ 8 * C^2 * residue U X := by
  have hx := h.pos
  have hh : X^200 * (p+q) ≤ 2 * (C*total U X) := by rw [mul_add,two_mul]; exact add_le_add hp' hq'
  calc
    _ = (X^200*d)*(X^200*(p+q))/X^200 := by field_simp
    _ ≤ C * drift U X * (2*(C*total U X)) / X^200 := div_le_div_of_nonneg_right
      (mul_le_mul hd hh (by positivity) (mul_nonneg hC h.drift_pos.le)) (by positivity)
    _ = 2 * C^2 * (drift U X * total U X / X^200) := by ring
    _ ≤ 2 * C^2 * (4 * residue U X) :=
      mul_le_mul_of_nonneg_left h.mixed_residue (by positivity)
    _ = _ := by ring

end ScalePair
end KS.Reconstruction
