import KSRefinement.WilsonForce
import KSRefinement.Block

/-!
# Quaternionic parallel transport in the adjoint representation
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

def carry (a : SU2) (q : Quat) := (a : Quat)*q*star (a : Quat)

theorem carry_re (a : SU2) (q : Quat) : (carry a q).re = q.re := by
  rw [carry,re_comm,← mul_assoc,Unitary.star_mul_self_of_mem a.property,one_mul]

theorem imag_eq (q : Quat) : q.im = q - (q.re : Quat) := by
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans (Quaternion.re_add_im _))

theorem carry_im (a : SU2) (q : Quat) : (carry a q).im = carry a q.im := by
  rw [imag_eq,carry_re,imag_eq,carry,carry,mul_sub,sub_mul,Quaternion.mul_coe_eq_smul,
    smul_mul_assoc,Unitary.mul_star_self_of_mem a.property]
  rw [← Quaternion.coe_mul_eq_smul,mul_one]

theorem carry_norm (a : SU2) (q : Quat) : ‖carry a q‖ = ‖q‖ := by
  rw [carry,norm_mul,norm_mul,norm_star,Block.norm_unit,one_mul,mul_one]

theorem carry_add (a : SU2) (q w : Quat) : carry a (q+w) = carry a q + carry a w := by
  rw [carry,carry,carry,mul_add,add_mul]

theorem carry_sub (a : SU2) (q w : Quat) : carry a (q-w) = carry a q - carry a w := by
  rw [carry,carry,carry,mul_sub,sub_mul]

theorem carry_neg (a : SU2) (q : Quat) : carry a (-q) = -carry a q := by
  rw [carry,carry,mul_neg,neg_mul]

theorem carry_smul (a : SU2) (r : ℝ) (q : Quat) : carry a (r • q) = r • carry a q := by
  rw [carry,carry,mul_smul_comm,smul_mul_assoc]

theorem carry_mul (a : SU2) (q w : Quat) : carry a (q*w) = carry a q * carry a w := by
  rw [carry,carry,carry,← mul_assoc,← mul_assoc, mul_assoc _ (star _),
    ← mul_assoc (star _),Unitary.star_mul_self_of_mem a.property,one_mul]

theorem carry_comp (a b : SU2) (q : Quat) : carry (a*b) q = carry a (carry b q) := by
  change (a : Quat)*b*q*star ((a : Quat)*b) = (a : Quat)*((b : Quat)*q*star (b : Quat))*star (a : Quat)
  simp only [star_mul,mul_assoc]

theorem carry_one (q : Quat) : carry 1 q = q := by
  change (1:Quat)*q*star (1:Quat) = q
  simp

theorem carry_cancel (a : SU2) (q : Quat) : carry a (carry a⁻¹ q) = q := by
  rw [← carry_comp,mul_inv_cancel,carry_one]

theorem carry_star (a : SU2) (q : Quat) : star (carry a q) = carry a (star q) := by
  simp only [carry,star_mul,star_star,mul_assoc]

theorem carry_back (a : SU2) (q : Quat) :
    carry a⁻¹ q = star (a : Quat)*q*(a : Quat) := by
  change star (a : Quat)*q*star (star (a : Quat)) = _
  rw [star_star]

theorem carry_apply (a : SU2) (q : Quat) :
    carry a q * (a : Quat) = (a : Quat)*q := by
  rw [carry,mul_assoc _ (star _),Unitary.star_mul_self_of_mem a.property,mul_one]

theorem project_left (a : SU2) (q : Quat) :
    q - ⟪(a:Quat),q⟫ • (a:Quat) = (q * star (a:Quat)).im * (a:Quat) := by
  rw [real_inner_comm,Quaternion.inner_def,imag_eq,sub_mul,mul_assoc,
    Unitary.star_mul_self_of_mem a.property,mul_one,Quaternion.coe_mul_eq_smul]

end KS.WilsonHeat
