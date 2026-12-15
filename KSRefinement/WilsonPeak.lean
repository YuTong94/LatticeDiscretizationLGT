import KSRefinement.WilsonPlaquette

/-!
# Sign of the plaquette equation at a maximum of the magnetic density
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson Energy Finset
open scoped RealInnerProductSpace Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ}
variable (U : Config N) (x : Vertex N) (i j : Fin 2)

theorem unit_parts (q : Quat) (h : ‖q‖ = 1) : q.re^2 + ‖q.im‖^2 = 1 := by
  have hh : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self,h,one_mul]
  rw [sq ‖_‖,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  rw [Quaternion.normSq_def'] at hh
  simp only [Quaternion.im_re,Quaternion.im_imI,Quaternion.im_imJ,Quaternion.im_imK]
  linarith

theorem unit_gap (q : Quat) (h : ‖q‖ = 1) : ‖q-1‖^2 = 2*(1-q.re) := by
  rw [norm_sub_sq_real,Quaternion.inner_def,star_one,mul_one,h,norm_one]
  ring

theorem gap_loss : ‖square U x - 1‖^2 = 2*loss U x := unit_gap _ (square_norm U x)

theorem flux_size : ‖flux U x‖^2 = 1 - (square U x).re^2 := by
  unfold flux
  linarith only [unit_parts _ (square_norm U x)]

theorem peak_flux (hx : loss U x ≤ 1) (y : Vertex N) (hy : loss U y ≤ loss U x) :
    ‖flux U y‖ ≤ ‖flux U x‖ := by
  unfold loss at hx hy
  have hh : (square U x).re^2 ≤ (square U y).re^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [flux_size,flux_size]
  exact sub_le_sub_left hh _

theorem skew_real {w : Quat} (hw : w.re = 0) (p : Quat) :
    (w*p).re = -⟪w,p.im⟫ := by
  rw [Quaternion.inner_def,Quaternion.im_star,mul_neg,Quaternion.neg_re,neg_neg,imag_eq,
    mul_sub,Quaternion.sub_re,Quaternion.mul_coe_eq_smul,Quaternion.smul_re,hw,
    smul_zero,sub_zero]

theorem aligned_sign {p q : Quat} (h : q.re = 0) (hle : ‖q‖ ≤ ‖p.im‖) :
    0 ≤ ((q-p.im)*p).re := by
  rw [skew_real (by rw [Quaternion.sub_re,h,Quaternion.im_re,sub_zero]),inner_sub_left,
    real_inner_self_eq_norm_mul_norm,neg_nonneg,sub_nonpos]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem rate_at_peak (hx : loss U x ≤ 1) (hm : ∀ y, loss U y ≤ loss U x) :
    0 ≤ (squareRate U x).re := by
  have he (y : Vertex N) (a : SU2) :
      0 ≤ ((carry a (flux U y) - flux U x) * square U x).re :=
    aligned_sign (by rw [carry_re]; rfl)
      ((carry_norm ..).le.trans (peak_flux U x hx y (hm y)))
  rw [squareRate,Quaternion.add_re,re_comm (square U x),leftFlux,rightFlux,add_mul,add_mul,
    Quaternion.add_re,Quaternion.add_re]
  exact add_nonneg (add_nonneg (he _ _) (he _ _)) (add_nonneg (he _ _) (he _ _))

end KS.WilsonHeat
