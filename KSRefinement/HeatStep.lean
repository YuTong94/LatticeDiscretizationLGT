import KSRefinement.HeatOscillation

/-!
# One-step estimate in the uniform operator norm

The derivative is estimated by the potential increment in the original
positive semigroup. The result first holds on finite electric spectral
sums. Density then gives the bound on every continuous test function.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter

variable {N : ℕ} [NeZero N] {G a t s ε : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

def damp (G a t : ℝ) (U : Config N) := exp (-t * potential G a U)

theorem damp_pos (G a t : ℝ) (U : Config N) : 0 < damp G a t U := exp_pos _

theorem damp_le (hg : 0 < G) (ht : 0 ≤ t) (U : Config N) : damp G a t U ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
    (potential_nonneg hg U))

def damping (N : ℕ) [NeZero N] (G a t : ℝ) : CF N :=
  ⟨fun U => (damp G a t U:ℂ),Complex.continuous_ofReal.comp
    (continuous_const.mul (potential_cont G a)).rexp⟩

def alternate (a t : ℝ) : CF N →L[ℂ] CF N :=
  (ContinuousLinearMap.mul ℂ (CF N) (damping N G a t)).comp (P.S t)

theorem alternate_apply (a t : ℝ) (f : CF N) (U : Config N) :
    P.alternate a t f U = (damp G a t U:ℂ) * P.S t f U := rfl

theorem alternate_le (a : ℝ) (ht : 0 ≤ t) (f : CF N) : ‖P.alternate a t f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro U
  rw [alternate_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg (damp_pos _ _ _ _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damp_le hG ht U)).trans
    (((P.S t f).norm_coe_le_norm _).trans (P.contraction ht f))

theorem defect_le (f : CF N) (U : Config N) (hs : s ∈ Icc 0 t)
    (h : (B.S s (increment N G a U) U).re ≤ ε) :
    ‖B.defect P t f U s‖ ≤ ε*‖f‖ := by
  rw [defect,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  have hh : exp ((s-t)*potential G a U) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (potential_nonneg hG U))
  refine (mul_le_of_le_one_left (norm_nonneg _) hh).trans ?_
  refine (B.dominated (g := (‖f‖:ℂ) • increment N G a U) hs.1 ?_ U).trans ?_
  · intro V
    have hf := ((P.S (t-s) f).norm_coe_le_norm V).trans
      (P.contraction (sub_nonneg.mpr hs.2) f)
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.one_apply,smul_eq_mul,mul_one,norm_mul,increment_apply,← Complex.ofReal_mul,
      Complex.ofReal_re,valCF_apply]
    rw [mul_comm ‖f‖]
    exact mul_le_mul_of_nonneg_left hf (norm_nonneg _)
  rw [map_smul,ContinuousMap.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem band_error (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h : ∀ s ∈ Icc 0 t, ∀ U, (B.S s (increment N G a U) U).re ≤ ε)
    {f : CF N} (hf : f ∈ P.band) :
    ‖B.S t f - P.alternate a t f‖ ≤ ε * t * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro U
  have hd := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (fun _ hx => B.tilt_derivative P hf U hx)
    (fun s hs => B.defect_le P f U (Ico_subset_Icc_self hs) (h s (Ico_subset_Icc_self hs) U))
    t (right_mem_Icc.mpr ht)
  rw [ContinuousMap.sub_apply,alternate_apply,show ε*t*‖f‖ = ε*‖f‖*t by ring]
  simpa only [tilt,bridge,sub_self,zero_mul,exp_zero,Complex.ofReal_one,one_mul,initial,
    sub_zero,zero_sub,damp] using hd

theorem local_error (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ f : CF N,
    ‖B.S t f - P.alternate a t f‖ ≤ ε * t * ‖f‖ := by
  obtain ⟨δ,hδ,h⟩ := B.small_increment hε
  refine ⟨δ,hδ,fun t ht f => ?_⟩
  refine P.induction_on f (isClosed_le
    ((B.S t).continuous.sub (P.alternate a t).continuous).norm
    (continuous_const.mul continuous_norm)) fun g hg => ?_
  exact B.band_error P ht.1 hε.le (fun s hs => h s ⟨hs.1,hs.2.trans ht.2⟩) hg

end KS.Hamiltonian.Poly.Family
