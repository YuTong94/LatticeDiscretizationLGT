import KSRefinement.TestGraph
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Maximum principle on test functions

At a nonpositive spatial minimum of the real part, the real part of Hf
is nonpositive. The argument only uses the pointwise second derivative
along the link orbit at the minimum. An application to arbitrary complex
multiples gives the sup norm estimate for the shifted operator.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Set Filter Topology Wilson Energy ComplexConjugate

theorem real_deriv {f : ℝ → ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s => (f s).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h

private theorem second_at_min {f g : ℝ → ℝ} {v : ℝ} (h : ∀ t, f 0 ≤ f t)
    (hd : ∀ t, HasDerivAt f (g t) t) (h₂ : HasDerivAt g v 0) : 0 ≤ v := by
  have hm : IsLocalMin f 0 := Eventually.of_forall h
  have hz := hm.hasDerivAt_eq_zero (hd 0)
  by_contra! hv
  have he := h₂.tendsto_slope_zero_right.eventually (gt_mem_nhds hv)
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis 0).eventually_iff.mp he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g hb hc.continuousOn fun x _ => hd x
  have hs := hb' hx
  change x⁻¹ • (g (0+x) - g 0) < 0 at hs
  rw [zero_add,hz,sub_zero,smul_eq_mul,hg] at hs
  exact not_lt.mpr (mul_nonneg (inv_nonneg.mpr hx.1.le) (div_nonneg
    (sub_nonneg.mpr (h b)) (sub_nonneg.mpr hb.le))) hs

variable {N : ℕ} {U : Config N}

theorem laplace_at_min {f : Wave N} (hf : Domain f) (hm : ∀ V, (f U).re ≤ (f V).re)
    (e : Link N) (j : Fin 3) : 0 ≤ (D e j (D e j f) U).re := by
  exact second_at_min (f := fun t => (f (turn e j t U)).re)
    (g := fun t => (D e j f (turn e j t U)).re)
    (fun t => by dsimp only; rw [turn_zero]; exact hm _) (fun t => real_deriv (hf.along.at_time _ _ _ t))
    (real_deriv (hf.twice e j U))

variable [NeZero N] {G a : ℝ} {f h : CF N}

theorem Graph.minimum (hf : Graph G a f h) (hG : 0 < G)
    (hm : ∀ V, (f U).re ≤ (f V).re) (hU : (f U).re ≤ 0) : (h U).re ≤ 0 := by
  rw [← hf.apply,H,Complex.add_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
  apply add_nonpos _ (mul_nonpos_of_nonneg_of_nonpos (potential_nonneg hG U) hU)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [Complex.re_sum]
  apply Finset.sum_nonpos
  intro e _
  rw [casimir,Complex.neg_re,Complex.re_sum,neg_nonpos]
  exact Finset.sum_nonneg fun j _ => laplace_at_min hf.domain hm e j

theorem by_phase {z : ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : ℂ, -(‖c‖*B) ≤ (c*z).re) : ‖z‖ ≤ B := by
  have hp := h (-conj z)
  rw [norm_neg,Complex.norm_conj,neg_mul,mul_comm (conj z),Complex.mul_conj,Complex.neg_re,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hp
  nlinarith [norm_nonneg z]

theorem phase_bound (c z : ℂ) {B : ℝ} (hz : ‖z‖ ≤ B) :
    -(‖c‖*B) ≤ (c*z).re := by
  have hm : ‖c*z‖ ≤ ‖c‖*B := (norm_mul c z).le.trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  exact (neg_le_neg hm).trans ((neg_le_neg (Complex.abs_re_le_norm _)).trans
    (neg_abs_le _))

theorem Graph.shift_min (hf : Graph G a f h) (hG : 0 < G) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ V, -B ≤ ((f+h) V).re) (U : Config N) : -B ≤ (f U).re := by
  obtain ⟨V,_,hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (Complex.continuous_re.comp f.continuous).continuousOn
  have hmin : ∀ W, (f V).re ≤ (f W).re := fun _ => hm (mem_univ _)
  apply le_trans _ (hmin U)
  by_cases hv : (f V).re ≤ 0
  · have hh := hf.minimum hG hmin hv
    have h' := hb V
    rw [ContinuousMap.add_apply,Complex.add_re] at h'
    linarith
  linarith

theorem Graph.shift_norm (hf : Graph G a f h) (hG : 0 < G) : ‖f‖ ≤ ‖f+h‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro U
  apply by_phase (norm_nonneg _)
  intro c
  apply (hf.smul c).shift_min hG (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ U
  intro V
  rw [← smul_add,ContinuousMap.smul_apply,smul_eq_mul]
  exact phase_bound _ _ ((f+h).norm_coe_le_norm V)

end KS.Hamiltonian.Poly
