import KSRefinement.RoundedResponse
import KSRefinement.Comparison

/-!
# Total variation from the absolute response

Use countably many parameter values to get a simultaneous bound on each
fiber. Integrating that bound gives a uniform log ratio at the endpoints.
A symmetric inequality for the two densities and the complementary event
give the factor 1/2 in the manuscript's convention for total variation.
-/

noncomputable section
namespace KS.Response
open Filter Set MeasureTheory Real

theorem Tilt.continuous_deriv {g : ℝ → ℝ} {D : ℝ} (h : Tilt g D) : Continuous (deriv g) := by
  apply LipschitzWith.continuous (K := (D^2).toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (sq_nonneg D)]
  exact h.variation x y

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : ℝ → Measure α}
  {G : α → ℝ → ℝ} {z : ℝ → ℝ} {D : ℝ}

theorem endpoint_log (hz : Tilt z D) (hg : ∀ᵐ b ∂μ, Tilt (G b) D)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ν x ≠ 0)
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ν x ≪ μ ∧ μ ≪ ν x) :
    ∀ᵐ b ∂μ, |(G b 1 - z 1) - (G b 0 - z 0)| ≤ ∫ x in (0:ℝ)..1, responseNorm ν G z x := by
  have hr := (response_lipschitz hz hg hn hac).continuousOn
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) 1)
  have hall : ∀ᵐ b ∂μ, ∀ x ∈ s,
      |deriv (G b) x.val - deriv z x.val| ≤ responseNorm ν G z x.val := by
    apply (ae_ball_iff hs).mpr
    intro x _
    have hB : ∀ᵐ b ∂ν x, |deriv (G b) x.val - deriv z x.val| ≤ D+D := by
      filter_upwards [hg.filter_mono (hac x x.property).1.ae_le] with b hb
      exact (abs_sub _ _).trans (add_le_add (hb.bound _ x.property) (hz.bound _ x.property))
    exact (ae_le_essSup (isBoundedUnder_of_eventually_le hB)).filter_mono
      (hac x x.property).2.ae_le
  filter_upwards [hg,hall] with b hb hs'
  let f := fun x => deriv (G b) x - deriv z x
  have hf : Continuous f := hb.continuous_deriv.sub hz.continuous_deriv
  have hu (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |f x| ≤ responseNorm ν G z x := by
    have hcl := isClosed_le (hf.abs.comp (continuous_subtype_val (p := fun y => y ∈ Icc (0:ℝ) 1)))
      (continuousOn_iff_continuous_restrict.mp hr)
    exact closure_minimal (fun y hy => hs' y hy) hcl (hd (⟨x,hx⟩ : Icc (0:ℝ) 1))
  have he : (∫ x in (0:ℝ)..1, f x) = (G b 1 - z 1) - (G b 0 - z 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G b x - z x)
    · rw [uIcc_of_le zero_le_one]
      exact fun x hx => (hb.diff _ hx).hasDerivAt.sub (hz.diff _ hx).hasDerivAt
    · exact hf.intervalIntegrable _ _
  rw [← he]
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one (hf.abs.intervalIntegrable _ _) _ hu
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

private theorem exp_gap {x y L : ℝ} (h : |x-y| ≤ L) :
    2 * (exp x - exp y) ≤ L * (exp x + exp y) := by
  rcases le_total x y with he | he
  · exact (mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (sub_nonpos.mpr (exp_le_exp.mpr he))).trans
        (mul_nonneg ((abs_nonneg _).trans h) (by positivity))
  let f := fun d => d * (exp d + 1) - 2 * (exp d - 1)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun d =>
      1 * (exp d + 1) + d * exp d - 2 * exp d) (convex_Ici 0)
    · unfold f
      fun_prop
    · intro d _
      exact (((hasDerivAt_id d).mul ((Real.hasDerivAt_exp d).add_const 1)).sub
        (((Real.hasDerivAt_exp d).sub_const 1).const_mul 2)).hasDerivWithinAt
    · intro d _
      have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d)) (exp_pos d).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos d).ne'] at hv
      linarith
  have hd := hm left_mem_Ici (mem_Ici.mpr (sub_nonneg.mpr he)) (sub_nonneg.mpr he)
  have ht := mul_le_mul_of_nonneg_right hd (exp_pos y).le
  have hh : exp (x-y) * exp y = exp x := by rw [← exp_add, sub_add_cancel]
  simp only [f, exp_zero, zero_mul, sub_self, mul_zero] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (by positivity))
  linear_combination ht + (x-y-2) * hh

/-- Exact endpoint densities with respect to the common coarse reference measure. -/
theorem tv_from_response (hz : Tilt z D) (hg : ∀ᵐ b ∂μ, Tilt (G b) D)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, IsProbabilityMeasure (ν x))
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ν x ≪ μ ∧ μ ≪ ν x)
    (hi : ∀ x ∈ Icc (0:ℝ) 1, Integrable (fun b => exp (G b x - z x)) μ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, ∀ s : Set α, MeasurableSet s →
      (ν x).real s = ∫ b in s, exp (G b x - z x) ∂μ) :
    Comparison.tv (ν 0) (ν 1) ≤ (∫ x in (0:ℝ)..1, responseNorm ν G z x) / 2 := by
  let L := ∫ x in (0:ℝ)..1, responseNorm ν G z x
  have hn (x) (hx : x ∈ Icc (0:ℝ) 1) : ν x ≠ 0 := by
    letI := hp x hx
    exact IsProbabilityMeasure.ne_zero _
  have he := endpoint_log hz hg hn hac
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  letI := hp 0 h₀
  letI := hp 1 h₁
  have bound (s : Set α) (hs : MeasurableSet s) :
      2 * |(ν 0).real s - (ν 1).real s| ≤ L * ((ν 0).real s + (ν 1).real s) := by
    rw [hd 0 h₀ s hs, hd 1 h₁ s hs]
    have h₀' := (hi 0 h₀).integrableOn (s := s)
    have h₁' := (hi 1 h₁).integrableOn (s := s)
    rw [← integral_sub h₀' h₁', ← integral_add h₀' h₁']
    apply (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs zero_le_two).trans
    rw [← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae ((h₀'.sub h₁').abs.const_mul _) ((h₀'.add h₁').const_mul _)
    filter_upwards [ae_restrict_of_ae he] with b hb
    simp only [Pi.sub_apply, Pi.add_apply]
    rcases le_total (G b 0 - z 0) (G b 1 - z 1) with e | e
    · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr e)), neg_sub, add_comm]
      exact exp_gap hb
    · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr e))]
      exact exp_gap (by rwa [abs_sub_comm])
  apply Comparison.tv_le
  intro s hs
  have hc := bound sᶜ hs.compl
  rw [measureReal_compl hs, measureReal_compl hs, measureReal_univ_eq_one,
    measureReal_univ_eq_one,
    sub_sub_sub_cancel_left, abs_sub_comm] at hc
  change _ ≤ L / 2
  linarith only [bound s hs,hc]

end KS.Response
