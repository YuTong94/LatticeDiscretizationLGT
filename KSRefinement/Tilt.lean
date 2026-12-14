import KSRefinement.Response
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Bounded exponential tilts in §11.4

Take the finite measure at interpolation parameter zero as reference and
put X = -D. Its log Laplace integral is the cumulant generating function.
Bounding the variance gives uniform continuity of the slopes even when the
support of the conditional law contains infinitely many backgrounds.
-/

noncomputable section
namespace KS.Response
open Filter Set MeasureTheory ProbabilityTheory Real

/-- The log integral and a modulus for its derivative on the entire interval. -/
structure Tilt (g : ℝ → ℝ) (D : ℝ) : Prop extends LogIntegral g D where
  variation : ∀ x y : ℝ, |deriv g x - deriv g y| ≤ D^2 * |x-y|

section
variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
  {X : Ω → ℝ} {D : ℝ}

private theorem exp_int (hX : AEMeasurable X ρ) (hb : ∀ᵐ w ∂ρ, |X w| ≤ D) (t : ℝ) :
    Integrable (fun w => exp (t * X w)) ρ := by
  refine (integrable_const (exp (|t| * D))).mono' ?_ ?_
  · exact (aemeasurable_const.mul hX).exp.aestronglyMeasurable
  · filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hw (abs_nonneg _)))

omit [IsFiniteMeasure ρ] in
private theorem tilt_mean {Y : Ω → ℝ} {C : ℝ} (hρ : ρ ≠ 0)
    {t : ℝ} (ht : Integrable (fun w => exp (t * X w)) ρ)
    (hb : ∀ᵐ w ∂ρ, |Y w| ≤ C) :
    |(∫ w, Y w * exp (t * X w) ∂ρ) / mgf X ρ t| ≤ C := by
  have hp := mgf_pos' hρ ht
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mgf, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (ht.const_mul C)
  filter_upwards [hb] with w hw
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right hw (exp_pos _).le

/-- The first derivative is the tilted mean, the second is the variance.
The latter lies between zero and the uncentered second moment. -/
theorem of_bounded_tilt (hρ : ρ ≠ 0) (hX : AEMeasurable X ρ)
    (hb : ∀ᵐ w ∂ρ, |X w| ≤ D) : Tilt (cgf X ρ) D := by
  have hi (t : ℝ) : t ∈ interior (integrableExpSet X ρ) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (exp_int hX hb))
  have hd : Differentiable ℝ (cgf X ρ) :=
    fun t => (analyticAt_cgf (hi t)).differentiableAt
  have hd' : Differentiable ℝ (deriv (cgf X ρ)) :=
    fun t => (analyticAt_cgf (hi t)).deriv.differentiableAt
  have hpos (t : ℝ) : 0 ≤ deriv (deriv (cgf X ρ)) t := by
    have h := iteratedDeriv_two_cgf_eq_integral (hi t)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    rw [h]
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
      (mgf_pos' hρ (exp_int hX hb t)).le
  have hu (t : ℝ) : ‖deriv (deriv (cgf X ρ)) t‖ ≤ D^2 := by
    have h := iteratedDeriv_two_cgf (hi t)
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos t), h]
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply (le_abs_self _).trans
    refine tilt_mean (Y := fun w => X w ^ 2) hρ (exp_int hX hb t) ?_
    filter_upwards [hb] with w hw
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  refine ⟨⟨convexOn_of_deriv2_nonneg' (convex_Icc _ _) hd.differentiableOn
    hd'.differentiableOn (fun t _ => hpos t), fun t _ => hd t, ?_⟩, ?_⟩
  · intro t _
    rw [deriv_cgf (hi t)]
    exact tilt_mean hρ (exp_int hX hb t) hb
  · intro x y
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hd' t) (fun t _ => hu t) (Set.mem_univ y) (Set.mem_univ x)

end

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {ν : ℝ → Measure α}
  {G Φ : α → ℝ → ℝ} {z c : ℝ → ℝ} {D M E v : ℝ}

/-- Equivalence of the tilted laws lets us compare essential suprema at
two parameters on a common full-measure set. -/
theorem response_lipschitz (hz : Tilt z D) (hg : ∀ᵐ b ∂μ, Tilt (G b) D)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ν x ≠ 0)
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ν x ≪ μ ∧ μ ≪ ν x) :
    LipschitzOnWith (2 * D^2).toNNReal (responseNorm ν G z) (Icc 0 1) := by
  have one (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      responseNorm ν G z x ≤ responseNorm ν G z y + 2 * D^2 * |x-y| := by
    letI : NeZero (ν x) := ⟨hn x hx⟩
    have hB : ∀ᵐ b ∂ν y, |deriv (G b) y - deriv z y| ≤ D + D := by
      filter_upwards [hg.filter_mono (hac y hy).1.ae_le] with b hb
      exact (abs_sub _ _).trans (add_le_add (hb.bound y hy) (hz.bound y hy))
    have hY := ae_le_essSup (isBoundedUnder_of_eventually_le hB)
    conv_lhs => unfold responseNorm essSup
    apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun _ => abs_nonneg _))
    filter_upwards [hg.filter_mono (hac x hx).1.ae_le,
      hY.filter_mono ((hac x hx).1.trans (hac y hy).2).ae_le] with b hb hby
    have hu : |deriv (G b) y - deriv z y| ≤ responseNorm ν G z y := hby
    have p := abs_le.mp (hb.variation x y)
    have q := abs_le.mp (hz.variation x y)
    apply abs_le.mpr
    constructor <;> linarith only [p.1,p.2,q.1,q.2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have h := one y hy x hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x hx y hy]⟩

/-- (Q5) without a separate measurability or integrability assumption on
the essential supremum. For bounded actions use of_bounded_tilt on each
fiber and on the whole space. -/
theorem q5 (hv : 0 < v) (hv2 : v ≤ 1 - v) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hz : Tilt z D) (hg : ∀ᵐ b ∂μ, Tilt (G b) D)
    (hn : ∀ x ∈ Icc (0:ℝ) 1, ν x ≠ 0)
    (hac : ∀ x ∈ Icc (0:ℝ) 1, ν x ≪ μ ∧ μ ≪ ν x)
    (hint : ∀ x ∈ Icc (0:ℝ) 1, Integrable (fun b => exp (G b x)) μ)
    (hnorm : ∀ x ∈ Icc (0:ℝ) 1, exp (z x) = ∫ b, exp (G b x) ∂μ)
    (happ : ∀ᵐ b ∂μ, Approximation (G b) c (Φ b) M E) :
    (∫ x in (0:ℝ)..1, responseNorm ν G z x) ≤ 2*M + 4*E/v + 8*v*D := by
  apply integral_response_of_approximation hv hv2 hM hE hz.toLogIntegral hn
    (fun x hx => (hac x hx).1) (hg.mono fun _ h => h.toLogIntegral) hint hnorm happ
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (response_lipschitz hz hg hn hac).continuousOn

end
end KS.Response
