import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# The absolute conditional response estimate (Q5)

The functions `g b` and `z` represent log integrals on a fiber and on the whole
space. Their derivatives are taken with respect to the interpolation parameter.
The negative derivative of the normalized log density is the centered response.

The hypotheses below concern ordinary real functions. The bound on the
increments is where the estimates on the effective actions enter. No derivative
of the error in the log densities is needed.
-/

noncomputable section
open Set MeasureTheory Filter
open intervalIntegral

namespace KS.Response

/-- Convexity, differentiability and a uniform bound on the derivative. -/
structure LogIntegral (f : ℝ → ℝ) (D : ℝ) : Prop where
  convex : ConvexOn ℝ (Icc 0 1) f
  diff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x
  bound : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ D

/-- The increment of the normalized log density is controlled at length `v`. -/
def CloseIncrements (g z : ℝ → ℝ) (v M E : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) (1 - v),
    |(g (x + v) - g x) - (z (x + v) - z x)| ≤ 2 * M * v + 4 * E

variable {v M E D : ℝ} {g z : ℝ → ℝ}

/-- Convert an increment estimate to an estimate on the two secants. -/
theorem slope_gap (hv : 0 < v) (h : CloseIncrements g z v M E)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 - v)) :
    |slope g x (x + v) - slope z x (x + v)| ≤ 2 * M + 4 * E / v := by
  rw [slope_def_field, slope_def_field, add_sub_cancel_left, ← sub_div,
    abs_div, abs_of_pos hv, div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
  exact h x hx

/-- The forward and backward secants bound the response at every interior point.
The only term varying with the interpolation parameter on the right involves
the normalizing log integral alone. -/
theorem secant_bound (hv : 0 < v) (hg : LogIntegral g D) (hz : LogIntegral z D)
    (h : CloseIncrements g z v M E) {x : ℝ} (hx : x ∈ Icc v (1 - v)) :
    |deriv g x - deriv z x| ≤ 2 * M + 4 * E / v + (deriv z (x + v) - deriv z (x - v)) := by
  obtain ⟨hl, hr⟩ := hx
  have h0 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hm : x - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp : x + v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmx : x - v < x := by linarith
  have hxp : x < x + v := by linarith
  have hu := (abs_le.mp (slope_gap hv h (x := x) ⟨h0.1, hr⟩)).2
  have hd := (abs_le.mp (slope_gap hv h (x := x - v) ⟨hm.1, by linarith⟩)).1
  rw [sub_add_cancel] at hd
  have hmono := hz.convex.monotoneOn_deriv hz.diff
  apply abs_le.mpr
  constructor
  · linarith only [hd, hg.convex.slope_le_deriv hm h0 hmx (hg.diff x h0),
      hz.convex.deriv_le_slope hm h0 hmx (hz.diff _ hm), hmono h0 hp hxp.le]
  · linarith only [hu, hg.convex.deriv_le_slope h0 hp hxp (hg.diff x h0),
      hz.convex.slope_le_deriv h0 hp hxp (hz.diff _ hp), hmono hm h0 hmx.le]

private theorem restrict_unit {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume 0 1) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  apply hf.mono_set
  rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc ha hb

private theorem integral_upper {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Icc a b, f x ≤ C) :
    (∫ x in a..b, f x) ≤ (b - a) * C := by
  have hi : IntervalIntegrable (fun _ => C) volume a b := intervalIntegrable_const
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using integral_mono_on hab hf hi h

/-- Translating the two integrals cancels the common contribution. The remaining
two intervals each have length `2v`. This also works when the intervals overlap. -/
theorem shifted_integral_bound {f : ℝ → ℝ} (hv : 0 < v) (hv2 : v ≤ 1 - v)
    (hf : IntervalIntegrable f volume 0 1) (hD : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ D) :
    (∫ x in v..1 - v, f (x + v)) - (∫ x in v..1 - v, f (x - v)) ≤ 4 * v * D := by
  have h₁ : v + v ≤ 1 := by linarith
  have h₂ : 0 ≤ 1 - v - v := by linarith
  have hleft := restrict_unit hf (a := 0) le_rfl (by linarith) h₁
  have hright := restrict_unit hf h₂ (b := 1) (by linarith) le_rfl
  have h₃ := integral_add_adjacent_intervals hleft (restrict_unit hf (by linarith) h₁ le_rfl)
  have h₄ := integral_add_adjacent_intervals (restrict_unit hf le_rfl h₂ (by linarith)) hright
  have hL : IntervalIntegrable (fun _ => -D) volume 0 (v + v) := intervalIntegrable_const
  have hlo := integral_mono_on (by linarith : 0 ≤ v + v) hL hleft
    (fun x hx => (abs_le.mp (hD x ⟨hx.1, hx.2.trans h₁⟩)).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
  have hhi := integral_upper (by linarith : 1 - v - v ≤ 1) hright
    (fun x hx => (abs_le.mp (hD x ⟨h₂.trans hx.1, hx.2⟩)).2)
  rw [integral_comp_add_right, integral_comp_sub_right, sub_add_cancel, sub_self]
  linarith only [h₃, h₄, hlo, hhi]

/-- Integrate a common interior bound and use the trivial bound `2 D` on the two
end intervals of length `v`. -/
theorem integral_envelope {R f : ℝ → ℝ} {C : ℝ} (hv : 0 < v) (hv2 : v ≤ 1 - v)
    (hC : 0 ≤ C) (hf : IntervalIntegrable f volume 0 1)
    (hD : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ D) (hR : IntervalIntegrable R volume 0 1)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, R x ≤ 2 * D)
    (hmid : ∀ x ∈ Icc v (1 - v), R x ≤ C + (f (x + v) - f (x - v))) :
    (∫ x in (0 : ℝ)..1, R x) ≤ C + 8 * v * D := by
  have h₁ : v ≤ 1 := by linarith
  have h₂ : 0 ≤ 1 - v := by linarith
  have h₃ : 1 - v ≤ 1 := by linarith
  have hl := restrict_unit hR le_rfl hv.le h₁
  have hm := restrict_unit hR hv.le hv2 h₃
  have hr := restrict_unit hR h₂ h₃ le_rfl
  have hlo := integral_upper hv.le hl (fun x hx => hbound x ⟨hx.1, hx.2.trans h₁⟩)
  have hhi := integral_upper h₃ hr (fun x hx => hbound x ⟨h₂.trans hx.1, hx.2⟩)
  have hp : IntervalIntegrable (fun x => f (x + v)) volume v (1 - v) := by
    apply (hf.comp_add_right v).mono_set
    rw [uIcc_of_le hv2, uIcc_of_le (by linarith : 0 - v ≤ 1 - v)]
    exact Icc_subset_Icc (by linarith) le_rfl
  have hn : IntervalIntegrable (fun x => f (x - v)) volume v (1 - v) := by
    apply (hf.comp_sub_right v).mono_set
    rw [uIcc_of_le hv2, uIcc_of_le (by linarith : 0 + v ≤ 1 + v)]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hc : IntervalIntegrable (fun _ => C) volume v (1 - v) := intervalIntegrable_const
  have hinner := integral_mono_on hv2 hm (hc.add (hp.sub hn)) hmid
  rw [intervalIntegral.integral_add hc (hp.sub hn), intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_sub hp hn] at hinner
  have hadd := integral_add_adjacent_intervals hl hm
  have hadd' := integral_add_adjacent_intervals (hl.trans hm) hr
  linarith only [hlo, hhi, hinner, hadd, hadd', shifted_integral_bound hv hv2 hf hD,
    mul_nonneg hv.le hC]

variable {α : Type*} [MeasurableSpace α]

/-- The essential supremum of the absolute conditional response, with a measure
that can vary along the interpolation. -/
def responseNorm (ν : ℝ → Measure α) (G : α → ℝ → ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  essSup (fun b => |deriv (G b) x - deriv z x|) (ν x)

private theorem responseNorm_le {ν : ℝ → Measure α} {G : α → ℝ → ℝ} {x A : ℝ}
    (hν : ν x ≠ 0) (h : ∀ᵐ b ∂ν x, |deriv (G b) x - deriv z x| ≤ A) :
    responseNorm ν G z x ≤ A := by
  letI : NeZero (ν x) := ⟨hν⟩
  unfold responseNorm essSup
  exact limsup_le_of_le (isCoboundedUnder_le_of_le _ (fun b => abs_nonneg _)) h

/-- Equation (Q5). The supremum over backgrounds is inside the integral.
The assumptions on the fiber log integrals need only hold almost everywhere
for the measure at the current interpolation parameter. -/
theorem integral_response {ν : ℝ → Measure α} {G : α → ℝ → ℝ}
    (hv : 0 < v) (hv2 : v ≤ 1 - v) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hz : LogIntegral z D) (hν : ∀ x ∈ Icc (0 : ℝ) 1, ν x ≠ 0)
    (hG : ∀ x ∈ Icc (0 : ℝ) 1, ∀ᵐ b ∂ν x,
      LogIntegral (G b) D ∧ CloseIncrements (G b) z v M E)
    (hR : IntervalIntegrable (responseNorm ν G z) volume 0 1) :
    (∫ x in (0 : ℝ)..1, responseNorm ν G z x) ≤ 2 * M + 4 * E / v + 8 * v * D := by
  have hi : IntervalIntegrable (deriv z) volume 0 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hz.convex.monotoneOn_deriv hz.diff
  have hc : 0 ≤ 2 * M + 4 * E / v :=
    add_nonneg (mul_nonneg (by norm_num) hM) (div_nonneg (mul_nonneg (by norm_num) hE) hv.le)
  apply integral_envelope hv hv2 hc hi hz.bound hR
  · intro x hx
    apply responseNorm_le (hν x hx)
    apply (hG x hx).mono
    intro b hb
    have hg := abs_le.mp (hb.1.bound x hx)
    have h := abs_le.mp (hz.bound x hx)
    exact abs_le.mpr ⟨by linarith only [hg.1, h.2], by linarith only [hg.2, h.1]⟩
  · intro x hx
    have h0 : x ∈ Icc (0 : ℝ) 1 := ⟨hv.le.trans hx.1, hx.2.trans (by linarith)⟩
    apply responseNorm_le (hν x h0)
    exact (hG x h0).mono fun _ hb => secant_bound hv hb.1 hz hb.2 hx

/-- A trial log density may be shifted by an arbitrary background-independent
term `c`. The remainder has size `E`, with no smoothness hypothesis. -/
structure Approximation (g c φ : ℝ → ℝ) (M E : ℝ) : Prop where
  error : ∀ x ∈ Icc (0 : ℝ) 1, |g x - (c x - φ x)| ≤ E
  diff : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ φ x
  bound : ∀ x ∈ Icc (0 : ℝ) 1, |deriv φ x| ≤ M

/-- The mean value theorem applies to the trial action alone. -/
theorem Approximation.increment {c φ : ℝ → ℝ} (h : Approximation g c φ M E)
    (hv : 0 < v) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 - v)) :
    |(g (x + v) - g x) - (c (x + v) - c x)| ≤ M * v + 2 * E := by
  have hxp : x < x + v := by linarith
  have h₁ : x + v ≤ 1 := by linarith [hx.2]
  have hsub : Icc x (x + v) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 h₁
  have hd : DifferentiableOn ℝ φ (Icc x (x + v)) :=
    fun t ht => (h.diff t (hsub ht)).differentiableWithinAt
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope φ hxp hd.continuousOn
    (hd.mono Ioo_subset_Icc_self)
  have hb := h.bound t (hsub (Ioo_subset_Icc_self ht))
  rw [heq, add_sub_cancel_left, abs_div, abs_of_pos hv, div_le_iff₀ hv] at hb
  have hlo := abs_le.mp (h.error x (hsub (left_mem_Icc.mpr hxp.le)))
  have hhi := abs_le.mp (h.error (x + v) (hsub (right_mem_Icc.mpr hxp.le)))
  have hφ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hlo.2, hhi.1, hφ.2],
    by linarith only [hlo.1, hhi.2, hφ.1]⟩

/-- A one-sided comparison of fiber log densities passes to the log of their
integrals by positivity. -/
private theorem normalization_le {μ : Measure α} {f₀ f₁ : α → ℝ} {z₀ z₁ A : ℝ}
    (hf₀ : Integrable (fun b => Real.exp (f₀ b)) μ)
    (hf₁ : Integrable (fun b => Real.exp (f₁ b)) μ)
    (hz₀ : Real.exp z₀ = ∫ b, Real.exp (f₀ b) ∂μ)
    (hz₁ : Real.exp z₁ = ∫ b, Real.exp (f₁ b) ∂μ)
    (h : ∀ᵐ b ∂μ, f₁ b - f₀ b ≤ A) : z₁ - z₀ ≤ A := by
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, hz₀, hz₁,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_ae hf₁ (hf₀.const_mul _)
  exact h.mono fun b hb => (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hb)).trans_eq
    (Real.exp_add _ _)

/-- A common reference measure turns the derivative estimate (Q4) and the
uniform log approximation into the normalized increment estimate. -/
theorem closeIncrements_of_approximation {μ : Measure α} {G Φ : α → ℝ → ℝ}
    {c : ℝ → ℝ} (hv : 0 < v)
    (hint : ∀ x ∈ Icc (0 : ℝ) 1, Integrable (fun b => Real.exp (G b x)) μ)
    (hnorm : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (z x) = ∫ b, Real.exp (G b x) ∂μ)
    (happ : ∀ᵐ b ∂μ, Approximation (G b) c (Φ b) M E) :
    ∀ᵐ b ∂μ, CloseIncrements (G b) z v M E := by
  apply happ.mono
  intro b hb x hx
  have h₀ : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have h₁ : x + v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hu : z (x + v) - z x ≤ c (x + v) - c x + (M * v + 2 * E) := by
    apply normalization_le (f₀ := fun d => G d x) (f₁ := fun d => G d (x + v))
      (hint x h₀) (hint _ h₁) (hnorm x h₀) (hnorm _ h₁)
    apply happ.mono
    intro d hd
    dsimp only
    linarith only [(abs_le.mp (hd.increment hv hx)).2]
  have hl : z x - z (x + v) ≤ c x - c (x + v) + (M * v + 2 * E) := by
    apply normalization_le (f₀ := fun d => G d (x + v)) (f₁ := fun d => G d x)
      (hint _ h₁) (hint x h₀) (hnorm _ h₁) (hnorm x h₀)
    apply happ.mono
    intro d hd
    dsimp only
    linarith only [(abs_le.mp (hd.increment hv hx)).1]
  have h := abs_le.mp (hb.increment hv hx)
  exact abs_le.mpr ⟨by linarith only [h.1, hu], by linarith only [h.2, hl]⟩

/-- Full version of (Q5) starting with the approximate log densities.
Absolute continuity transports the common full-measure set to each fiber law. -/
theorem integral_response_of_approximation {μ : Measure α} {ν : ℝ → Measure α}
    {G Φ : α → ℝ → ℝ} {c : ℝ → ℝ}
    (hv : 0 < v) (hv2 : v ≤ 1 - v) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hz : LogIntegral z D) (hν : ∀ x ∈ Icc (0 : ℝ) 1, ν x ≠ 0)
    (hac : ∀ x ∈ Icc (0 : ℝ) 1, ν x ≪ μ)
    (hG : ∀ᵐ b ∂μ, LogIntegral (G b) D)
    (hint : ∀ x ∈ Icc (0 : ℝ) 1, Integrable (fun b => Real.exp (G b x)) μ)
    (hnorm : ∀ x ∈ Icc (0 : ℝ) 1, Real.exp (z x) = ∫ b, Real.exp (G b x) ∂μ)
    (happ : ∀ᵐ b ∂μ, Approximation (G b) c (Φ b) M E)
    (hR : IntervalIntegrable (responseNorm ν G z) volume 0 1) :
    (∫ x in (0 : ℝ)..1, responseNorm ν G z x) ≤ 2 * M + 4 * E / v + 8 * v * D := by
  apply integral_response hv hv2 hM hE hz hν _ hR
  intro x hx
  exact (hG.and (closeIncrements_of_approximation hv hint hnorm happ)).filter_mono (hac x hx).ae_le

/-- For the unrounded choice of common spacing, the three terms of (Q5) have
powers `31/512`, `173/64` and `1`. A common upper bound `C` absorbs the constants. -/
theorem power_bound {a b C : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : b = a ^ (1 / 64 : ℝ))
    (hC : 0 ≤ C) (hM : M ≤ C * ((a / b) ^ (1 / 8 : ℝ) / b ^ 4))
    (hE : E ≤ C * b ^ 493) (hD : D ≤ C / a ^ 4) :
    2 * M + 4 * E / a ^ 5 + 8 * a ^ 5 * D ≤ 14 * C * a ^ (31 / 512 : ℝ) := by
  have hratio : a / b = a ^ (1 - 1 / 64 : ℝ) := by
    rw [hb, Real.rpow_sub ha, Real.rpow_one]
  have hm : (a / b) ^ (1 / 8 : ℝ) / b ^ 4 = a ^ (31 / 512 : ℝ) := by
    rw [hratio, hb, ← Real.rpow_mul ha.le, ← Real.rpow_mul_natCast ha.le,
      ← Real.rpow_sub ha]
    congr 1
    norm_num
  have he : b ^ 493 / a ^ 5 = a ^ (173 / 64 : ℝ) := by
    rw [hb, ← Real.rpow_mul_natCast ha.le, ← Real.rpow_sub_natCast ha.ne']
    congr 1
    norm_num
  rw [hm] at hM
  have hE' := div_le_div_of_nonneg_right hE (pow_nonneg ha.le 5)
  rw [mul_div_assoc, he] at hE'
  have hD' : a ^ 5 * D ≤ C * a := by
    apply (mul_le_mul_of_nonneg_left hD (pow_nonneg ha.le 5)).trans_eq
    rw [mul_div_left_comm, pow_succ a 4, mul_comm (a ^ 4), mul_div_cancel_right₀ _ (pow_ne_zero _ ha.ne')]
  have hpow : a ^ (173 / 64 : ℝ) ≤ a ^ (31 / 512 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by norm_num)
  have ha' : a ≤ a ^ (31 / 512 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge ha ha₁ (show (31 / 512 : ℝ) ≤ 1 by norm_num)
  rw [mul_div_assoc]
  linarith only [hM, hE'.trans (mul_le_mul_of_nonneg_left hpow hC),
    hD'.trans (mul_le_mul_of_nonneg_left ha' hC)]

end KS.Response
