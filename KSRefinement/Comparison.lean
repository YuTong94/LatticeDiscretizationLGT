import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Comparison through a common measurable space

The probability laws may live on different spaces. Total variation is the supremum
of the absolute discrepancy on measurable events. The factor two in (A) follows
from Hahn decomposition with this convention. The final lemmas give the cost of
normalizing two perturbed densities on the same regular domain.
-/

open MeasureTheory

noncomputable section

namespace KS.Comparison

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Total variation distance in the event convention of (A). -/
def tv (μ ν : Measure Y) : ℝ :=
  sSup {d : ℝ | ∃ s : Set Y, MeasurableSet s ∧ d = |μ.real s - ν.real s|}

theorem tv_le {μ ν : Measure Y} {c : ℝ}
    (h : ∀ s : Set Y, MeasurableSet s → |μ.real s - ν.real s| ≤ c) :
    tv μ ν ≤ c := by
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro d ⟨s, hs, rfl⟩
  exact h s hs

private theorem event_gap_le_one (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (s : Set Y) : |μ.real s - ν.real s| ≤ 1 := by
  have hμ : μ.real s ≤ 1 := measureReal_le_one
  have hν : ν.real s ≤ 1 := measureReal_le_one
  have hμ' : 0 ≤ μ.real s := measureReal_nonneg
  have hν' : 0 ≤ ν.real s := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tv_le_one (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ≤ 1 := tv_le fun s _ => event_gap_le_one μ ν s

theorem event_le_tv (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set Y} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tv μ ν := by
  refine le_csSup ?_ ⟨s, hs, rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  exact event_gap_le_one μ ν t

/-- A bounded measurable real test is integrable under any finite measure. -/
theorem integrable_unit (μ : Measure Y) [IsFiniteMeasure μ] {f : Y → ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) : Integrable f μ :=
  (integrable_const (μ := μ) (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all μ fun y => by simpa only [Real.norm_eq_abs] using hb y)

private theorem setIntegral_gap {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1)
    {s : Set Y} (hsm : MeasurableSet s) (hs : ∀ t, MeasurableSet t → t ⊆ s → ν t ≤ μ t) :
    |(∫ y in s, f y ∂μ) - ∫ y in s, f y ∂ν| ≤ μ.real s - ν.real s := by
  have hle : ν.restrict s ≤ μ.restrict s := by
    apply Measure.le_iff.mpr
    intro t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact hs _ (ht.inter hsm) Set.inter_subset_right
  have hμ := integrable_unit (μ.restrict s) hf hb
  have hν := integrable_unit (ν.restrict s) hf hb
  have cμ := integrable_const (μ := μ.restrict s) (1 : ℝ)
  have cν := integrable_const (μ := ν.restrict s) (1 : ℝ)
  have hu : (∫ y in s, 1 - f y ∂ν) ≤ ∫ y in s, 1 - f y ∂μ :=
    integral_mono_measure hle
      (ae_of_all _ fun y => sub_nonneg.mpr (abs_le.mp (hb y)).2) (cμ.sub hμ)
  have hl : (∫ y in s, 1 + f y ∂ν) ≤ ∫ y in s, 1 + f y ∂μ :=
    integral_mono_measure hle
      (ae_of_all _ fun y => by change 0 ≤ 1 + f y; linarith [(abs_le.mp (hb y)).1]) (cμ.add hμ)
  rw [integral_sub cν hν, integral_sub cμ hμ] at hu
  rw [integral_add cν hν, integral_add cμ hμ] at hl
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hu hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The event convention controls every measurable test valued in [-1,1]. -/
theorem integral_le_two_tv (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Y → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    |(∫ y, f y ∂μ) - ∫ y, f y ∂ν| ≤ 2 * tv μ ν := by
  obtain ⟨s, hs, hp, hn⟩ := hahn_decomposition μ ν
  have ha := setIntegral_gap hf hb hs hp
  have hc := setIntegral_gap hf hb hs.compl hn
  have h₁ := (le_abs_self _).trans (event_le_tv μ ν hs)
  have h₂ := (neg_le_abs _).trans (event_le_tv μ ν hs.compl)
  have heμ := integral_add_compl hs (integrable_unit μ hf hb)
  have heν := integral_add_compl hs (integrable_unit ν hf hb)
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two microscopic configurations need no joint coupling. Each is compared
with its own coarse image, then the two image laws are compared on Y. -/
theorem comparison (μ : Measure X) (ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p : X → Y) (q : Z → Y) (F : X → ℝ) (H : Z → ℝ) (f : Y → ℝ)
    (hp : Measurable p) (hq : Measurable q) (hF : Integrable F μ) (hH : Integrable H ν)
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    |(∫ x, F x ∂μ) - ∫ z, H z ∂ν| ≤
      2 * tv (μ.map p) (ν.map q) +
      (∫ x, |F x - f (p x)| ∂μ) + (∫ z, |H z - f (q z)| ∂ν) := by
  let : IsProbabilityMeasure (μ.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have hmid := integral_le_two_tv (μ.map p) (ν.map q) hf hb
  rw [integral_map hp.aemeasurable hf.aestronglyMeasurable,
      integral_map hq.aemeasurable hf.aestronglyMeasurable] at hmid
  have hleft : |(∫ x, F x ∂μ) - ∫ x, f (p x) ∂μ| ≤ ∫ x, |F x - f (p x)| ∂μ := by
    rw [← integral_sub (g := fun x => f (p x)) hF (integrable_unit μ (hf.comp hp) (fun x => hb (p x)))]
    exact abs_integral_le_integral_abs
  have hright : |(∫ z, H z ∂ν) - ∫ z, f (q z) ∂ν| ≤ ∫ z, |H z - f (q z)| ∂ν := by
    rw [← integral_sub (g := fun z => f (q z)) hH (integrable_unit ν (hf.comp hq) (fun z => hb (q z)))]
    exact abs_integral_le_integral_abs
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hleft
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hright
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hmid
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A probability law obtained by normalizing a nonnegative integrable density
against a reference measure. The last equality avoids division by the mass. -/
structure NormalizedDensity (μ ρ : Measure Y) (f : Y → ℝ) : Prop where
  nonneg : ∀ᵐ y ∂ρ, 0 ≤ f y
  integrable : Integrable f ρ
  mass_pos : 0 < ∫ y, f y ∂ρ
  event : ∀ s, MeasurableSet s → μ.real s * (∫ y, f y ∂ρ) = ∫ y in s, f y ∂ρ

/-- Each of the numerator and the normalizing integral contributes one factor. -/
theorem normalized_event_le {μ ν ρ : Measure Y} {f g : Y → ℝ} {K : ℝ}
    (hμ : NormalizedDensity μ ρ f) (hν : NormalizedDensity ν ρ g) (hK : 0 ≤ K)
    (hfg : ∀ᵐ y ∂ρ, f y ≤ K * g y) (hgf : ∀ᵐ y ∂ρ, g y ≤ K * f y)
    {s : Set Y} (hs : MeasurableSet s) :
    μ.real s ≤ K * K * ν.real s := by
  have hmass : (∫ y, g y ∂ρ) ≤ K * (∫ y, f y ∂ρ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hν.integrable (hμ.integrable.const_mul K) hgf
  apply (mul_le_mul_iff_of_pos_right hμ.mass_pos).mp
  calc
    μ.real s * (∫ y, f y ∂ρ) = ∫ y in s, f y ∂ρ := hμ.event s hs
    _ ≤ ∫ y in s, K * g y ∂ρ :=
      integral_mono_ae hμ.integrable.integrableOn (hν.integrable.const_mul K).integrableOn
        (ae_restrict_of_ae hfg)
    _ = K * (ν.real s * (∫ y, g y ∂ρ)) := by rw [integral_const_mul, hν.event s hs]
    _ ≤ K * (ν.real s * (K * (∫ y, f y ∂ρ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass measureReal_nonneg) hK
    _ = K * K * ν.real s * (∫ y, f y ∂ρ) := by ac_rfl

/-- A uniform log-density error before normalization bounds total variation.
The two inequalities allow the densities to vanish on a common set. -/
theorem tv_le_of_density_ratio {μ ν ρ : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : Y → ℝ} {ε : ℝ}
    (hμ : NormalizedDensity μ ρ f) (hν : NormalizedDensity ν ρ g) (hε : 0 ≤ ε)
    (hfg : ∀ᵐ y ∂ρ, f y ≤ Real.exp ε * g y)
    (hgf : ∀ᵐ y ∂ρ, g y ≤ Real.exp ε * f y) :
    tv μ ν ≤ Real.exp (2 * ε) - 1 := by
  have h₁ : 0 ≤ Real.exp (2 * ε) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (by linarith))
  have h₂ := (Real.exp_pos ε).le
  rw [two_mul, Real.exp_add] at h₁ ⊢
  apply tv_le
  intro s hs
  have hu := normalized_event_le hμ hν h₂ hfg hgf hs
  have hl := normalized_event_le hν hμ h₂ hgf hfg hs
  have hm := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := μ) (s := s)) h₁
  have hn := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := ν) (s := s)) h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Linearize the exponential cost. For large ε, the probability bound suffices. -/
theorem tv_le_four_mul {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 ≤ ε) (h : tv μ ν ≤ Real.exp (2 * ε) - 1) :
    tv μ ν ≤ 4 * ε := by
  by_cases hlarge : 1 ≤ 4 * ε
  · exact (tv_le_one μ ν).trans hlarge
  have h₁ := Real.exp_bound_div_one_sub_of_interval (x := 2 * ε)
    (by linarith) (by linarith)
  have h₂ : (1 : ℝ) / (1 - 2 * ε) ≤ 1 + 4 * ε := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - 2 * ε)).mpr
    nlinarith [mul_nonneg hε (show 0 ≤ 1 - 4 * ε by linarith)]
  linarith

/-- Event probabilities change by at most the discarded mass upon conditioning. -/
theorem conditional_event_le {μ μ' : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] {E : Set X} (hE : MeasurableSet E)
    (hcond : ∀ s, MeasurableSet s → μ.real (s ∩ E) = μ'.real s * μ.real E)
    {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - μ'.real s| ≤ μ.real Eᶜ := by
  have hsum := measureReal_inter_add_sdiff (μ := μ) (s := s) hE
  rw [hcond _ hs] at hsum
  have hcomp := measureReal_add_measureReal_compl (μ := μ) hE
  rw [probReal_univ] at hcomp
  have hd : μ.real (s \ E) ≤ μ.real Eᶜ := measureReal_mono (fun _ hx => hx.2)
  have hd₀ : 0 ≤ μ.real (s \ E) := measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := μ') (s := s))
    (measureReal_nonneg (μ := μ) (s := Eᶜ))
  have h₂ := mul_nonneg (measureReal_nonneg (μ := μ') (s := s))
    (measureReal_nonneg (μ := μ) (s := Eᶜ))
  have h₃ := congrArg (fun x : ℝ => μ'.real s * x) hcomp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Remove regularity restrictions at both endpoints after comparing the
conditional image laws. No common microscopic state space is required. -/
theorem tv_le_regular {μ μ' : Measure X} {ν ν' : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {p : X → Y} {q : Z → Y} (hp : Measurable p) (hq : Measurable q)
    {E : Set X} {D : Set Z} (hE : MeasurableSet E) (hD : MeasurableSet D)
    (hμ : ∀ s, MeasurableSet s → μ.real (s ∩ E) = μ'.real s * μ.real E)
    (hν : ∀ s, MeasurableSet s → ν.real (s ∩ D) = ν'.real s * ν.real D) :
    tv (μ.map p) (ν.map q) ≤ tv (μ'.map p) (ν'.map q) + μ.real Eᶜ + ν.real Dᶜ := by
  let : IsProbabilityMeasure (μ'.map p) := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν'.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  apply tv_le
  intro s hs
  have hm := event_le_tv (μ'.map p) (ν'.map q) hs
  have hl := conditional_event_le hE hμ (hp hs)
  have hr := conditional_event_le hD hν (hq hs)
  simp only [measureReal_def, Measure.map_apply hp hs, Measure.map_apply hq hs] at hm hl hr ⊢
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Transfer a trial-law estimate for the absolute observable error, as in (L2).
The likelihood ratio K only multiplies the probability of failure under the
trial law ζ. Its excess over 1 does not appear as an additive error. -/
theorem observable_error_le {μ μ' ζ : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {E D : Set X} {K B : ℝ} {F G : X → ℝ}
    (hE : MeasurableSet E)
    (hcond : ∀ s, MeasurableSet s → μ.real (s ∩ E) = μ'.real s * μ.real E)
    (hdom : ∀ s, MeasurableSet s → μ'.real s ≤ K * ζ.real s)
    (hF : Integrable F μ) (hG : Integrable G μ) (hbound : ∀ x, |F x - G x| ≤ 2)
    (hD : MeasurableSet D) (hB : 0 ≤ B) (hgood : ∀ x ∈ D, |F x - G x| ≤ B) :
    (∫ x, |F x - G x| ∂μ) ≤ B + 2 * (μ.real Eᶜ + K * ζ.real Dᶜ) := by
  have herr : Integrable (fun x => |F x - G x|) μ := (hF.sub hG).abs
  have h₁ := setIntegral_mono_on herr.integrableOn
    (integrable_const (μ := μ) B).integrableOn hD hgood
  have h₂ := setIntegral_mono_on herr.integrableOn
    (integrable_const (μ := μ) (2 : ℝ)).integrableOn hD.compl (fun x _ => hbound x)
  simp only [setIntegral_const, smul_eq_mul] at h₁ h₂
  have h₃ := (abs_le.mp (conditional_event_le hE hcond hD.compl)).2
  have h₄ := hdom _ hD.compl
  have h₅ : μ.real D * B ≤ B := mul_le_of_le_one_left hB measureReal_le_one
  rw [← integral_add_compl hD herr]
  linarith

end KS.Comparison
