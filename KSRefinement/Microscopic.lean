import KSRefinement.Euclidean
import KSRefinement.Slab
import KSRefinement.Transport
import Mathlib.Tactic.FieldSimp

/-!
# Microscopic initial weights from the short-slab construction

The killed-kernel representations and individual exit estimates are
analytic inputs. This file combines them with the transport equations
to derive the survival bounds and the quadratic initial error in §2.
There is no smallness condition involving the total number of links.
-/

noncomputable section
namespace KS.Microscopic
open Finset MeasureTheory Real Wilson

/-! ## Conditional survival for the two path measures -/

section Events
variable {Ω : Type} [MeasurableSpace Ω]

/-- The first m coordinates have survived. -/
def survived (E : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => Set.univ
  | m + 1 => survived E m ∩ E m

theorem measurable_prefix {E : ℕ → Set Ω} {M : ℕ}
    (h : ∀ i < M, MeasurableSet (E i)) : MeasurableSet (survived E M) := by
  induction M with
  | zero => exact MeasurableSet.univ
  | succ m ih =>
    exact (ih (fun i hi => h i (by omega))).inter (h m (by omega))

/-- A conditional exit estimate against the event of previous success.
The unnormalized form also covers zero-probability prefixes. -/
def ConditionalExit (μ : Measure Ω) (E : ℕ → Set Ω) (M : ℕ) (p : ℝ) : Prop :=
  ∀ i < M, μ.real (survived E i \ E i) ≤ p * μ.real (survived E i)

/-- Conditioning successively costs a product. Independence is unnecessary. -/
theorem survival_product {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} {M : ℕ} {p : ℝ} (hp : p ≤ 1)
    (hmeas : ∀ i < M, MeasurableSet (E i)) (h : ConditionalExit μ E M p) :
    (1 - p) ^ M ≤ μ.real (survived E M) := by
  induction M with
  | zero => simp [survived]
  | succ m ih =>
    have hprev := ih (fun i hi => hmeas i (by omega)) (fun i hi => h i (by omega))
    have hkeep := measureReal_inter_add_diff (μ := μ) (s := survived E m) (hmeas m (by omega))
    rw [survived, pow_succ]
    refine (mul_le_mul_of_nonneg_right hprev (sub_nonneg.mpr hp)).trans ?_
    linarith [h m (Nat.lt_succ_self m)]

/-- The path integral on the survival set inherits both exponential bounds. -/
theorem survival_integral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} {M : ℕ} {p η : ℝ} {R : Ω → ℝ} (hp : p ≤ 1)
    (hmeas : ∀ i < M, MeasurableSet (E i)) (h : ConditionalExit μ E M p)
    (hi : IntegrableOn (fun ω => exp (-R ω)) (survived E M) μ)
    (hr : ∀ ω ∈ survived E M, |R ω| ≤ M * η) :
    (∫ ω in survived E M, exp (-R ω) ∂μ) ∈
      Set.Icc (exp (-(M:ℝ) * η) * (1-p)^M) (exp ((M:ℝ) * η)) := by
  have hlo := setIntegral_mono_on
    (integrable_const (μ := μ) (exp (-(M:ℝ)*η))).integrableOn hi
    (measurable_prefix hmeas)
    (fun ω hω => exp_le_exp.mpr (by linarith [(abs_le.mp (hr ω hω)).2]))
  have hhi := setIntegral_mono_on hi
    (integrable_const (μ := μ) (exp ((M:ℝ)*η))).integrableOn
    (measurable_prefix hmeas)
    (fun ω hω => exp_le_exp.mpr (by linarith [(abs_le.mp (hr ω hω)).1]))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hlo
  rw [setIntegral_const, smul_eq_mul] at hhi
  exact ⟨(mul_le_mul_of_nonneg_left (survival_product hp hmeas h) (exp_pos _).le).trans hlo,
    hhi.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)⟩

end Events

variable {M : ℕ} {K P Kd h s η p q C γ : ℝ}

/-- The reverse process and the interacting bridge may have different
path spaces. The residual R is integrated along a surviving reverse path.
The event D can contain paths beyond the coordinatewise comparison event. -/
theorem survival_of_paths {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : ℕ → Set Ω} {F : ℕ → Set Ξ} {D : Set Ω} {R : Ω → ℝ}
    (hK : 0 < K) (hP : 0 < P)
    (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (hq : q ∈ Set.Icc (0:ℝ) (1/2))
    (he : ∀ i < M, MeasurableSet (E i)) (hf : ∀ i < M, MeasurableSet (F i))
    (reverse : ConditionalExit μ E M p) (bridge : ConditionalExit ν F M q)
    (hD : MeasurableSet D) (hsub : survived E M ⊆ D)
    (hi : IntegrableOn (fun ω => exp (-R ω)) D μ)
    (hr : ∀ ω ∈ D, |R ω| ≤ M * η)
    (killed : Kd / P = ∫ ω in D, exp (-R ω) ∂μ)
    (ratio : Kd / K = ν.real (survived F M)) :
    Slab.Survival M η p q Kd K P := by
  have hq' : 0 < 1 - q := by linarith [hq.2]
  have hb := survival_product (by linarith [hq.2] : q ≤ 1) hf bridge
  have hkd : 0 < Kd := by
    have hpos : 0 < Kd / K := ratio.symm ▸ (pow_pos hq' M).trans_le hb
    rwa [lt_div_iff₀ hK, zero_mul] at hpos
  have hav := survival_integral (by linarith [hp.2] : p ≤ 1) he reverse
    (hi.mono_set hsub) (fun ω hω => hr ω (hsub hω))
  refine ⟨hkd, hK, hP, hp, hq, ?_, ?_, hb.trans_eq ratio.symm, ratio.trans_le measureReal_le_one⟩
  · rw [killed]
    exact hav.1.trans (setIntegral_mono_set hi (ae_of_all _ fun _ => (exp_pos _).le)
      (Filter.Eventually.of_forall hsub))
  · rw [killed]
    have hhi := setIntegral_mono_on hi
      (integrable_const (μ := μ) (exp ((M:ℝ)*η))).integrableOn hD
      (fun ω hω => exp_le_exp.mpr (by linarith [(abs_le.mp (hr ω hω)).1]))
    rw [setIntegral_const, smul_eq_mul] at hhi
    exact hhi.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)

/-- Pathwise control of the exponential loss, with truncation J = 4. -/
theorem integrated_path {A : ℝ → Slab.Jet} (hs : 0 < s) (hh : 0 < h)
    (hhs : h*s ≤ 1) (hC : 0 ≤ C)
    (hi : IntervalIntegrable (fun t => Slab.residual (A t) 4 M h t) volume 0 s)
    (eqns : ∀ t ∈ Set.Ioo (0:ℝ) s,
      Slab.Transport (A t) 4 M t ∧ Slab.LocalBounds (A t) 4 M C t) :
    |∫ t in (0:ℝ)..s, Slab.residual (A t) 4 M h t| ≤
      M * ((Slab.residualConstant 4 C / 5) * (h*s)^5) := by
  refine (Slab.integrated_K6 hs.le hh.le hhs hC hi eqns).trans_eq ?_
  norm_num
  ring

/-! ## Summation over links and over the Euclidean time circle -/

/-- Per-slab profile of (K1), before summing over links and time. -/
def Profile (M : ℕ) (h s C γ K P : ℝ) : Prop :=
  ∃ η p q Kd : ℝ, Slab.Survival M η p q Kd K P ∧
    η ≤ C * (h*s)^5 ∧ p ≤ C * exp (-γ/(h*s)) ∧ q ≤ C * exp (-γ/(h*s))

theorem Profile.log_bound (H : Profile M h s C γ K P)
    (hC : 0 ≤ C) (hz : 0 < h*s) :
    |log K - log P| ≤ 2 * C * M * ((h*s)^5 + exp (-γ/(h*s))) := by
  obtain ⟨η, p, q, Kd, H, hη, hp, hq⟩ := H
  rw [← log_div H.kernel_pos.ne' H.trial_pos.ne']
  exact Slab.K1 (J := 4) H hC hz hη hp hq

/-- The exponential exit cost has a fifth-power majorant with a fixed constant. -/
theorem exit_tail {z : ℝ} (hz : 0 < z) (hγ : 0 < γ) :
    exp (-γ/z) ≤ 120 / γ^5 * z^5 := by
  have ht := pow_div_factorial_le_exp (γ/z) (div_pos hγ hz).le 5
  norm_num [Nat.factorial] at ht
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 120 / γ^5 * z^5 by positivity))
  field_simp
  ring

/-- The coefficient of a² depends only on the physical data and the
constants of the local parametrix, with h = G a. -/
def initialConstant (L β G s C γ : ℝ) :=
  4 * C * L^2 * (β/s) * (G*s)^5 * (1 + 120 / γ^5)

theorem initialConstant_nonneg {L β G : ℝ} (hβ : 0 ≤ β) (hG : 0 ≤ G) (hs : 0 < s)
    (hC : 0 ≤ C) (hγ : 0 < γ) : 0 ≤ initialConstant L β G s C γ := by
  unfold initialConstant
  positivity

variable {N T : ℕ} {L β G a : ℝ}

/-- M = 2N² positive spatial links and T temporal slabs cost a total of
three inverse powers of the mesh. The remaining error is quadratic. -/
theorem count_bound (hL : (N:ℝ)*a = L) (hβ : (T:ℝ)*s*a = β)
    (ha : 0 < a) (hG : 0 < G) (hs : 0 < s) (hC : 0 ≤ C) (hγ : 0 < γ) :
    T * (2 * C * (↑(2*N^2 : ℕ):ℝ) * ((G*a*s)^5 + exp (-γ/(G*a*s)))) ≤
      initialConstant L β G s C γ * a^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (exit_tail (by positivity) hγ))
      (by positivity)) (Nat.cast_nonneg _)) ?_
  unfold initialConstant
  rw [← hL, ← hβ]
  push_cast
  apply le_of_eq
  field_simp
  ring

variable [NeZero T] {K P : SlabKernel N}

/-- Restrict only to endpoint pairs on the regular histories. The operators
at the upper endpoints are transported by the same temporal links as in the
exact periodic slab weight. -/
def OnChart (E : Set (SpaceTime N T)) (a G s C γ : ℝ) (K P : SlabKernel N) : Prop :=
  ∀ x ∈ E, ∀ j : ZMod T,
    let U := x.1 j
    let V := gauge (x.2 j) (x.1 (j + 1))
    Profile (2*N^2) (G*a) s C γ (K U V) (P U V)

theorem OnChart.log_bound {E : Set (SpaceTime N T)} (H : OnChart E a G s C γ K P)
    (hL : (N:ℝ)*a = L) (hβ : (T:ℝ)*s*a = β)
    (ha : 0 < a) (hG : 0 < G) (hs : 0 < s) (hC : 0 ≤ C) (hγ : 0 < γ)
    (x : SpaceTime N T) (hx : x ∈ E) :
    0 < slabWeight K x ∧ 0 < slabWeight P x ∧
    |log (slabWeight K x) - log (slabWeight P x)| ≤ initialConstant L β G s C γ * a^2 := by
  let f := fun j : ZMod T => K (x.1 j) (gauge (x.2 j) (x.1 (j+1)))
  let g := fun j : ZMod T => P (x.1 j) (gauge (x.2 j) (x.1 (j+1)))
  have hp (j) : 0 < f j ∧ 0 < g j := by
    obtain ⟨_, _, _, _, h, _⟩ := H x hx j
    exact ⟨h.kernel_pos, h.trial_pos⟩
  refine ⟨prod_pos (fun j _ => (hp j).1), prod_pos (fun j _ => (hp j).2), ?_⟩
  rw [slabWeight, slabWeight, Real.log_prod _ f (fun j _ => (hp j).1.ne'),
    Real.log_prod _ g (fun j _ => (hp j).2.ne'), ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Profile.log_bound (H x hx j) hC (by positivity))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card] at hsum
  exact hsum.trans (count_bound hL hβ ha hG hs hC hγ)

/-- The initial bound has exactly the form needed in Transport.Shells.
Both weights vanish off the common regular region. No positivity or
approximation is required for the parametrix outside the chart. -/
theorem restricted {E : Set (SpaceTime N T)} (H : OnChart E a G s C γ K P)
    (hL : (N:ℝ)*a = L) (hβ : (T:ℝ)*s*a = β)
    (ha : 0 < a) (hG : 0 < G) (hs : 0 < s) (hC : 0 ≤ C) (hγ : 0 < γ) :
    Transport.LogError (initialConstant L β G s C γ * a^2)
      (E.indicator (slabWeight K)) (E.indicator (slabWeight P)) := by
  let δ := initialConstant L β G s C γ * a^2
  have he (x : SpaceTime N T) :
      E.indicator (slabWeight K) x ≤ exp δ * E.indicator (slabWeight P) x ∧
      E.indicator (slabWeight P) x ≤ exp δ * E.indicator (slabWeight K) x := by
    by_cases hx : x ∈ E
    · obtain ⟨hk, hp, he⟩ := H.log_bound hL hβ ha hG hs hC hγ x hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have hlog : |log (slabWeight K x) - log (slabWeight P x)| ≤ δ := he
      have hu := exp_le_exp.mpr (show log (slabWeight K x) ≤ δ + log (slabWeight P x)
        by linarith [(abs_le.mp hlog).2])
      have hl := exp_le_exp.mpr (show log (slabWeight P x) ≤ δ + log (slabWeight K x)
        by linarith [(abs_le.mp hlog).1])
      simpa only [exp_add, exp_log hp, exp_log hk] using And.intro hu hl
    · simp [hx]
  refine ⟨1, one_pos, ?_⟩
  simp only [one_mul]
  exact ⟨fun x => (he x).1, fun x => (he x).2⟩

/-- All dyadic levels at fixed period, coupling and inverse temperature
use the same constant whenever the analytic hypotheses hold on the chart.
The regular set and the two kernels may change at every level. -/
theorem dyadic (N₀ T₀ : ℕ) [NeZero T₀] {a₀ : ℝ}
    (hL : (N₀:ℝ)*a₀ = L) (hβ : (T₀:ℝ)*s*a₀ = β)
    (ha : 0 < a₀) (hG : 0 < G) (hs : 0 < s) (hC : 0 ≤ C) (hγ : 0 < γ) :
    ∀ (n : ℕ) (E : Set (SpaceTime (N₀*2^n) (T₀*2^n))) (K P : SlabKernel (N₀*2^n)),
      OnChart E (a₀ / 2^n) G s C γ K P →
      Transport.LogError (initialConstant L β G s C γ * (a₀ / 2^n)^2)
        (E.indicator (slabWeight K)) (E.indicator (slabWeight P)) := by
  intro n E K P hc
  refine restricted hc ?_ ?_ (by positivity) hG hs hC hγ
  · rw [← hL]
    push_cast
    field_simp
    ring
  · rw [← hβ]
    push_cast
    field_simp
    ring

/-! ## Conditional bridge tilt -/

section Tilt
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The weight of an individual path is at most the oscillation factor
times the normalizing integral. This avoids choosing a minimizing path. -/
theorem dominated_by_average {w : Ω → ℝ} {D : ℝ} (hw : Integrable w μ)
    (osc : ∀ x y, w x ≤ D * w y) (x : Ω) : w x ≤ D * ∫ y, w y ∂μ := by
  have h := integral_mono (integrable_const (μ := μ) (w x)) (hw.const_mul D) (osc x)
  simpa only [integral_const, measureReal_univ_eq_one, one_smul, integral_const_mul] using h

/-- For a regular conditional bridge, absorb the log oscillation of the
interaction into half of the free-bridge exponent. This estimate holds
separately for each fixed choice of the other links. -/
theorem bridge_exit {w : Ω → ℝ} {S : Set Ω}
    (hs : 0 < s) (hh : 0 < h) (hC : 0 ≤ C) (hsmall : 32*s^2 ≤ γ)
    (hmeas : MeasurableSet S) (hw : Integrable w μ)
    (hpos : ∀ x, 0 < w x) (hmass : 0 < ∫ y, w y ∂μ)
    (osc : ∀ x y, log (w x) - log (w y) ≤ 16*s/h)
    (free : μ.real S ≤ C * exp (-γ/(h*s))) :
    (∫ x in S, w x ∂μ) / (∫ y, w y ∂μ) ≤ C * exp (-(γ/2)/(h*s)) := by
  have hdom : ∀ x y, w x ≤ exp (16*s/h) * w y := by
    intro x y
    have ha := exp_le_exp.mpr (sub_le_iff_le_add.mp (osc x y))
    rwa [exp_log (hpos x), exp_add, exp_log (hpos y)] at ha
  have hint := setIntegral_mono_on hw.integrableOn
    (integrable_const (μ := μ) (exp (16*s/h) * ∫ y, w y ∂μ)).integrableOn hmeas
    (fun x _ => dominated_by_average hw hdom x)
  rw [setIntegral_const, smul_eq_mul] at hint
  have hexp : -γ/(h*s) + 16*s/h ≤ -(γ/2)/(h*s) := by
    have hr : 16*s/h = 16*s^2/(h*s) := by field_simp; ring
    rw [hr, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hh hs).le
  apply (div_le_iff₀ hmass).mpr
  calc
    _ ≤ μ.real S * (exp (16*s/h) * ∫ y, w y ∂μ) := hint
    _ ≤ C * exp (-γ/(h*s)) * (exp (16*s/h) * ∫ y, w y ∂μ) :=
      mul_le_mul_of_nonneg_right free (mul_nonneg (exp_pos _).le hmass.le)
    _ = C * exp (-γ/(h*s) + 16*s/h) * ∫ y, w y ∂μ := by rw [exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) hC) hmass.le

end Tilt
/-- Integrate the one-coordinate estimate over the other paths. The
reference bridge may depend on the coordinate and the frozen paths.
Its marginal on the other paths has already been restricted to survival
of all preceding coordinates, so it need not be a probability measure. -/
theorem conditional_exit_of_tilt {Ω Θ Ξ : Type} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace Ξ] {ν : Measure Ω} {F : ℕ → Set Ω}
    (hs : 0 < s) (hh : 0 < h) (hC : 0 ≤ C) (small : 32*s^2 ≤ γ)
    (ρ : ℕ → Measure Θ) [∀ i, IsFiniteMeasure (ρ i)]
    (μ : ℕ → Θ → Measure Ξ) [∀ i θ, IsProbabilityMeasure (μ i θ)]
    (w : ℕ → Θ → Ξ → ℝ) (S : ℕ → Θ → Set Ξ)
    (mass : ∀ i < M, (ρ i).real Set.univ = ν.real (survived F i))
    (disintegrate : ∀ i < M, ν.real (survived F i \ F i) =
      ∫ θ, (∫ x in S i θ, w i θ x ∂μ i θ) / (∫ y, w i θ y ∂μ i θ) ∂ρ i)
    (hi : ∀ i < M, Integrable
      (fun θ => (∫ x in S i θ, w i θ x ∂μ i θ) / (∫ y, w i θ y ∂μ i θ)) (ρ i))
    (data : ∀ i < M, ∀ θ, MeasurableSet (S i θ) ∧ Integrable (w i θ) (μ i θ) ∧
      (∀ x, 0 < w i θ x) ∧ 0 < (∫ y, w i θ y ∂μ i θ) ∧
      (∀ x y, log (w i θ x) - log (w i θ y) ≤ 16*s/h) ∧
      (μ i θ).real (S i θ) ≤ C * exp (-γ/(h*s))) :
    ConditionalExit ν F M (C * exp (-(γ/2)/(h*s))) := by
  intro i hiM
  rw [disintegrate i hiM, ← mass i hiM, mul_comm, ← smul_eq_mul, ← integral_const]
  apply integral_mono (hi i hiM) (integrable_const _)
  intro θ
  obtain ⟨hm, hw, hwpos, hnorm, hosc, hfree⟩ := data i hiM θ
  exact bridge_exit hs hh hC small hm hw hwpos hnorm hosc hfree

/-- Path integral of the fourth-order residual. -/
def loss (M : ℕ) (h s : ℝ) (A : ℝ → Slab.Jet) :=
  ∫ t in (0:ℝ)..s, Slab.residual (A t) 4 M h t

/-- The common exit budget can be chosen independently of the volume.
Only h*s needs to be sufficiently small. -/
theorem profile_of_paths {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : ℕ → Set Ω} {F : ℕ → Set Ξ} {D : Set Ω} {A : Ω → ℝ → Slab.Jet}
    {K P B : ℝ} (hs : 0 < s) (hh : 0 < h) (hhs : h*s ≤ 1) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hγ : 0 < γ)
    (hconst : Slab.residualConstant 4 B / 5 ≤ C)
    (hsmall : C * (120 / γ^5 * (h*s)^5) ≤ 1/2)
    (hK : 0 < K) (hP : 0 < P)
    (he : ∀ i < M, MeasurableSet (E i)) (hf : ∀ i < M, MeasurableSet (F i))
    (reverse : ConditionalExit μ E M (C * exp (-γ/(h*s))))
    (bridge : ConditionalExit ν F M (C * exp (-γ/(h*s))))
    (hD : MeasurableSet D) (hsub : survived E M ⊆ D)
    (hi : IntegrableOn (fun ω => exp (-loss M h s (A ω))) D μ)
    (hres : ∀ ω ∈ D, IntervalIntegrable (fun t => Slab.residual (A ω t) 4 M h t) volume 0 s)
    (eqns : ∀ ω ∈ D, ∀ t ∈ Set.Ioo (0:ℝ) s,
      Slab.Transport (A ω t) 4 M t ∧ Slab.LocalBounds (A ω t) 4 M B t)
    (killed : Kd / P = ∫ ω in D, exp (-loss M h s (A ω)) ∂μ)
    (ratio : Kd / K = ν.real (survived F M)) :
    Profile M h s C γ K P := by
  have hz := mul_pos hh hs
  have hp : C * exp (-γ/(h*s)) ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hC (exp_pos _).le, (mul_le_mul_of_nonneg_left (exit_tail hz hγ) hC).trans hsmall⟩
  have hsrv := survival_of_paths hK hP hp hp he hf reverse bridge hD hsub hi
    (fun ω hω => integrated_path hs hh hhs hB (hres ω hω) (eqns ω hω)) killed ratio
  exact ⟨_, _, _, _, hsrv, mul_le_mul_of_nonneg_right hconst (pow_nonneg hz.le _), le_rfl, le_rfl⟩

end KS.Microscopic
