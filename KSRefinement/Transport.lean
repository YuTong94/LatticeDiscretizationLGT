import KSRefinement.Iteration
import KSRefinement.Comparison
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multiplicative errors under positive integration

Each scale has its own measurable space, for example the regular
configurations at that scale. A measure on each finer fiber may include
the coarea factor and the indicator of the retained domain. Neither a
probability normalization nor a common ambient space is needed.

We track a scale-dependent scalar independent of the field. It can be
different for the two cutoff families. It disappears when the densities
are normalized. The terminal bound uses the shell cost sum of Section 4.
-/

open MeasureTheory Finset
noncomputable section
namespace KS.Transport

section Pointwise
variable {X : Type*} {f g h : X → ℝ} {δ ε : ℝ}

/-- Two-sided multiplicative comparison, including on a common zero set. -/
structure Bounds (ε : ℝ) (f g : X → ℝ) : Prop where
  upper : ∀ x, f x ≤ Real.exp ε * g x
  lower : ∀ x, g x ≤ Real.exp ε * f x

/-- The trial weight g can be multiplied by one field-independent constant. -/
def LogError (ε : ℝ) (f g : X → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Bounds ε f (fun x => c * g x)

theorem Bounds.trans (hfg : Bounds δ f g) (hgh : Bounds ε g h) :
    Bounds (δ + ε) f h := by
  constructor
  · intro x
    rw [Real.exp_add, mul_assoc]
    exact (hfg.upper x).trans (mul_le_mul_of_nonneg_left (hgh.upper x) (Real.exp_pos _).le)
  · intro x
    rw [Real.exp_add, mul_comm (Real.exp δ), mul_assoc]
    exact (hgh.lower x).trans (mul_le_mul_of_nonneg_left (hfg.lower x) (Real.exp_pos _).le)

theorem Bounds.scale (hfg : Bounds ε f g) {c : ℝ} (hc : 0 ≤ c) :
    Bounds ε (fun x => c * f x) (fun x => c * g x) := by
  constructor
  · intro x
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfg.upper x) hc
  · intro x
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfg.lower x) hc

theorem LogError.trans (hfg : LogError δ f g) (hgh : LogError ε g h) :
    LogError (δ + ε) f h := by
  obtain ⟨c, hc, hf⟩ := hfg
  obtain ⟨d, hd, hg⟩ := hgh
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  simpa only [mul_assoc] using hf.trans (hg.scale hc.le)

theorem LogError.symm (hfg : LogError ε f g) : LogError ε g f := by
  obtain ⟨c, hc, h⟩ := hfg
  have h' : Bounds ε (fun x => c * g x) f := ⟨h.lower, h.upper⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using
    h'.scale (inv_pos.mpr hc).le

theorem LogError.weaken (hfg : LogError δ f g) (hle : δ ≤ ε)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) : LogError ε f g := by
  obtain ⟨c, hc, h⟩ := hfg
  have hmono := Real.exp_le_exp.mpr hle
  exact ⟨c, hc,
    fun x => (h.upper x).trans
      (mul_le_mul_of_nonneg_right hmono (mul_nonneg hc.le (hg x))),
    fun x => (h.lower x).trans (mul_le_mul_of_nonneg_right hmono (hf x))⟩

/-- On strictly positive densities the ratio formulation is equivalent to
a uniform logarithmic remainder modulo a scalar. -/
theorem logError_iff (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    LogError ε f g ↔ ∃ L : ℝ, ∀ x, |Real.log (f x) - Real.log (g x) - L| ≤ ε := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨Real.log c, fun x => ?_⟩
    have hu := Real.log_le_log (hf x) (h.upper x)
    have hl := Real.log_le_log (mul_pos hc (hg x)) (h.lower x)
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hc (hg x)).ne',
      Real.log_mul hc.ne' (hg x).ne', Real.log_exp] at hu
    rw [Real.log_mul hc.ne' (hg x).ne',
      Real.log_mul (Real.exp_pos _).ne' (hf x).ne', Real.log_exp] at hl
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨L, h⟩
    refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
    constructor
    · intro x
      have hu := (abs_le.mp (h x)).2
      have hm := Real.exp_le_exp.mpr (show Real.log (f x) ≤ ε + (L + Real.log (g x)) by
        linarith)
      simpa only [Real.exp_add, Real.exp_log (hf x), Real.exp_log (hg x)] using hm
    · intro x
      have hl := (abs_le.mp (h x)).1
      have hm := Real.exp_le_exp.mpr (show L + Real.log (g x) ≤ ε + Real.log (f x) by
        linarith)
      simpa only [Real.exp_add, Real.exp_log (hf x), Real.exp_log (hg x)] using hm

end Pointwise

section Integration
variable {X Y : Type*} [MeasurableSpace X] {f g : X → ℝ} {ε : ℝ}

/-- Positive integration over a fiber, without normalization. -/
def integrate (K : Y → Measure X) (f : X → ℝ) (y : Y) : ℝ := ∫ x, f x ∂K y

theorem LogError.integrate {K : Y → Measure X} (hfg : LogError ε f g)
    (hf : ∀ y, Integrable f (K y)) (hg : ∀ y, Integrable g (K y)) :
    LogError ε (integrate K f) (integrate K g) := by
  obtain ⟨c, hc, h⟩ := hfg
  refine ⟨c, hc, ?_⟩
  constructor
  · intro y
    have hm := integral_mono (hf y) (((hg y).const_mul c).const_mul (Real.exp ε)) h.upper
    simpa only [Transport.integrate, integral_const_mul] using hm
  · intro y
    have hm := integral_mono ((hg y).const_mul c) ((hf y).const_mul (Real.exp ε)) h.lower
    simpa only [Transport.integrate, integral_const_mul] using hm

end Integration

/-! ## Successive regular fibers -/

/-- Conditions through the finite terminal depth N. The exact law f
integrates without error, and the trial law g satisfies the stated
one-step approximation. Only integrability on each fiber is required. -/
structure Shells {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (N : ℕ) (K : ∀ n, X (n + 1) → Measure (X n))
    (f g : ∀ n, X n → ℝ) (η : ℝ) (ε : ℕ → ℝ) : Prop where
  initial : LogError η (f 0) (g 0)
  nonneg : ∀ n, n ≤ N → ∀ x, 0 ≤ f n x ∧ 0 ≤ g n x
  integrable : ∀ n, n < N → ∀ y,
    Integrable (f n) (K n y) ∧ Integrable (g n) (K n y)
  exact_step : ∀ n, n < N → f (n + 1) = integrate (K n) (f n)
  trial_step : ∀ n, n < N → LogError (ε n) (integrate (K n) (g n)) (g (n + 1))

namespace Shells
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {N : ℕ}
variable {K : ∀ n, X (n + 1) → Measure (X n)} {f g : ∀ n, X n → ℝ}
variable {η : ℝ} {ε : ℕ → ℝ} (H : Shells N K f g η ε)
include H

/-- Integrating a two-sided bound adds no new error. Only the fresh
one-step errors enter the sum. -/
theorem cumulative {n : ℕ} (hn : n ≤ N) :
    LogError (η + ∑ j ∈ range n, ε j) (f n) (g n) := by
  induction n with
  | zero => simpa using H.initial
  | succ n ih =>
    have hi := H.integrable n hn
    rw [sum_range_succ, ← add_assoc, H.exact_step n hn]
    exact ((ih (Nat.le_of_succ_le hn)).integrate
      (fun y => (hi y).1) (fun y => (hi y).2)).trans (H.trial_step n hn)

/-- A microscopic error B a² and shell errors C r² yield O(b²) on the
common grid b = a s^n. The two constants are independent of the depth. -/
theorem quadratic {a s B C : ℝ} (hs : 1 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hη : η ≤ B * a ^ 2) (hε : ∀ j, j < N → ε j ≤ C * (a * s ^ j) ^ 2)
    {n : ℕ} (hn : n ≤ N) :
    LogError ((B + C / (s ^ 2 - 1)) * (a * s ^ n) ^ 2) (f n) (g n) := by
  refine (H.cumulative hn).weaken ?_ (fun x => (H.nonneg n hn x).1)
    (fun x => (H.nonneg n hn x).2)
  have hi : η ≤ B * (a * s ^ n) ^ 2 := by
    rw [mul_pow]
    exact hη.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (sq_nonneg a) (one_le_pow₀ (one_le_pow₀ hs.le))) hB)
  have hu : ∑ j ∈ range n, ε j ≤ C * (a * s ^ n) ^ 2 / (s ^ 2 - 1) := by
    refine (sum_le_sum (s := range n) (g := fun j => C * (a * s ^ j) ^ 2)
      (fun j hj => hε j (lt_of_lt_of_le (mem_range.mp hj) hn))).trans ?_
    exact Iteration.sum_shell_cost (cost := fun j => C * (a * s ^ j) ^ 2)
      hs hC (fun _ => le_rfl) n
  exact (add_le_add hi hu).trans_eq (by ring)

end Shells

/-! ## Normalization and total variation -/

section Normalization
variable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
variable {μ ν ρ : Measure X} {ε : ℝ}

private theorem normalized_upper (hfg : LogError ε f g)
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf₀ : 0 < ∫ x, f x ∂ρ) (hg₀ : 0 < ∫ x, g x ∂ρ)
    (hg' : ∀ x, 0 ≤ g x) (x : X) :
    f x / (∫ t, f t ∂ρ) ≤ Real.exp (2 * ε) * (g x / (∫ t, g t ∂ρ)) := by
  obtain ⟨c, _, h⟩ := hfg
  have hmass : c * (∫ t, g t ∂ρ) ≤ Real.exp ε * (∫ t, f t ∂ρ) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hg.const_mul c) (hf.const_mul (Real.exp ε)) h.lower
  rw [← mul_div_assoc, div_le_div_iff₀ hf₀ hg₀, two_mul, Real.exp_add]
  calc
    _ ≤ Real.exp ε * (c * g x) * (∫ t, g t ∂ρ) :=
      mul_le_mul_of_nonneg_right (h.upper x) hg₀.le
    _ = (Real.exp ε * g x) * (c * (∫ t, g t ∂ρ)) := by ring
    _ ≤ (Real.exp ε * g x) * (Real.exp ε * (∫ t, f t ∂ρ)) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg (Real.exp_pos _).le (hg' x))
    _ = _ := by ring

/-- Normalization on any fixed fiber costs a factor two in the logarithm.
The field-independent scalar is gone. -/
theorem LogError.normalize (hfg : LogError ε f g)
    (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf₀ : 0 < ∫ x, f x ∂ρ) (hg₀ : 0 < ∫ x, g x ∂ρ)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    Bounds (2 * ε) (fun x => f x / (∫ t, f t ∂ρ)) (fun x => g x / (∫ t, g t ∂ρ)) :=
  ⟨normalized_upper hfg hf hg hf₀ hg₀ hg', normalized_upper hfg.symm hg hf hg₀ hf₀ hf'⟩

theorem rescale_density (hμ : Comparison.NormalizedDensity μ ρ f)
    {c : ℝ} (hc : 0 < c) : Comparison.NormalizedDensity μ ρ (fun x => c * f x) where
  nonneg := hμ.nonneg.mono fun _ hx => mul_nonneg hc.le hx
  integrable := hμ.integrable.const_mul c
  mass_pos := by rw [integral_const_mul]; exact mul_pos hc hμ.mass_pos
  event := by
    intro s hs
    rw [integral_const_mul, integral_const_mul, mul_left_comm, hμ.event s hs]

theorem LogError.tv_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfg : LogError ε f g) (hε : 0 ≤ ε) (hμ : Comparison.NormalizedDensity μ ρ f)
    (hν : Comparison.NormalizedDensity ν ρ g) :
    Comparison.tv μ ν ≤ 4 * ε := by
  obtain ⟨c, hc, h⟩ := hfg
  exact Comparison.tv_le_four_mul hε
    (Comparison.tv_le_of_density_ratio hμ (rescale_density hν hc) hε
      (ae_of_all _ h.upper) (ae_of_all _ h.lower))

/-- The two accumulated errors and the discrepancy of the two terminal
trial densities are sufficient for the conditioned comparison in (18). -/
theorem two_trial_tv [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u v : X → ℝ} {δ η : ℝ} (hμ : Comparison.NormalizedDensity μ ρ f)
    (hν : Comparison.NormalizedDensity ν ρ g)
    (hf : LogError δ f u) (hg : LogError η g v) (huv : LogError ε u v)
    (hcost : 0 ≤ δ + ε + η) :
    Comparison.tv μ ν ≤ 4 * (δ + ε + η) :=
  ((hf.trans huv).trans hg.symm).tv_le hcost hμ hν

end Normalization

/-! ## Backward conditional likelihoods -/

section Product
variable {Y : Type*} {s a C : ℝ} {N : ℕ}

private theorem product_upper {p q : ℕ → Y → ℝ} (hs : 1 < s) (hC : 0 ≤ C)
    (hp : ∀ j, j < N → ∀ y, 0 ≤ p j y)
    (hq : ∀ j, j < N → ∀ y, 0 ≤ q j y)
    (h : ∀ j, j < N → ∀ y, p j y ≤ Real.exp (C * (a * s ^ j) ^ 2) * q j y)
    (y : Y) :
    (∏ j ∈ range N, p j y) ≤ Real.exp (C * (a * s ^ N) ^ 2 / (s ^ 2 - 1)) *
      ∏ j ∈ range N, q j y := by
  have cost := Iteration.sum_shell_cost (cost := fun j => C * (a * s ^ j) ^ 2)
    hs hC (fun _ => le_rfl) N
  calc
    _ ≤ ∏ j ∈ range N, Real.exp (C * (a * s ^ j) ^ 2) * q j y :=
      prod_le_prod₀ (fun j hj => hp j (mem_range.mp hj) y) (fun j hj => h j (mem_range.mp hj) y)
    _ = Real.exp (∑ j ∈ range N, C * (a * s ^ j) ^ 2) * ∏ j ∈ range N, q j y := by
      rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr cost)
      (prod_nonneg fun j hj => hq j (mem_range.mp hj) y)

end Product

section Backward
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {N : ℕ}
variable {K : ∀ n, X (n + 1) → Measure (X n)}
variable {f g : ∀ n, X n → ℝ} {η : ℝ} {ε : ℕ → ℝ}

/-- The product of conditional densities below the terminal mesh.
The history x is used only at indices 0 through N. -/
def likelihood (K : ∀ n, X (n + 1) → Measure (X n)) (f : ∀ n, X n → ℝ)
    (N : ℕ) (x : ∀ n, X n) : ℝ :=
  ∏ j ∈ range N, f j (x j) / integrate (K j) (f j) (x (j + 1))

/-- With the same terminal marginal, the product of backward densities
has log error of order S², S = a s^N, uniformly over all histories. -/
theorem Shells.backward_likelihood (H : Shells N K f g η ε)
    {a s B C : ℝ} (hs : 1 < s) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hη : η ≤ B * a ^ 2) (hε : ∀ j, j < N → ε j ≤ C * (a * s ^ j) ^ 2)
    (mass : ∀ j, j < N → ∀ y,
      0 < integrate (K j) (f j) y ∧ 0 < integrate (K j) (g j) y) :
    Bounds (2 * (B + C / (s ^ 2 - 1)) * (a * s ^ N) ^ 2 / (s ^ 2 - 1))
      (likelihood K f N) (likelihood K g N) := by
  let p := fun j (x : ∀ n, X n) => f j (x j) / integrate (K j) (f j) (x (j + 1))
  let q := fun j (x : ∀ n, X n) => g j (x j) / integrate (K j) (g j) (x (j + 1))
  have hC' : 0 ≤ 2 * (B + C / (s ^ 2 - 1)) :=
    mul_nonneg zero_le_two (add_nonneg hB (div_nonneg hC (by nlinarith)))
  have hp : ∀ j, j < N → ∀ x, 0 ≤ p j x := fun j hj x =>
    div_nonneg (H.nonneg j hj.le (x j)).1 (mass j hj _).1.le
  have hq : ∀ j, j < N → ∀ x, 0 ≤ q j x := fun j hj x =>
    div_nonneg (H.nonneg j hj.le (x j)).2 (mass j hj _).2.le
  have step : ∀ j, j < N →
      Bounds (2 * (B + C / (s ^ 2 - 1)) * (a * s ^ j) ^ 2) (p j) (q j) := by
    intro j hj
    have hi := H.integrable j hj
    have hf := H.nonneg j hj.le
    have hn := H.quadratic hs hB hC hη hε hj.le
    have hh (y : X (j + 1)) := hn.normalize (hi y).1 (hi y).2
      (mass j hj y).1 (mass j hj y).2 (fun z => (hf z).1) (fun z => (hf z).2)
    rw [mul_assoc]
    exact ⟨fun x => (hh (x (j + 1))).upper (x j), fun x => (hh (x (j + 1))).lower (x j)⟩
  exact ⟨product_upper (a := a) hs hC' hp hq (fun j hj => (step j hj).upper),
    product_upper (a := a) hs hC' hq hp (fun j hj => (step j hj).lower)⟩

end Backward
end KS.Transport
