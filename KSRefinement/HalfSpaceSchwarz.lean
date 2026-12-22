import KSRefinement.HalfSpaceObservable

/-!
# Cauchy--Schwarz for the reflected product

A complex test recovers symmetry as well as nonnegativity. The
quadratic discriminant argument includes zero norm observables.
-/

noncomputable section
namespace KS.Plane
open MeasureTheory Filter Grid Binary
open scoped ComplexOrder ComplexConjugate

variable {N T : ℕ} [NeZero N] [NeZero T] {P : Plane}
  {μ : Measure (SpaceTime N T)} [IsFiniteMeasure μ]

structure Half (P : Plane) (f : SpaceTime N T → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ B : ℝ, ∀ U, ‖f U‖ ≤ B
  local_eq : ∀ U V, Agree (P.zone N T) (lift U) (lift V) → f U = f V

def pair (P : Plane) (μ : Measure (SpaceTime N T)) (f g : SpaceTime N T → ℝ) :=
  ∫ U, f U * g (P.onGrid U) ∂μ

variable {f g : SpaceTime N T → ℝ}

theorem Half.integrable (hf : P.Half f) (hg : P.Half g) (z : ℂ) :
    Integrable (fun U => z * ((f U * g (P.onGrid U) : ℝ) : ℂ)) μ := by
  obtain ⟨B,hB⟩ := hg.bound
  have hi : Integrable (fun U => g (P.onGrid U)) μ :=
    (integrable_const B).mono' (hg.meas.comp P.measurable_onGrid).aestronglyMeasurable
      (Eventually.of_forall fun U => hB _)
  obtain ⟨C,hC⟩ := hf.bound
  exact (hi.bdd_mul (c := C) hf.meas.aestronglyMeasurable (ae_of_all _ hC)).ofReal.const_mul _

theorem Positive.two (h : Positive μ) (hf : P.Half f) (hg : P.Half g) (z : ℂ) :
    0 ≤ conj z * z * (P.pair μ f f : ℂ) + conj z * (P.pair μ f g : ℂ) +
      z * (P.pair μ g f : ℂ) + (P.pair μ g g : ℂ) := by
  let F := fun U => z * (f U : ℂ) + (g U : ℂ)
  have hm : Measurable F :=
    ((Complex.continuous_ofReal.measurable.comp hf.meas).const_mul z).add
      (Complex.continuous_ofReal.measurable.comp hg.meas)
  have hl : P.LocalTo F := by
    intro U V huv
    unfold F
    rw [hf.local_eq _ _ huv,hg.local_eq _ _ huv]
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  have hb' (U) : ‖F U‖ ≤ ‖z‖ * a + b := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _)) (hb _)
  have h₁ := hf.integrable (μ := μ) hf (conj z*z)
  have h₂ := hf.integrable (μ := μ) hg (conj z)
  have h₃ := hg.integrable (μ := μ) hf z
  have h₄ := hg.integrable (μ := μ) hg 1
  refine (h.observable P F hm hl hb').trans_eq ?_
  have he (U) : conj (F U) * F (P.onGrid U) =
      conj z * z * ((f U * f (P.onGrid U) : ℝ) : ℂ) +
      conj z * ((f U * g (P.onGrid U) : ℝ) : ℂ) +
      z * ((g U * f (P.onGrid U) : ℝ) : ℂ) +
      1 * ((g U * g (P.onGrid U) : ℝ) : ℂ) := by
    simp only [F,map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [he]
  erw [integral_add ((h₁.add h₂).add h₃) h₄,integral_add (h₁.add h₂) h₃,integral_add h₁ h₂]
  simp only [integral_const_mul,integral_complex_ofReal,one_mul,pair]

theorem Positive.schwarz (h : Positive μ) (hf : P.Half f) (hg : P.Half g) :
    P.pair μ f g ^ 2 ≤ P.pair μ f f * P.pair μ g g := by
  have hi := (Complex.nonneg_iff.mp (h.two hf hg Complex.I)).2
  simp [Complex.mul_im] at hi
  have hsym : P.pair μ f g = P.pair μ g f := by linarith
  have hq (x : ℝ) : 0 ≤ P.pair μ f f * (x*x) + (2*P.pair μ f g) * x + P.pair μ g g := by
    have ht := (Complex.nonneg_iff.mp (h.two hf hg x)).1
    simp [Complex.mul_im,Complex.mul_re,← hsym] at ht
    linarith only [ht]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

end KS.Plane
