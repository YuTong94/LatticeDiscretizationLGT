import KSRefinement.ShellTail
import KSRefinement.Slab

/-!
# Product balls in the shell integral

A bound on the logarithm of the retained mass needs more than a union
bound when the volume is large. The quantile draw maps a full product
of normal intervals into the given ball. Independence applies on the
input side, before tilting.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Reconstruction
open scoped NNReal

def box (J : Type) (a : ℝ) := (outside J a)ᶜ

def exit (a : ℝ) := 2 * exp (-(a^2)/2)

theorem exit_pos (a : ℝ) : 0 < exit a := mul_pos zero_lt_two (exp_pos _)

variable {J : Type} {a R D u : ℝ}

theorem mem_box {x : Row J} : x ∈ box J a ↔ ∀ i, |x i| < a := by
  simp [box,outside]

variable [Fintype J]

theorem box_measurable (J : Type) [Fintype J] (a : ℝ) :
    MeasurableSet (box J a) := (outside_measurable J a).compl

theorem normal_box (J : Type) [Fintype J] (a : ℝ) :
    (normals J).real (box J a) =
      (gaussianReal 0 1).real {x : ℝ | |x| < a} ^ Fintype.card J := by
  have h : box J a = univ.pi (fun _ => {x : ℝ | |x| < a}) := by
    ext x
    rw [mem_box,mem_univ_pi]
    rfl
  rw [h,measureReal_def,normals,Measure.pi_pi,ENNReal.toReal_prod,Finset.prod_const,
    Finset.card_univ]
  rfl

theorem normal_survival (J : Type) [Fintype J] (ha : 0 ≤ a) (he : exit a ≤ 1/2) :
    exp (-(2 * exit a * Fintype.card J)) ≤ (normals J).real (box J a) := by
  have hp : 0 < 1 - exit a := by linarith
  have hr : exp (-(2 * exit a)) ≤ 1 - exit a :=
    (le_log_iff_exp_le hp).mp (Slab.log_survival (exit_pos a).le he)
  have ht := gaussian_tail (X := id) (Measure.map_id (μ := gaussianReal 0 1)) ha
  have hm : MeasurableSet {x : ℝ | a ≤ |id x|} :=
    measurableSet_le measurable_const continuous_id.abs.measurable
  have h₁ : 1 - exit a ≤ (gaussianReal 0 1).real {x : ℝ | |x| < a} := by
    rw [show {x : ℝ | |x| < a} = {x : ℝ | a ≤ |id x|}ᶜ by ext; simp,
      measureReal_compl hm,probReal_univ]
    exact sub_le_sub_left ht _
  rw [normal_box,mul_comm _ (Fintype.card J:ℝ),← mul_neg,exp_natCast_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (hr.trans h₁) _

variable {t : ℝ≥0}

omit [Fintype J] in
theorem image_box {F : Row J → Row J}
    (hc : ∀ z i, |F z i - √(t:ℝ) * z i| ≤ D*t)
    (ht : t ≠ 0) (hr : √(t:ℝ) * a + D*t ≤ R) :
    box J a ⊆ F ⁻¹' box J R := by
  intro z hz
  apply mem_box.mpr
  intro i
  have hp : 0 < (t : ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
  have hi := mul_lt_mul_of_pos_left (mem_box.mp hz i) (sqrt_pos.mpr hp)
  have h := (abs_sub_abs_le_abs_sub _ _).trans (hc z i)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at h
  linarith

theorem box_mass {F : Row J → Row J} {μ : Measure (Row J)}
    (hf : MeasurePreserving F (normals J) μ)
    (hc : ∀ z i, |F z i - √(t:ℝ) * z i| ≤ D*t)
    (ha : 0 ≤ a) (he : exit a ≤ 1/2) (ht : t ≠ 0) (hr : √(t:ℝ) * a + D*t ≤ R) :
    exp (-(2 * exit a * Fintype.card J)) ≤ μ.real (box J R) := by
  rw [← hf.measureReal_preimage (box_measurable J R).nullMeasurableSet]
  exact (normal_survival J ha he).trans (measureReal_mono (image_box hc ht hr))

theorem law_box (J : Type) [Fintype J] (ha : 0 ≤ a) (he : exit a ≤ 1/2)
    (ht : t ≠ 0) (hr : √(t:ℝ) * a ≤ R) :
    exp (-(2 * exit a * Fintype.card J)) ≤ (law J t).real (box J R) :=
  box_mass (D := 0) (scale J t) (by simp) ha he ht (by simpa)

theorem tilted_box [DecidableEq J] {V : Row J → ℝ}
    (hm : Bounded V) (hv : Differentiable ℝ V) (hs : Slope V D)
    (hd : 0 ≤ D) (hu : u ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (he : exit a ≤ 1/2)
    (ht : t ≠ 0) (hr : √(t:ℝ) * a + D*t ≤ R) :
    exp (-(2 * exit a * Fintype.card J)) ≤ (tilt (law J t) V u).real (box J R) := by
  obtain ⟨_,hf,hc⟩ := coupling hm hv hs hd ht hu
  exact box_mass hf hc ha he ht hr

end KS.Shell
