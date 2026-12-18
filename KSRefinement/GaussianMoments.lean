import KSRefinement.ShellCoupling

/-!
# Integrability of polynomials in a finite family of independent normals
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped NNReal

variable {X I J : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
  [Fintype J] {t : ℝ≥0}

def Moments (μ : Measure X) (f : X → ℝ) := ∀ n : ℕ, Integrable (fun x => f x ^ n) μ

theorem Moments.integrable (h : Moments μ f) : Integrable f μ := by simpa using h 1

theorem Moments.abs (h : Moments μ f) : Moments μ (fun x => |f x|) :=
  fun n => by simpa only [abs_pow] using (h n).abs

theorem Moments.const [IsFiniteMeasure μ] (a : ℝ) : Moments μ (fun _ => a) :=
  fun _ => integrable_const _

theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x * g x) := by
  intro n
  have h₀ := ((hf (n*2)).add (hg (n*2)))
  refine h₀.mono' ((hf.integrable.aestronglyMeasurable.mul
    hg.integrable.aestronglyMeasurable).pow _) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,mul_pow,abs_mul]
  simp only [pow_mul,Pi.add_apply]
  nlinarith [sq_nonneg (|f x ^ n| - |g x ^ n|),sq_abs (f x ^ n),sq_abs (g x ^ n)]

theorem Moments.add (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun x => f x + g x) := by
  intro n
  refine (((hf n).abs.add (hg n).abs).const_mul ((2:ℝ)^n)).mono'
    ((hf.integrable.aestronglyMeasurable.add hg.integrable.aestronglyMeasurable).pow _)
    (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,abs_pow]
  have h₁ : |f x + g x| ≤ 2 * max |f x| |g x| :=
    (abs_add_le _ _).trans (by linarith [le_max_left |f x| |g x|,le_max_right |f x| |g x|])
  refine (pow_le_pow_left₀ (abs_nonneg _) h₁ n).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases max_choice |f x| |g x| with h|h <;> rw [h] <;> simp [show 0 ≤ |g x| ^ n by positivity,
    show 0 ≤ |f x| ^ n by positivity]

theorem Moments.prod [IsFiniteMeasure μ] {g : I → X → ℝ} (s : Finset I)
    (h : ∀ i, Moments μ (g i)) : Moments μ (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Moments.const (μ := μ) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

theorem Moments.sum [IsFiniteMeasure μ] {g : I → X → ℝ} (s : Finset I)
    (h : ∀ i, Moments μ (g i)) : Moments μ (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Moments.const (μ := μ) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem Moments.normal (h : HasLaw f (gaussianReal 0 t) μ) : Moments μ f := by
  apply integrable_pow_of_mem_interior_integrableExpSet
  apply mem_interior_iff_mem_nhds.mpr
  refine Eventually.of_forall fun v => Integrable.of_integral_ne_zero ?_
  change mgf f μ v ≠ 0
  rw [mgf_gaussianReal h]
  exact (exp_pos _).ne'

theorem moments_coord (t : ℝ≥0) (i : J) : Moments (law J t) (fun x => x i) := by
  have h : Moments (Reconstruction.normals J) (fun x => √(t:ℝ) * x i) :=
    (Moments.const _).mul (Moments.normal ⟨measurable_pi_apply i |>.aemeasurable, Reconstruction.coordinate_law i⟩)
  intro n
  exact ((scale J t).integrable_comp
    (g := fun x : Row J => x i ^ n)
      ((measurable_pi_apply i).pow_const n).aestronglyMeasurable).mp (h n)

theorem moments_pair (t : ℝ≥0) (a : Row J) : Moments (law J t) (pair a) := by
  unfold pair
  have h (i : J) : Moments (law J t) (fun x => a i * x i) :=
    (Moments.const (μ := law J t) (a i)).mul (moments_coord t i)
  exact Moments.sum univ h

end KS.Shell
