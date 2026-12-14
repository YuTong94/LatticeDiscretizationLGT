import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# A normalized Fourier integral and contour translation

The two vertical sides of the rectangle have identical integrands.
Both positive and negative imaginary shifts are allowed.
-/

noncomputable section
namespace KS.Brillouin
open Real Set MeasureTheory
open scoped ComplexConjugate

def mean (f : ℝ → ℂ) := ((2*π:ℝ):ℂ)⁻¹ * ∫ t in -π..π, f t

variable {f g : ℝ → ℂ} {A R b : ℝ}

theorem endpoints : -π ≤ π := neg_le_self pi_pos.le

theorem mean_norm (hf : ∀ t, ‖f t‖ ≤ A) : ‖mean f‖ ≤ A := by
  rw [mean,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (fun t _ => hf t)
  rw [sub_neg_eq_add,← two_mul,abs_of_pos (by positivity)] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
    have := pi_pos
    field_simp)

theorem mean_const_mul (a : ℂ) (f : ℝ → ℂ) : mean (fun t => a * f t) = a * mean f := by
  rw [mean,mean,intervalIntegral.integral_const_mul,mul_left_comm]

theorem mean_mul_const (a : ℂ) (f : ℝ → ℂ) : mean (fun t => f t * a) = mean f * a := by
  rw [mean,mean,intervalIntegral.integral_mul_const,mul_assoc]

theorem mean_sub (hf : Continuous f) (hg : Continuous g) :
    mean (fun t => f t - g t) = mean f - mean g := by
  rw [mean,mean,mean,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),mul_sub]

theorem mean_neg (f : ℝ → ℂ) : mean (fun t => f (-t)) = mean f := by
  rw [mean,mean,intervalIntegral.integral_comp_neg,neg_neg]

theorem mean_conj (f : ℝ → ℂ) : mean (fun t => conj (f t)) = conj (mean f) := by
  simp only [mean,intervalIntegral.integral_of_le endpoints,integral_conj,map_mul,map_inv₀,
    Complex.conj_ofReal]

theorem mean_continuous {X : Type} [TopologicalSpace X] {f : X → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun x => mean (f x)) :=
  continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const)

theorem mean_swap {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) :
    mean (fun s => mean (f s)) = mean (fun t => mean (fun s => f s t)) := by
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (-π) π)).prod (volume.restrict (Ioc (-π) π))) := by
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [mean,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le endpoints,
    integral_const_mul]
  rw [integral_integral_swap hi]

def line (x y : ℝ) : ℂ := x + y * Complex.I

@[simp] theorem line_re (x y : ℝ) : (line x y).re = x := by simp [line]
@[simp] theorem line_im (x y : ℝ) : (line x y).im = y := by simp [line]
@[simp] theorem line_zero (x : ℝ) : line x 0 = x := by simp [line]

theorem shift (hb : |b| < R) {F : ℂ → ℂ}
    (hF : ∀ z, |z.im| < R → DifferentiableAt ℂ F z)
    (hp : ∀ z, F (z + 2*(π:ℂ)) = F z) :
    mean (fun t : ℝ => F t) = mean (fun t => F (line t b)) := by
  have hh : DifferentiableOn ℂ F (uIcc (line (-π) 0).re (line π b).re ×ℂ
      uIcc (line (-π) 0).im (line π b).im) := by
    intro z hz
    simp only [line_re,line_im,Complex.mem_reProdIm] at hz
    have h := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-|b|) |b| from
      ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
      (show b ∈ Icc (-|b|) |b| from ⟨neg_abs_le _,le_abs_self _⟩) hz.2
    exact (hF z ((abs_le.mpr h).trans_lt hb)).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    F (line (-π) 0) (line π b) hh
  have hv (y : ℝ) : F ((π:ℂ) + y*Complex.I) = F ((-π:ℝ) + (y:ℂ)*Complex.I) := by
    rw [← hp (((-π:ℝ):ℂ) + (y:ℂ)*Complex.I),Complex.ofReal_neg]
    congr 1
    ring
  simp only [line_re,line_im,Complex.ofReal_zero,zero_mul,add_zero,hv,
    add_sub_cancel_right,sub_eq_zero] at he
  exact congrArg (fun v => ((2*π:ℝ):ℂ)⁻¹ * v) he

end KS.Brillouin
