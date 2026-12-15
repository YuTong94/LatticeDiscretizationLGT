import KSRefinement.WilsonEarly
import KSRefinement.SpatialForcingBounds

/-!
# First differences of the Wilson nonlinearity at positive time
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N}
open MeasureTheory
variable {b : Vertex N}

def Second (f : Data N) (A : ℝ) := ∀ a, step a → Slope (D a f) A

def weightSecond (t : ℝ) := t^(253/200:ℝ)

theorem unweight_second (ht : 0 < t)
    (h : ∀ a b, step a → step b → weightSecond t * ‖D b (D a f)‖ ≤ A) :
    Second f (A*t^(-253/200:ℝ)) := by
  intro a ha b hb
  rw [neg_div]
  exact unweight ht (h a b ha hb)

private theorem combine (k : Scale K) (hu : 0 < u) (hu' : u ≤ 1) :
    K * (K^2*u^(-53/200:ℝ) * (K^5*u^(-253/200:ℝ)) + (K^2*u^(-153/200:ℝ))^2)
      + K * (K^2*u^(-53/200:ℝ))^2 * (K^2*u^(-153/200:ℝ)) ≤
        K^9*u^(-153/100:ℝ) := by
  have hk := k.pos
  rw [mul_mul_mul_comm (K^2),← Real.rpow_add hu,mul_pow (K^2),mul_pow (K^2),
    ← Real.rpow_mul_natCast hu.le,← Real.rpow_mul_natCast hu.le,← mul_assoc K ((K^2)^2),
    mul_mul_mul_comm (K*((K^2)^2)),← Real.rpow_add hu]
  have hp : u^((-53/200:ℝ)*↑(2:ℕ)+(-153/200)) ≤ u^(-153/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu' (by norm_num)
  rw [show (-53/200:ℝ) + -253/200 = -153/100 by norm_num,
    show (-153/200:ℝ)*↑(2:ℕ) = -153/100 by norm_num]
  have hh : K^8+K^5+K^7 ≤ K^9 := by
    have h₁ : K^5 ≤ K^8 := pow_le_pow_right₀ k.one (by norm_num)
    have h₂ : K^7 ≤ K^8 := pow_le_pow_right₀ k.one (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_right (show 3 ≤ K by linarith only [k.large])
      (pow_nonneg hk.le 8)
    linarith only [h₁,h₂,h₃]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hu.le (-153/100)))
  exact le_of_eq (by ring)

theorem Early.source_gradient_of (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ)
    (he : Second (Y t) (K^5*t^(-253/200:ℝ))) :
    Slope (nonlinear (Y t)) (K^9 * t^(-153/100:ℝ)) := by
  have hk := h.scale.pos
  have hp := ht.1
  have hs := (h.chart (Ioc_subset_Icc_self ht)).trans h.scale.chart.unit
  refine (h.scale.smooth.nonlinear_gradient hs (h.gradient ht) he).mono
    (le_trans ?_ (combine h.scale ht.1 (ht.2.trans h.time.unit)))
  have hv := h.value ht
  have hm := h.scale.stencil_mass
  gcongr

end KS.SpatialFlow.Local
