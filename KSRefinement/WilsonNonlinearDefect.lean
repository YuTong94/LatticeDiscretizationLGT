import KSRefinement.WilsonRemainderComparison

/-!
# Integrable consistency bound after the two-mesh restart

The exponent is the sum of the first two derivative exponents
for a field and its second difference, or twice the exponent
for a first difference.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Finset Smooth Set
variable {M m : ℕ} [NeZero M] {f : Data N} {a : Vertex N} {b : Vertex M} {A B E K t τ : ℝ}
open Real
variable {Y : ℝ → Data N} {δ u : ℝ}

private theorem coefficients (k : Scale K) :
    5*K^8 + 5*K^5 + 4*K^7 + 2*K^9 ≤ K^10 := by
  have h₁ : K^8 ≤ K^9 := pow_le_pow_right₀ k.one (by norm_num)
  have h₂ : K^5 ≤ K^9 := pow_le_pow_right₀ k.one (by norm_num)
  have h₃ : K^7 ≤ K^9 := pow_le_pow_right₀ k.one (by norm_num)
  have hh := mul_le_mul_of_nonneg_right (show 16 ≤ K by linarith only [k.large])
    (pow_nonneg k.pos.le 9)
  linarith only [h₁,h₂,h₃,hh]

private theorem combine (k : Scale K) (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ A) :
    K * (5 * A * (K^2*t^(-53/200:ℝ) * (K^5*t^(-253/200:ℝ)) + (K^2*t^(-153/200:ℝ))^2)) +
      (K * (K^2*t^(-53/200:ℝ))^2 * (4 * A * (K^2*t^(-153/200:ℝ))) +
        2 * A * K * (K^2*t^(-53/200:ℝ))^4) ≤ K^10*A*t^(-153/100:ℝ) := by
  have hk := k.pos
  rw [mul_mul_mul_comm (K^2),← Real.rpow_add ht,mul_pow (K^2),mul_pow (K^2),mul_pow (K^2),
    ← Real.rpow_mul_natCast ht.le,← Real.rpow_mul_natCast ht.le,← Real.rpow_mul_natCast ht.le,
    ← mul_assoc K ((K^2)^2),← mul_assoc (4*A),mul_mul_mul_comm (K*((K^2)^2)),
    ← Real.rpow_add ht]
  have hp : t^((-53/200:ℝ)*↑(2:ℕ)+(-153/200)) ≤ t^(-153/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)
  have hq : t^((-53/200:ℝ)*↑(4:ℕ)) ≤ t^(-153/100:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num)
  rw [show (-53/200:ℝ) + -253/200 = -153/100 by norm_num,
    show (-153/200:ℝ)*↑(2:ℕ) = -153/100 by norm_num]
  refine (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity))
      (by positivity)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (coefficients k) hb) (Real.rpow_nonneg ht.le (-153/100)))
  exact le_of_eq (by ring)

omit [NeZero M] in
theorem Early.coarse_chart (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) (hm : mesh M ≤ t) :
    mesh M * (K^2*t^(-53/200:ℝ)) ≤ 1 := by
  have hp := ht.1
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ K^2*t^(-53/200:ℝ))).trans ?_
  have hs := (h.time.mono ht.1.le ht.2).small h.scale (n := 2) (by norm_num)
    (p := 1 + -53/200) (by norm_num)
  rw [Real.rpow_add hp,Real.rpow_one] at hs
  rwa [mul_left_comm]

theorem Early.defect (h : Early f K τ Y) (hn : N = M*m)
    (ht : t ∈ Ioc 0 τ) (hm : mesh M ≤ t) :
    ‖nonlinear (sample M N m (Y t)) - sample M N m (nonlinear (Y t))‖ ≤
      K^10*mesh M*t^(-153/100:ℝ) := by
  have hv := h.value ht
  have hp := mesh_pos M
  have hh := ht.1
  have hk := h.scale.pos
  have hs := (mul_le_mul_of_nonneg_left hv hp.le).trans (h.coarse_chart ht hm)
  refine (h.scale.smooth.nonlinear_compare hn (h.gradient ht) (h.second ht) hs).trans
    (le_trans ?_ (combine h.scale ht.1 (ht.2.trans h.time.unit) hp.le))
  have hw := h.scale.stencil_mass
  gcongr

end KS.SpatialFlow.Local
