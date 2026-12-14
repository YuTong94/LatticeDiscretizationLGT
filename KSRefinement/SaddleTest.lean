import KSRefinement.FiberQuadratic

/-!
# A single test for the uniform estimate of (G2)

Pair the fine equation with x plus a small multiple of a bounded
lift of the multiplier. The cost of the cross term is absorbed by
positivity of the quadratic form evaluated on the same test vector.
-/

noncomputable section
namespace KS.Fiber
open Real
open scoped InnerProductSpace

def liftCost (b : ℝ) := b * 128^4

def saddleCost (a b : ℝ) := 520 * (ellipticity / a + liftCost b)

theorem ellipticity_pos : 0 < ellipticity := by
  unfold ellipticity Gaussian.coefficient
  positivity

theorem cost_large {b : ℝ} (hb : 1 ≤ b) : 1 ≤ liftCost b :=
  one_le_mul_of_one_le_of_one_le hb (by norm_num)

theorem cost_pos {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) : 0 < saddleCost a b := by
  have := ellipticity_pos
  have := zero_lt_one.trans_le (cost_large hb)
  unfold saddleCost
  positivity

theorem saddle_scalar {S Z A B F Y D : ℝ} (hs : 0 ≤ S) (hz : 0 ≤ Z) (ha : 0 ≤ A)
    (hb : 1 ≤ B) (hf : 0 ≤ F) (hy : 0 ≤ Y) (hd : 0 < D)
    (hY : Y ≤ S) (hS : S^2 ≤ D * (A + Y^2))
    (ht : A + B⁻¹ * Z^2 ≤ 2 * (S + 128*Z) * F + 2*Y*Z) :
    S + Z ≤ 520 * (D + B) * (F + Y) := by
  have hp := zero_lt_one.trans_le hb
  have he : A + B⁻¹ * Z^2 + Y^2 ≤ 260 * (S+Z) * (F+Y) := by
    have hu := mul_le_mul_of_nonneg_right hY hy
    linarith only [ht,hu,mul_nonneg hs hf,mul_nonneg hz hf,mul_nonneg hs hy,mul_nonneg hz hy]
  have hs' : S^2 ≤ D * (A + B⁻¹ * Z^2 + Y^2) :=
    hS.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (le_add_of_nonneg_right (by positivity)) _) hd.le)
  have hz' : Z^2 ≤ B * (A + B⁻¹ * Z^2 + Y^2) := by
    rw [mul_add,mul_add,mul_inv_cancel_left₀ hp.ne']
    exact (le_add_of_nonneg_left (mul_nonneg hp.le ha)).trans (le_add_of_nonneg_right (by positivity))
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ D+B by positivity)
  rw [add_mul D B] at hh
  by_cases h : S+Z = 0
  · rw [h]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (add_nonneg hs hz) (Ne.symm h))
  linarith only [hh,hs',hz',sq_nonneg (S-Z)]

variable {N : ℕ} {θ : Momentum} {a b : ℝ} {K : Links N →L[ℂ] Links N}

def H1 (θ : Momentum) (x : Links N) := √(‖x‖^2 + energy θ x)

theorem H1_sq (θ : Momentum) (x : Links N) : H1 θ x ^ 2 = ‖x‖^2 + energy θ x :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (energy_nonneg θ x))

theorem le_H1 (θ : Momentum) (x : Links N) : ‖x‖ ≤ H1 θ x :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (energy_nonneg θ x))

theorem grad_le_H1 (θ : Momentum) (x : Links N) : gradNorm θ x ≤ H1 θ x :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem re_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    (⟪x,y⟫_ℂ).re ≤ ‖x‖ * ‖y‖ :=
  (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

namespace Quadratic
variable (q : Quadratic θ a b K) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
include q hN hθ

theorem coercive (x : Links N) : H1 θ x ^ 2 ≤ ellipticity / a *
    ((⟪x,fixed θ K x⟫_ℂ).re + ‖L N θ x‖^2) := by
  have ha := q.positive
  rw [H1_sq]
  refine (G1 hN hθ x).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc,mul_comm _ a,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (q.fixed_lower hN hθ x)
    (mul_le_of_le_one_left (sq_nonneg _) q.small)) ellipticity_pos.le

theorem test (x : Links N) (z : Vector) :
    (⟪x,fixed θ K x⟫_ℂ).re + (liftCost b)⁻¹ * ‖z‖^2 ≤
      2 * (H1 θ x + 128*‖z‖) * ‖fixed θ K x + Lstar N θ z‖ + 2 * ‖L N θ x‖ * ‖z‖ := by
  let t := (liftCost b)⁻¹
  let y := principal hN θ z
  let u := x + t • y
  let f := fixed θ K x + Lstar N θ z
  have hb := cost_large q.large
  have hp := zero_lt_one.trans_le hb
  have ht : 0 < t := inv_pos.mpr hp
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ hb
  have hu : ‖u‖ ≤ H1 θ x + 128 * ‖z‖ := by
    refine (norm_add_le _ _).trans (add_le_add (le_H1 θ x) ?_)
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (principal_norm hN hθ z)
  have hh := q.fixed_nonneg hN hθ (x + t • y)
  rw [cross (q.fixed_symm hN hθ)] at hh
  have hy : t^2 * (⟪y,fixed θ K y⟫_ℂ).re ≤ t * ‖z‖^2 := by
    have h₁ := (q.fixed_upper hN hθ y).trans (mul_le_mul_of_nonneg_left
      (principal_bound hN hθ z) (zero_le_one.trans q.large))
    rw [← mul_assoc b] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)).trans_eq ?_
    change t^2 * (liftCost b * ‖z‖^2) = _
    rw [← mul_assoc,sq,mul_assoc t t,show t * liftCost b = 1 from inv_mul_cancel₀ hp.ne',mul_one]
  have hpair := (re_le u f).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have id : (⟪u,f⟫_ℂ).re = (⟪x,fixed θ K x⟫_ℂ).re + (⟪L N θ x,z⟫_ℂ).re +
      t * (⟪y,fixed θ K x⟫_ℂ).re + t * ‖z‖^2 := by
    have he : L N θ y = z := principal_right hN hθ _
    unfold u f
    rw [inner_add_left,inner_add_right,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
      inner_add_right,← link_adjoint,← link_adjoint,he,Complex.add_re,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,re_self]
    ring
  have hlo : -(⟪L N θ x,z⟫_ℂ).re ≤ ‖L N θ x‖ * ‖z‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  change _ + t * ‖z‖^2 ≤ 2 * _ * ‖f‖ + _
  linarith only [hh,hy,hpair,id,hlo]

theorem saddle_bound (x : Links N) (z : Vector) :
    H1 θ x + ‖z‖ ≤ saddleCost a b * (‖fixed θ K x + Lstar N θ z‖ + ‖L N θ x‖) :=
  saddle_scalar (sqrt_nonneg _) (norm_nonneg _) (q.fixed_nonneg hN hθ _)
    (cost_large q.large) (norm_nonneg _) (norm_nonneg _)
    (div_pos ellipticity_pos q.positive) ((contractL hN hθ _).trans (le_H1 _ _))
    (q.coercive hN hθ _) (q.test hN hθ x z)

end Quadratic
end KS.Fiber
