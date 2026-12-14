import KSRefinement.HeatSurvival
import KSRefinement.Identification

/-!
# Pointwise suppression in the two endpoint costs

One rate works for all lattice sizes with spatial spacing L/N
and temporal spacing τ/N. The constant in the upper bound comes
from a single fixed-volume heat series.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Micro

variable {N : ℕ} [NeZero N] {G a r D t : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

theorem half_ceiling (ht : 0 < t)
    (hs : ∀ U V, P.k (t/2) U V ≤ exp (fee D N)) (U V : Config N) :
    B.k t U V ≤ exp (fee D N) * (B.S (t/2) 1 U).re := by
  have hp := half_pos ht
  rw [B.half_kernel ht,B.action_real hp]
  simp only [ContinuousMap.one_apply,Complex.one_re,mul_one]
  rw [← integral_const_mul]
  have hi := (B.continuous_row (t/2) U).integrable_of_hasCompactSupport (μ := spatialHaar N)
    (HasCompactSupport.of_compactSpace _)
  have hj := ((B.continuous_row (t/2) U).mul
    (B.continuous_row (t/2) V)).integrable_of_hasCompactSupport (μ := spatialHaar N)
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hj (hi.const_mul _) (fun W => ?_)
  dsimp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((B.dominated_free P hp V W).trans (hs V W))
    (B.nonnegative hp U W)

theorem joint_bound (ht : 0 < t) (hr : 0 ≤ r)
    (hv : 4*r ≤ (t/2)*(4/(G*a^2))) (hc : 16*r*(G*t) ≤ 1/2)
    (hs : ∀ U V, P.k (t/2) U V ≤ exp (fee D N)) (U V : Config N) :
    exp (r * (energy U + shiftCost U V)) * B.k t U V ≤ exp (fee (D+1) N) := by
  have hb : 0 ≤ r * (G*t) := by positivity
  rcases le_total (energy U) (shiftCost U V) with h|h
  · have h₁ := P.endpoint_bound ht (show 0 ≤ 2*r by positivity)
      (by linarith only [hc,hb]) hs U V
    exact (mul_le_mul (exp_le_exp.mpr (by nlinarith only [h,hr]))
      (B.dominated_free P ht U V) (B.nonnegative ht _ _) (exp_pos _).le).trans h₁
  have h₂ := B.survival_bound (half_pos ht) U (show 0 ≤ 2*r by positivity)
    (by linarith only [hv]) (by linarith only [hc])
  have hk := (B.half_ceiling P ht hs U V).trans
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le)
  refine (mul_le_mul (exp_le_exp.mpr
    (show r * (energy U + shiftCost U V) ≤ 2*r*energy U by nlinarith only [h,hr]))
    hk (B.nonnegative ht _ _) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← mul_assoc (exp (2*r*energy U)),← exp_add (2*r*energy U),add_neg_cancel,exp_zero,one_mul,
    fee_add,exp_add]
  exact mul_le_mul_of_nonneg_left (power_two N) (exp_pos _).le

end KS.Hamiltonian.Poly.Family
namespace KS.Micro
open Wilson Energy Real Hamiltonian

variable {N : ℕ} [NeZero N] {G τ L : ℝ}

def rate (G L τ : ℝ) := min (τ/(2*G*L^2)) (1/(32*G*τ))

theorem rate_pos (hg : 0 < G) (hl : 0 < L) (ht : 0 < τ) : 0 < rate G L τ := by
  unfold rate
  positivity

theorem rate_bounds (hg : 0 < G) (hl : 0 < L) (ht : 0 < τ) {z : ℝ} (hz : 0 < z) :
    4 * (rate G L τ * z) ≤ (τ/z/2)*(4/(G*(L/z)^2)) ∧
      16 * (rate G L τ * z) * (G*(τ/z)) ≤ 1/2 := by
  constructor
  · calc
      _ ≤ 4 * (τ/(2*G*L^2) * z) := by unfold rate; gcongr; exact min_le_left _ _
      _ = _ := by field_simp; ring
  calc
    _ ≤ 16*(1/(32*G*τ)*z)*(G*(τ/z)) := by unfold rate; gcongr; exact min_le_right _ _
    _ = _ := by field_simp; ring

theorem kernel_bound (hg : 0 < G) (hl : 0 < L) (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (K : Heat N G (L/N)) (U V : Config N),
      exp (rate G L τ * N * (energy U + shiftCost U V)) * K.kernel (τ/N) U V ≤
        exp (fee D N) := by
  obtain ⟨D,hD,h⟩ := free_ceiling hg (half_pos ht)
  refine ⟨D+1,by positivity,fun N _ K U V => ?_⟩
  obtain ⟨P⟩ := Poly.family N hg 0
  obtain ⟨B⟩ := Poly.family N hg (L/N)
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨hv,hc⟩ := rate_bounds hg hl ht hn
  have hp := div_pos ht hn
  rw [K.unique B.heat hg hp]
  exact B.joint_bound P hp (mul_nonneg (rate_pos hg hl ht).le hn.le) hv hc
    (fun X Y => by rw [div_right_comm]; exact h N P X Y) U V

end KS.Micro
