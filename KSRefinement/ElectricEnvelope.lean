import KSRefinement.SliceEntropy

/-!
# Uniform off-diagonal decay for the electric kernel

Split at the middle. The chordal triangle estimate allows the
exponential weight to be placed on either half, leaving a free
supremum on the other half.
-/

noncomputable section
namespace KS.Micro
open Wilson Real

theorem exp_tangent (x y : ℝ) : (x-y+1)*exp y ≤ exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (exp_pos y).le
  rwa [← exp_add,sub_add_cancel] at h

theorem exp_weighted {m : ℝ} (hm : 0 ≤ m) (a b : ℝ) :
    (m+1)*exp (a+m*b) ≤ exp ((m+1)*a)+m*exp ((m+1)*b) := by
  linarith only [exp_tangent ((m+1)*a) (a+m*b),
    mul_le_mul_of_nonneg_left (exp_tangent ((m+1)*b) (a+m*b)) hm]

variable {N : ℕ} [NeZero N]

theorem midpoint {r : ℝ} (hr : 0 ≤ r) (U V W : Config N) :
    2*exp (r*shiftCost U V) ≤ exp (4*r*shiftCost U W) + exp (4*r*shiftCost V W) := by
  have h := exp_weighted zero_le_one (2*r*shiftCost U W) (2*r*shiftCost V W)
  rw [one_mul,one_mul,show (1:ℝ)+1 = 2 by norm_num,
    show 2*(2*r*shiftCost U W) = 4*r*shiftCost U W by ring,
    show 2*(2*r*shiftCost V W) = 4*r*shiftCost V W by ring] at h
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left (shift_triangle U V W) hr])) (by norm_num)) h

end KS.Micro
namespace KS.Hamiltonian.Poly.Family
open Wilson MeasureTheory Set Function Filter Real Micro

variable {N : ℕ} [NeZero N] {G a r D t : ℝ} {hG : 0 < G}
  (B : Family N hG a) (P : Family N hG 0)

theorem dominated_free (ht : 0 < t) (U V : Config N) : B.k t U V ≤ P.k t U V :=
  le_of_tendsto ((B.uniform_kernel P ht).tendsto_at (U,V))
    (Eventually.of_forall fun j => (P.trotter_le a ht j U V).2)

theorem continuous_row (t : ℝ) (U : Config N) : Continuous (B.k t U) :=
  (B.continuous_k t).comp (continuous_const.prodMk continuous_id)

theorem endpoint_bound (ht : 0 < t) (hr : 0 ≤ r) (hc : 2*r * (G*t) ≤ 1/2)
    (hs : ∀ U V, P.k (t/2) U V ≤ exp (fee D N)) (U V : Config N) :
    exp (r*shiftCost U V) * P.k t U V ≤ exp (fee (D+1) N) := by
  let H := fun (X W : Config N) => exp (fee D N) *
    (P.k (t/2) X W * exp (4*r*shiftCost X W))
  have hH (X) : Integrable (H X) (spatialHaar N) :=
    (continuous_const.mul ((P.continuous_row _ X).mul (expShift X _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle (X) : (∫ W, H X W ∂spatialHaar N) ≤ exp (fee (D+1) N) := by
    unfold H
    rw [integral_const_mul,fee_add,exp_add]
    exact mul_le_mul_of_nonneg_left ((P.shift_tail (half_pos ht) (by positivity)
      (by linarith only [hc]) X).trans (power_two _)) (exp_pos _).le
  have hi : Integrable (fun W =>
      2*exp (r*shiftCost U V)*(P.k (t/2) U W*P.k (t/2) V W)) (spatialHaar N) :=
    (continuous_const.mul ((P.continuous_row _ U).mul
      (P.continuous_row _ V))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hi ((hH U).add (hH V)) (by
    intro W
    have hu := P.nonnegative (half_pos ht) U W
    have hv := P.nonnegative (half_pos ht) V W
    change _ ≤ H U W + H V W
    refine (mul_le_mul_of_nonneg_right (midpoint hr U V W) (mul_nonneg hu hv)).trans ?_
    unfold H
    have h₁ := mul_le_mul_of_nonneg_right (hs V W) (mul_nonneg hu (exp_pos (4*r*shiftCost U W)).le)
    have h₂ := mul_le_mul_of_nonneg_right (hs U W) (mul_nonneg hv (exp_pos (4*r*shiftCost V W)).le)
    linarith only [h₁,h₂])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,← P.half_kernel ht,integral_add (hH U) (hH V)] at h
  linarith only [h,hle U,hle V]

end KS.Hamiltonian.Poly.Family
