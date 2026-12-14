import KSRefinement.ClassicalTrial

/-!
# Uniform expansion of the classical trial energy at identity

The coefficient at degree two is the minimizing Gaussian form.
The same estimate controls the extra powers of the coupling and
the cubic error, with a single volume factor.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Block Trial Finset
open Grid (Point)
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {t : ℝ}

def sites (N T k : ℕ) [NeZero N] [NeZero T] : ℝ :=
  Fintype.card (Point (N*2^k) (T*2^k))

theorem sites_nonneg (N T k : ℕ) [NeZero N] [NeZero T] : 0 ≤ sites N T k :=
  Nat.cast_nonneg _

theorem cost_state (x : Source N T k → ℝ) :
    Grid.W (state x) ≤ sites N T k * (216 * ‖x‖^2) := by
  have he (v : Site) (i j : Fin 3) : Axial.cost (face (nonlinear x) v i j) ≤ 72*‖x‖^2 := by
    have h := pow_le_pow_left₀ (gap_nonneg _) (nonlinear_regular x v i j) 2
    rw [gap_sq] at h
    linarith only [h]
  rw [Grid.W]
  refine (sum_le_sum (g := fun _ => 216 * ‖x‖^2) ?_).trans_eq ?_
  · intro v _
    rw [Grid.siteCost,lift_state]
    exact (add_le_add (add_le_add (he _ _ _) (he _ _ _)) (he _ _ _)).trans_eq (by ring)
  rw [sum_const,card_univ,nsmul_eq_mul]
  rfl

def trialEnergy (A : Interaction S) (r : ℕ) (t : ℝ) (x : Source N T k → ℝ) :=
  polynomial S.μ t (state x) (A.atRatio r)

theorem trial_bound (A : Interaction S) (hA : A.Regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ k r : ℕ, ∀ t : ℝ, 0 ≤ t →
      ∀ x : Source N T k → ℝ, ‖x‖ < logRadius → t + 12*‖x‖ ≤ 1 →
        |trialEnergy A r t x - gaussian N T k (2^r) S.c x| ≤
          C * sites N T k * (t + ‖x‖) * ‖x‖^2 := by
  obtain ⟨B,hb,hv⟩ := A.initial hA
  let P := totalPrice S.positive B
  let D := rootCost S.short.1
  have hp : 0 ≤ P := totalPrice_nonneg S.positive hb.le
  have hd : 0 ≤ D := rootCost_nonneg _
  refine ⟨2592*P + 3*D,by positivity,?_⟩
  intro N T _ _ k r t ht x hx hu
  have hr : Axial.Regular (t + 12*‖x‖) (Grid.lift (state x)) := by
    rw [lift_state]
    exact fun v i j => (nonlinear_regular x v i j).trans (le_add_of_nonneg_left ht)
  have he := remainder_closed S.positive ht (le_add_of_nonneg_right (by positivity)) hu hr (hv r)
  rw [principal_power] at he
  have hm : P * (t + 12*‖x‖) ≤ P * (12*(t + ‖x‖)) :=
    mul_le_mul_of_nonneg_left (by linarith only [ht]) hp
  have hv' := sites_nonneg N T k
  have hc := mul_le_mul hm (cost_state x) (Grid.W_nonneg _) (by positivity)
  have hg := cubic_power S.short (by positivity : 0 < 2^r) hx
  have hq : sites N T k * (3 * D * ‖x‖^3) ≤ sites N T k * (3 * D * (t+‖x‖) * ‖x‖^2) := by
    rw [pow_succ' ‖x‖ 2,← mul_assoc (3*D)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left ht) (by positivity)) (sq_nonneg _)) hv'
  refine (abs_sub_le _ (SlabTime.totalPower (2^r) S.c (state x)) _).trans
    ((add_le_add (he.trans hc) (hg.trans hq)).trans_eq ?_)
  ring

theorem classical_gap (S : Schedule) (k : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ r : ℕ,
      Decay.Gap b (Decay.flatHessian (constraintMatrix N T k)
        (gaussianMatrix N T k (2^r) S.c)) := by
  obtain ⟨b,hb,h⟩ := gaussian_gap k S.short
  refine ⟨b,hb,?_⟩
  intro N T _ _ r
  exact h N T _ (by positivity)

end KS.Flat
