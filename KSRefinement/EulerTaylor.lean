import KSRefinement.LocalMultiplier

/-!
# The two Taylor remainders in absolute logarithmic coordinates
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ} {f : E → F} {x : E}

theorem quadratic_remainder (D : E →L[ℝ] F) (hc : 0 ≤ C) (h0 : f 0 = 0)
    (hd : ∀ y, ‖y‖ ≤ ‖x‖ → DifferentiableAt ℝ f y)
    (h : ∀ y, ‖y‖ ≤ ‖x‖ → ∀ v, ‖fderiv ℝ f y v - D v‖ ≤ C*‖y‖*‖v‖) :
    ‖f x-D x‖ ≤ C*‖x‖^2 := by
  have hh (y) (hy : y ∈ closedBall 0 ‖x‖) :=
    (hd y (mem_closedBall_zero_iff.mp hy)).hasFDerivAt.sub D.hasFDerivAt
  have hb (y) (hy : y ∈ closedBall 0 ‖x‖) :
      ‖fderiv ℝ (fun u => f u-D u) y‖ ≤ C*‖x‖ := by
    rw [(hh y hy).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv := mem_closedBall_zero_iff.mp hy
    exact (h y hv v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc)
      (norm_nonneg _))
  have he := (convex_closedBall 0 ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hh y hy).differentiableAt) hb (mem_closedBall_self (norm_nonneg x))
    (mem_closedBall_zero_iff.mpr le_rfl)
  simpa only [Pi.sub_apply,h0,map_zero,sub_zero,sq,mul_assoc] using he

theorem flat_hard_error (k : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        ‖hard N T k 1 x - constraintMatrix N T k *ᵥ x‖ ≤ C*‖x‖^2 := by
  obtain ⟨r,C,hr,hc,h⟩ := jacobian_change_rows k
  obtain ⟨s,hs,hd⟩ := box_diff k
  refine ⟨min r s,C,lt_min hr hs,hc,?_⟩
  intro N T _ _ x hx
  apply quadratic_remainder (Matrix.toLin' (constraintMatrix N T k)).toContinuousLinearMap
    hc.le (hard_origin N T k)
  · intro y hy
    exact hd N T 1 (identity_flat.weaken hs.le) y ((hy.trans hx).trans (min_le_right ..))
  intro y hy v
  have he := (h N T 1 (identity_flat.weaken hr.le) 0 y (by simpa using hr.le)
    ((hy.trans hx).trans (min_le_left ..))).1
  rw [sub_zero] at he
  have hh := he.norm zero_le_one (by positivity) v
  rw [Matrix.sub_mulVec,hardMatrix,hardMatrix,constraint_jacobian,jacobian_apply] at hh
  exact hh

theorem flat_grad_error {S : Schedule} (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
        ‖gradVec (freeEnergy A m 0 1) x - gaussianMatrix N T k (2^m) S.c *ᵥ x‖ ≤ C*‖x‖^2 := by
  obtain ⟨_,C,_,hc,h⟩ := free_rows A hA k
  refine ⟨C,hc,?_⟩
  intro N T _ _ m x hx
  let f := (freeEnergy A m 0 1 : (Source N T k → ℝ) → ℝ)
  have h0 := classical_hessian A hA N T k m
  have he : gradVec f 0 = 0 := by
    funext i
    simp only [gradVec,f,freeEnergy_one,h0.2.1,ContinuousLinearMap.zero_apply]
    rfl
  have hd (y : Source N T k → ℝ) (hy : ‖y‖ ≤ ‖x‖) :=
    gradVec_derivative (freeEnergy_smooth A hA m 2 (by norm_num : |(0:ℝ)| ≤ 1)
      (1 : Links) (hy.trans_lt hx))
  apply quadratic_remainder (Matrix.toLin' (gaussianMatrix N T k (2^m) S.c)).toContinuousLinearMap
    hc he (fun y hy => (hd y hy).differentiableAt)
  intro y hy v
  unfold f
  rw [(hd y hy).fderiv]
  have hh := (h N T 1 m (by norm_num : |(0:ℝ)| ≤ 1) 0 y (by norm_num) (hy.trans_lt hx)).2
  rw [sub_zero,show hessian (freeEnergy A m 0 1) (0 : Source N T k → ℝ) =
    gaussianMatrix N T k (2^m) S.c by rw [freeEnergy_one]; exact h0.2.2] at hh
  have hv := hh.norm (by have := S.positive; positivity) (by positivity) v
  rw [Matrix.sub_mulVec] at hv
  exact hv

end KS.Flat
