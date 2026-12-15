import KSRefinement.QuadraticConstraint

/-!
# The periodic linear Euler equation with the actual hard differential

The Gaussian lift is the unique solution of the two constrained
equations. A single finite-range section computes a multiplier in
every period. The minimum has a positive gap on the whole kernel.
-/
noncomputable section
namespace KS.Flat
open Decay Finset SlabTime
open scoped Classical Matrix

variable {N T M k : ℕ} [NeZero N] [NeZero T] [NeZero M] {c : ℝ}

theorem gaussLift_stationary (hc : Short c) (k : ℕ) (A : Target N T → ℝ) :
    Critical (constraintMatrix N T k) (gaussianMatrix N T k M c) (gaussLift M k c A) := by
  apply critical_minimum (polar_symm _)
  intro z hz
  rw [gaussLift_constraint hc.1 (NeZero.pos M)] at hz
  exact gaussLift_quad hc hz

theorem gaussLift_euler (hc : Short c) (k : ℕ) (A : Target N T → ℝ) :
    gaussianMatrix N T k M c *ᵥ gaussLift M k c A =
      (constraintMatrix N T k)ᵀ *ᵥ ((sectionMatrix N T k)ᵀ *ᵥ
        (gaussianMatrix N T k M c *ᵥ gaussLift M k c A)) :=
  (gaussLift_stationary hc k A).multiplier (matrix_section N T k)

theorem gaussian_kernel_gap (k : ℕ) (hc : Short c) :
    ∃ b : ℝ, 0 < b ∧ ∀ N T M, ∀ [NeZero N] [NeZero T] [NeZero M],
      ∀ v : Source N T k → ℝ, constraintMatrix N T k *ᵥ v = 0 →
      b * mass v ≤ quad (gaussianMatrix N T k M c) v := by
  obtain ⟨b,hb,h⟩ := gaussian_gap k hc
  refine ⟨b,hb,?_⟩
  intro N T M _ _ _ v hv
  have hh := h N T M (NeZero.pos M) v
  rw [flatHessian_quad,Matrix.sub_mulVec,Matrix.one_mulVec,flatProjection,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,
    Matrix.mulVec_zero,sub_zero] at hh
  simpa only [mass,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero] using hh

theorem gaussian_kernel_zero (hc : Short c) (v : Source N T k → ℝ)
    (hv : constraintMatrix N T k *ᵥ v = 0) (hz : quad (gaussianMatrix N T k M c) v = 0) :
    v = 0 := by
  obtain ⟨b,hb,h⟩ := gaussian_kernel_gap k hc
  have hm : mass v ≤ 0 := by
    apply le_of_mul_le_mul_left _ hb
    rw [mul_zero,← hz]
    exact h N T M v hv
  funext i
  have he : v i ^ 2 ≤ mass v :=
    single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (he.trans hm) (sq_nonneg _))

theorem gaussLift_unique (hc : Short c) {F : Source N T k → ℝ}
    {A : Target N T → ℝ} (hf : constraintMatrix N T k *ᵥ F = A)
    (hs : Critical (constraintMatrix N T k) (gaussianMatrix N T k M c) F) :
    F = gaussLift M k c A :=
  hs.unique (gaussLift_stationary hc k A)
    (hf.trans (gaussLift_constraint hc.1 (NeZero.pos M) k A).symm) (gaussian_kernel_zero hc)

theorem gaussLift_pythagoras (hc : Short c) {F : Source N T k → ℝ}
    {A : Target N T → ℝ} (hf : constraintMatrix N T k *ᵥ F = A) :
    gaussian N T k M c F = gaussian N T k M c (gaussLift M k c A) +
      gaussian N T k M c (F - gaussLift M k c A) := by
  let G := gaussLift M k c A
  have hh : constraintMatrix N T k *ᵥ (F-G) = 0 := by
    rw [Matrix.mulVec_sub,hf,gaussLift_constraint hc.1 (NeZero.pos M),sub_self]
  have he := quad_ray (show (gaussianMatrix N T k M c)ᵀ = _ from polar_symm _) G (F-G) 1
  rw [(gaussLift_stationary hc k A) _ hh,one_smul,add_sub_cancel,
    gaussian_matrix hc (NeZero.pos M),gaussian_matrix hc (NeZero.pos M),
    gaussian_matrix hc (NeZero.pos M),mul_zero,zero_mul,add_zero,one_pow,mul_one,
    ← mul_add] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he

end KS.Flat
