import KSRefinement.TiltInterpolation

/-!
# Derivatives of the componentwise cutoff and composition of Jacobians
-/
noncomputable section
namespace KS.Flat
open Decay Real Finset
open scoped Matrix Classical

variable {I J K Z : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace Z] {u : ℝ} {x : I → ℝ}

theorem jacobian_comp {F : (I → ℝ) → J → ℝ} {G : (J → ℝ) → K → ℝ}
    (hg : DifferentiableAt ℝ G (F x)) (hf : DifferentiableAt ℝ F x) :
    jacobian (G ∘ F) x = jacobian G (F x) * jacobian F x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec,jacobian_apply,jacobian_apply,jacobian_apply,
    fderiv_comp x hg hf]
  rfl

omit [DecidableEq J] in
theorem jacobian_derivative {F : (I → ℝ) → J → ℝ} {L : Matrix J I ℝ}
    (h : HasFDerivAt F (Matrix.toLin' L).toContinuousLinearMap x) :
    jacobian F x = L := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacobian_apply,h.fderiv]
  rfl

theorem trim.lipschitz (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖fderiv ℝ (trim u) t 1‖ ≤ C := by
  obtain ⟨C,hc,h⟩ := trim.bound hu 1
  refine ⟨C,zero_lt_one.trans_le hc,fun t => ?_⟩
  have hh := (iteratedFDeriv ℝ 1 (trim u) t).le_opNorm (fun _ => (1:ℝ))
  simpa only [iteratedFDeriv_one_apply,norm_one,prod_const_one,one_pow,mul_one] using
    hh.trans (mul_le_mul_of_nonneg_right (h.estimate 1 le_rfl t) (by positivity))

theorem trimBox_entry (u : ℝ) (x : I → ℝ) (i j : I) :
    jacobian (trimBox u) x i j = fderiv ℝ (trim u) (x i) (unit j i) := by
  have he := hasFDerivAt_pi'.mp
    (((trimBox_smooth u 1).differentiable (by simp)) x).hasFDerivAt i
  have hh := (((trim.smooth u 1).differentiable (by simp)) (x i)).hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).hasFDerivAt
  exact DFunLike.congr_fun (he.unique hh) (unit j)

theorem trimBox_rows {C : ℝ} (h : ∀ t, ‖fderiv ℝ (trim u) t 1‖ ≤ C)
    (p : I → Z) (η : ℝ) (x : I → ℝ) :
    ExpRows p p η C (jacobian (trimBox u) x) ∧
    ExpRows p p η C (jacobian (trimBox u) x)ᵀ := by
  have he : (jacobian (trimBox u) x)ᵀ = jacobian (trimBox u) x := by
    ext i j
    by_cases hij : i = j
    · subst i
      rfl
    simp [Matrix.transpose_apply,trimBox_entry,unit,Pi.single_apply,hij,Ne.symm hij]
  rw [he,and_self]
  intro i
  rw [sum_eq_single i]
  · simpa [trimBox_entry,unit,Real.norm_eq_abs] using h (x i)
  · intro j _ hj
    simp [trimBox_entry,unit,Pi.single_apply,hj,Ne.symm hj]
  · simp

end KS.Flat
