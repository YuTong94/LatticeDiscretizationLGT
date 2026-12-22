import KSRefinement.ConstrainedEnergy

/-!
# Identity-background gap of the constrained energy

The gap is uniform in the two torus periods and the incoming ratio.
Both the solution map and the scalar energy are the nonlinear ones.
-/
noncomputable section
namespace KS.Flat
open Axial Block Decay
open scoped Matrix Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T] {r g η C : ℝ}

theorem identity_flat : Axial.Regular 0 1 := by
  intro x i j
  simp [face]

theorem HardChart.solutionMatrix_zero (h : HardChart N T k 1 r g η C) :
    solutionMatrix N T k 1 r 0 = 1 - flatProjection (constraintMatrix N T k) := by
  rw [solutionMatrix,h.solution_zero identity_flat,baseMatrix,hardMatrix,level_at_base,
    hardSection,baseMatrix,hardMatrix,normal_projection,constraint_jacobian]

theorem HardChart.identity_hessian (h : HardChart N T k 1 r g η C)
    (A : Interaction S) (hA : A.Regular) (m : ℕ) :
    let f := (constrainedEnergy A m 0 1 r : (Source N T k → ℝ) → ℝ)
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ hessian f 0 =
      flatHessian (constraintMatrix N T k) (gaussianMatrix N T k (2^m) S.c) := by
  have hz := h.solution_zero identity_flat
  obtain ⟨h0,h1,h2⟩ := classical_hessian A hA N T k m
  have he : ‖hardSolve N T k 1 r 0‖ < 1/3 := by rw [hz,norm_zero]; norm_num
  have hs : C * (‖(0 : Source N T k → ℝ)‖ + originCost k * 0) < r/2 := by
    simpa using half_pos h.chart.radius
  have hf := freeEnergy_smooth A hA m 2 (t := 0) (by simp) 1 he
  have hg := (h.derivative identity_flat le_rfl hs).1.differentiableAt
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [constrainedEnergy,Function.comp_apply,hz,freeEnergy_one,h0]
    simp [normalEnergy,mass]
  · unfold constrainedEnergy
    rw [fderiv_fun_add ((hf.differentiableAt (by norm_num)).comp 0 hg)
      ((normalEnergy_smooth _ 2).differentiable (by norm_num) _),
      fderiv_comp 0 (hf.differentiableAt (by norm_num)) hg,
      normalEnergy_gradient,hz,freeEnergy_one,h1]
    simp
  have hy := h.energy_hessian A hA m (t := 0) (by simp) identity_flat le_rfl hs he
  dsimp only at hy
  rw [hz,freeEnergy_one,h1,h2,h.solutionMatrix_zero,baseMatrix,hardMatrix,constraint_jacobian] at hy
  have he' : Matrix.of (fun _ _ => (0:ℝ)) = (0 : Matrix (Source N T k) (Source N T k) ℝ) := rfl
  simpa [flatHessian,he'] using hy

theorem constrained_gap (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m : ℕ,
      let f := (constrainedEnergy A m 0 1 r : (Source N T k → ℝ) → ℝ)
      f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧ Gap b (hessian f 0) := by
  obtain ⟨r,g,η,C,hr,_,_,_,_,hc⟩ := hard_chart k
  obtain ⟨b,hb,hh⟩ := classical_gap S k
  refine ⟨r,b,hr,hb,?_⟩
  intro N T _ _ m
  have hu := hc N T 1 (fun _ _ _ _ => rfl) (identity_flat.weaken hr.le)
  obtain ⟨h0,h1,h2⟩ := hu.identity_hessian A hA m
  exact ⟨h0,h1,h2.symm ▸ hh N T m⟩

end KS.Flat
