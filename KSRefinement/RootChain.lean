import KSRefinement.JacobianDecay

/-!
# Propagation of scalar derivative decay through a change of variables
-/
noncomputable section
namespace KS.Flat
open Decay Real Finset
open scoped Classical Matrix

variable {I J Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [PseudoMetricSpace Z] {p : I → Z} {q : J → Z} {η θ C A : ℝ} {z : Z}
  {F : (J → ℝ) → ℝ} {G : (I → ℝ) → J → ℝ} {x : I → ℝ}

omit [Fintype I] in
theorem first_chain (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x)
    (hh : ExpRows p q η C (jacobian G x)ᵀ)
    (ha : 0 ≤ A) (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hf : ∀ j, |Shell.partialD j F (G x)| ≤ A * exp (-θ*dist (q j) z)) (i : I) :
    |Shell.partialD i (F ∘ G) x| ≤ A*C*exp (-(min η θ)*dist (p i) z) := by
  let α := min η θ
  have hα : 0 ≤ α := le_min hη hθ
  have hr := hh.restrict (show α ≤ η from min_le_left ..) i
  rw [Shell.partialD,fderiv_comp x hF hG,ContinuousLinearMap.comp_apply,fderiv_grad,
    dotProduct,mul_right_comm A C]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  change |jacobian G x j i * Shell.partialD j F (G x)| ≤
    A * exp (-α*dist (p i) z) * (exp (α*dist (p i) (q j)) * |jacobian G x j i|)
  rw [abs_mul,mul_comm,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hf j).trans ?_) (abs_nonneg _)
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [exp_le_exp]
  have hu : α ≤ θ := min_le_right ..
  nlinarith only [mul_le_mul_of_nonneg_left (dist_triangle (p i) (q j) z) hα,
    mul_le_mul_of_nonneg_right hu (dist_nonneg (x := q j) (y := z))]

end KS.Flat
namespace KS.Flat
open Decay Real Axial Trial Grid Block
open scoped Classical Matrix

theorem clippedRoot_first (S : Schedule) (A : Interaction S) (hA : A.Regular) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B : Links, ∀ m j : ℕ,
      ∀ z : Point (N*2^k) (T*2^k),
      let F := clippedRoot N T k S.μ 1 (loopJet (A.atRatio m) (j+1)) B z
      ContDiff ℝ 1 F ∧ ∀ i x, |Shell.partialD i F x| ≤ D *
        exp (-(S.μ/2)*dist (finePos N T k i) (rootPos N T k z)) := by
  obtain ⟨C,hc,h⟩ := root_decay S.positive 1
  obtain ⟨M,hm,hv⟩ := A.initial hA
  refine ⟨M*C,mul_nonneg hm.le hc,?_⟩
  intro N T k _ _ B m j z
  have hj (e) := (loopJet_bound (A.atRatio m) (j+1) e).trans (hv m e)
  have he := h N T k B hj (t := 1) (by simp) z
  refine ⟨he.1,fun i x => ?_⟩
  have hu := he.2 x (fun _ => unit i) 0 i rfl
  simpa only [Shell.partialD,iteratedFDeriv_one_apply,Real.norm_eq_abs,unit_norm,
    Finset.prod_const_one,mul_one] using! hu

end KS.Flat
