import KSRefinement.RepeatFields
import KSRefinement.SpinVariation

/-!
# The classical form and the linearized constraint on repeated fields
-/
noncomputable section
namespace KS.Flat
open Grid Axial Cube Cover Decay Block Trial Finset
open scoped Classical Matrix

variable {N T k L : ℕ} {B : Links} {S : Schedule} {m : ℕ}

theorem root_periodic (hb : Repeats N T B) (μ t : ℝ) (v : Jets)
    (x y : Site) (he : project N T x = project N T y) :
    scaledRoot μ t v x B = scaledRoot μ t v y B := by
  have hh (e : Edge) : loop x B e = loop y B e := by
    have h := SlabTime.move_loop y (x-y) B e
    rw [hb.translate (by rw [project_sub,he,sub_self]),sub_add_cancel] at h
    exact h.symm
  simp only [scaledRoot,Axial.density,series,summand,iter,Axial.monomial,Axial.color,hh]

variable [NeZero N] [NeZero T] [NeZero L]

theorem free_repeat (hb : Repeats N T B) (A : Interaction S) (m : ℕ) (t : ℝ) :
    freeEnergy (N := N*L) (T := T*L) (k := k) A m t B ∘ repeatFine N T k L =
      (L:ℝ)^3 • freeEnergy (N := N) (T := T) (k := k) A m t B := by
  funext x
  simp only [freeEnergy,Function.comp_apply,Pi.smul_apply,smul_eq_mul,background,array_repeat]
  have hp : Repeats (N*2^k) (T*2^k) (realize (2^k) B (array x)) :=
    realize_period (by positivity) hb (inflate_period _)
  exact cell_multiple (mul_right_comm N L (2^k)) (mul_right_comm T L (2^k))
    (fun z => scaledRoot S.μ t (A.atRatio m) z _) (root_periodic hp _ _ _)

theorem quad_const_smul {I : Type} [Fintype I] [DecidableEq I] (c : ℝ) {f : (I → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (x : I → ℝ) :
    quad (hessian (c • f) 0) x = c * quad (hessian f 0) x := by
  rw [quad_hessian,quad_hessian]
  have hd : ContDiffAt ℝ (↑(2:ℕ)) f 0 := by norm_num; exact hf
  have he := congrArg (fun D => D ![x,x])
    (iteratedFDeriv_const_smul_apply (a := c) hd)
  simpa only [ContinuousMultilinearMap.smul_apply,smul_eq_mul,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] using he

theorem quad_repeat (hb : Repeats N T B) (A : Interaction S) (hA : A.Regular) (m : ℕ)
    {t : ℝ} (ht : |t| ≤ 1) (x : Source N T k → ℝ) :
    quad (hessian (freeEnergy A m t B) 0) (repeatFine N T k L x) =
      (L:ℝ)^3 * quad (hessian (freeEnergy A m t B) 0) x := by
  rw [← quad_linear _ (repeatFine N T k L)
    (freeEnergy_smooth A hA m 2 ht B (by norm_num)),free_repeat hb]
  exact quad_const_smul _ (freeEnergy_smooth A hA m 2 ht B (by norm_num)) x

theorem linear_repeat (hb : Repeats N T B) (hd : DifferentiableAt ℝ (hard N T k B) 0)
    (he : DifferentiableAt ℝ (hard (N*L) (T*L) k B) 0) (x : Source N T k → ℝ) :
    baseMatrix (N*L) (T*L) k B *ᵥ repeatFine N T k L x =
      repeatCoarse N T L (baseMatrix N T k B *ᵥ x) := by
  let F := repeatFine N T k L
  let G := repeatCoarse N T L
  have hf : hard (N*L) (T*L) k B ∘ F = G ∘ hard N T k B := funext (hard_repeat hb)
  have hl : DifferentiableAt ℝ (hard (N*L) (T*L) k B) (F 0) := by rwa [map_zero]
  have hh := congrArg (fun H => fderiv ℝ H 0 x) hf
  simp only [fderiv_comp _ hl F.differentiableAt,fderiv_comp _ G.differentiableAt hd,
    ContinuousLinearMap.fderiv,map_zero,ContinuousLinearMap.comp_apply] at hh
  rw [baseMatrix,hardMatrix,jacobian_apply,baseMatrix,hardMatrix,jacobian_apply]
  exact hh

theorem penalty_repeat (hb : Repeats N T B) (hd : DifferentiableAt ℝ (hard N T k B) 0)
    (he : DifferentiableAt ℝ (hard (N*L) (T*L) k B) 0) (A : Interaction S) (hA : A.Regular)
    (m : ℕ) (w : ℝ) (x : Source N T k → ℝ) :
    quad (penalty (N*L) (T*L) k A m B w) (repeatFine N T k L x) =
      (L:ℝ)^3 * quad (penalty N T k A m B w) x := by
  rw [penalty,penalty,penalized_quad,penalized_quad,linear_repeat hb hd he,coarse_mass_repeat,
    quad_repeat hb A hA m (by simp)]
  ring

end KS.Flat
