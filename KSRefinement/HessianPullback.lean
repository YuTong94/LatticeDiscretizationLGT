import KSRefinement.ClassicalHessian

/-!
# Differentiation of the constrained energy

The pullback at a general point includes a contraction of the
unconstrained gradient with the second derivative of the solution.
-/
noncomputable section
namespace KS.Flat
open Finset Filter Topology Decay
open scoped Matrix

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem twice {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  (h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl

theorem d2_comp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hd := hg.differentiableAt (by norm_num)
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hd.continuousAt.eventually (hf.eventually (by norm_num)),
      hg.eventually (by norm_num)] with y hy hy'
    exact fderiv_comp y (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  have hfg := (twice hf).comp x hd
  rw [fderiv_clm_comp hfg (twice hg), fderiv_comp x (twice hf) hd]
  exact add_comm _ _

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem hessian_add {f g : (I → ℝ) → ℝ} {x : I → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    hessian (fun y => f y + g y) x = hessian f x + hessian g x := by
  have he : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hy hy'
    exact fderiv_add (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  ext i j
  rw [hessian,he.fderiv_eq,fderiv_add (twice hf) (twice hg)]
  rfl

theorem expand_units (v : I → ℝ) : ∑ i, v i • unit i = v := by
  ext j
  simp [unit,Pi.single_apply]

theorem hessian_mul (f : (I → ℝ) → ℝ) (x : I → ℝ) (D : Matrix I J ℝ) (i j : J) :
    (Dᵀ * hessian f x * D) i j = fderiv ℝ (fderiv ℝ f) x (D *ᵥ unit i) (D *ᵥ unit j) := by
  have hb (i : J) : D *ᵥ unit i = ∑ l, D l i • unit l := by
    rw [expand_units]
    simp [unit,Matrix.mulVec_single]
    rfl
  rw [hb i,hb j,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,hessian,map_sum,map_smul,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem hessian_comp {f : (I → ℝ) → ℝ} {g : (J → ℝ) → I → ℝ} {x : J → ℝ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    let D := jacobian g x
    hessian (f ∘ g) x = Dᵀ * hessian f (g x) * D +
      Matrix.of (fun i j => fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x (unit i) (unit j))) := by
  dsimp only
  ext i j
  rw [hessian,d2_comp hf hg,Matrix.add_apply,hessian_mul,jacobian_apply,jacobian_apply]
  rfl

end KS.Flat
