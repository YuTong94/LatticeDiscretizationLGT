import KSRefinement.FrameRotation

/-!
# Rotating the linearized constraint and pulling back a scalar Hessian
-/
noncomputable section
namespace KS.Flat
open Axial Cube Grid Decay Cover Finset
open scoped Matrix Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem quad_hessian (f : (I → ℝ) → ℝ) (x v : I → ℝ) :
    quad (hessian f x) v = fderiv ℝ (fderiv ℝ f) x v v := by
  have he := congrArg (fun z => fderiv ℝ (fderiv ℝ f) x z z) (expand_units v)
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,mul_sum] at he
  rw [sum_comm] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [hessian]; ring

theorem quad_linear (f : (I → ℝ) → ℝ) (L : (J → ℝ) →L[ℝ] (I → ℝ))
    (hf : ContDiffAt ℝ 2 f 0) (x : J → ℝ) :
    quad (hessian (f ∘ L) 0) x = quad (hessian f 0) (L x) := by
  have ht : ContDiffAt ℝ 2 f (L 0) := (map_zero L).symm ▸ hf
  rw [quad_hessian,quad_hessian,d2_comp ht L.contDiff.contDiffAt]
  have hc : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  simp [hc]

variable {N T k : ℕ} [NeZero N] [NeZero T] {g : Frame} {B : Links}

theorem base_spin (hg : Period N T g)
    (hd : DifferentiableAt ℝ (hard N T k B) 0)
    (he : DifferentiableAt ℝ (hard N T k (Axial.gauge g B)) 0)
    (x : Source N T k → ℝ) :
    baseMatrix N T k (Axial.gauge g B) *ᵥ spin (fineFrame N T k g) x =
      spin (coarseFrame N T g) (baseMatrix N T k B *ᵥ x) := by
  let F := spin (fineFrame N T k g)
  let G := spin (coarseFrame N T g)
  have hf : hard N T k (Axial.gauge g B) ∘ F = G ∘ hard N T k B := funext (hard_spin hg B)
  have hl : DifferentiableAt ℝ (hard N T k (Axial.gauge g B)) (F 0) := by rwa [map_zero]
  have hh := congrArg (fun H => fderiv ℝ H 0 x) hf
  simp only [fderiv_comp _ hl F.differentiableAt,fderiv_comp _ G.differentiableAt hd,
    ContinuousLinearMap.fderiv,map_zero,ContinuousLinearMap.comp_apply] at hh
  rw [baseMatrix,hardMatrix,jacobian_apply,baseMatrix,hardMatrix,jacobian_apply]
  exact hh

omit [NeZero N] [NeZero T] in
theorem fine_period (hg : Period N T g) (k : ℕ) :
    Period (N*2^k) (T*2^k) (g ∘ cell (2^k)) :=
  fun _ _ hh => hg _ _ (Cube.split (by positivity : 0 < (2:ℕ)^k) hh).1

omit [NeZero N] [NeZero T] in
theorem pure_repeats (hg : Period N T g) : Repeats N T (Axial.gauge g 1) := by
  intro x y he i
  simp only [Axial.gauge,hg x y he,hg (step x i) (step y i) (by rw [project_step,he,project_step]),
    Pi.one_apply]

end KS.Flat
