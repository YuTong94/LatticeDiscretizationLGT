import KSRefinement.SlabHessian
import KSRefinement.SlabPlane

/-!
# Identification with the sum of endpoint energies

The curl matrix acts on both orders of every face and includes the
factor 1/√2. At mesh 1/N there is one factor N per physical derivative.
-/

noncomputable section
namespace KS.Slab
open Real Finset Fiber
open scoped InnerProductSpace

variable {N : ℕ} {c : ℝ} (θ : Momentum)

def raw (θ : Momentum) (m : Alias N) (i : Dir) := phaseAt θ m i - 1

def circulation (θ : Momentum) (x : Links N) (m : Alias N) (i j : Dir) :=
  raw θ m i * x (m,j) - raw θ m j * x (m,i)

def action (c : ℝ) (θ : Momentum) (m : Alias N) (x : Links N) :=
  pairEnergy c (raw θ m 1) (raw θ m 2) (x (m,1)) (x (m,2))
    (phaseAt θ m 0 * x (m,1) - raw θ m 1 * x (m,0))
    (phaseAt θ m 0 * x (m,2) - raw θ m 2 * x (m,0))

theorem action_eq (hc : 0 < c) (m : Alias N) (x : Links N) :
    2 * action c θ m x =
      1/c * (‖circulation θ x m 0 1‖^2 + ‖circulation θ x m 0 2‖^2) +
        magnetic c (spatial θ m) (temporal θ m) * ‖circulation θ x m 1 2‖^2 :=
  pulled hc (phaseAt_norm θ m 0) _ _ _ _ _

theorem scaled (x : Links N) (m : Alias N) (i j : Dir) :
    ‖curl N θ x (m,i,j)‖^2 = (N:ℝ)^2 * ‖circulation θ x m i j‖^2 / 2 := by
  change ‖((N:ℂ) * raw θ m i * x (m,j) - (N:ℂ) * raw θ m j * x (m,i)) / (√2:ℝ)‖^2 = _
  rw [mul_assoc,mul_assoc,← mul_sub,norm_div,norm_mul,div_pow,mul_pow,
    Complex.norm_natCast,Complex.norm_of_nonneg (sqrt_nonneg _),sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rfl

theorem reverse_norm (x : Links N) (m : Alias N) (i j : Dir) :
    ‖circulation θ x m i j‖ = ‖circulation θ x m j i‖ := norm_sub_rev _ _

@[simp] theorem same (x : Links N) (m : Alias N) (i : Dir) :
    circulation θ x m i i = 0 := sub_self _

theorem mode_eq (hc : 0 < c) (m : Alias N) (x : Links N) :
    (∑ ij : Dir × Dir, faceWeight c θ (m,ij) * ‖curl N θ x (m,ij)‖^2) =
      (N:ℝ)^2 * (2 * action c θ m x) := by
  rw [action_eq θ hc,Fintype.sum_prod_type]
  simp only [Dir,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,scaled]
  norm_num [faceWeight,show (2:Fin 3) ≠ 0 by decide]
  rw [reverse_norm θ x m 1 0,reverse_norm θ x m 2 0,reverse_norm θ x m 2 1]
  ring

/-- The Hessian convention gives twice the quadratic energy. -/
theorem hessian_action (hc : 0 < c) (x : Links N) :
    (⟪x,hessian N c θ x⟫_ℂ).re = 2 * (N:ℝ)^2 * ∑ m, action c θ m x := by
  rw [hessian,weighted_value,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun m _ => (mode_eq θ hc m x).trans (by ring)

end KS.Slab
