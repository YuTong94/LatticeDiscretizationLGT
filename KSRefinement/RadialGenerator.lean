import KSRefinement.RadialPolynomial
import KSRefinement.PlaquetteCost

/-!
# Exact single-link energy of powers of an affine trace
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Single
open Energy Wilson Function

theorem component_casimir (G : ℝ) (f : SU2 → ℂ) (u : SU2) :
    component G f u =
      ((G/2:ℝ):ℂ) * casimir distinguished (f ∘ pick) (both u 1) := by
  simp only [casimir,pick_D,comp_apply,pick_both,component]

theorem radial_first (G a b : ℝ) (u : SU2) :
    component G (radial a b 1) u = ((G/2*(3/4*b*normalizedTrace u):ℝ):ℂ) := by
  rw [component_casimir,radial,pow_one,Complex.ofReal_mul]
  exact congrArg (((G/2:ℝ):ℂ) * ·) (affine_C a b distinguished (both u 1))

theorem radial_energy (G a b : ℝ) (n : ℕ) (u : SU2) :
    component G (radial a b (n+2)) u =
      ((G/2 * ((n+2:ℝ)*(a + b*normalizedTrace u)^n *
        ((a + b*normalizedTrace u)*(3/4*b*normalizedTrace u) -
          (n+1:ℝ)*(b^2/4*(1-normalizedTrace u^2)))):ℝ):ℂ) := by
  have hf : ⇑(radial a b (n+2)) ∘ pick =
      (fun U : Config 1 => affine a b (U distinguished.1 distinguished.2))^(n+2) := by
    funext U
    rw [radial,comp_apply,ContinuousMap.pow_apply,Pi.pow_apply]
    rfl
  have hp : both u 1 distinguished.1 distinguished.2 = u := rfl
  rw [component_casimir,hf,casimir_pow distinguished (affine_mem a b _) n,affine_C,affine_pair,
    hp,affine_eval]
  push_cast
  rfl

def distancePower := radial 1 (-1)
def peak := radial (1/2) (1/2)
def base (u : SU2) := (1+normalizedTrace u)/2

theorem base_nonneg (u : SU2) : 0 ≤ base u := by
  unfold base
  linarith [(abs_le.mp (abs_normalizedTrace_le_one u)).1]

theorem base_le (u : SU2) : base u ≤ 1 := by
  unfold base
  linarith [(abs_le.mp (abs_normalizedTrace_le_one u)).2]

theorem distancePower_eval (n : ℕ) (u : SU2) :
    distancePower n u = ((Axial.cost u ^ n : ℝ):ℂ) := by
  simp [distancePower,radial_eval,Axial.cost,sub_eq_add_neg]

theorem peak_eval (n : ℕ) (u : SU2) :
    peak n u = ((base u ^ n : ℝ):ℂ) := by
  rw [peak,radial_eval,base,show (1:ℝ)/2+1/2*normalizedTrace u = (1+normalizedTrace u)/2 by ring]

end KS.Hamiltonian.Poly.Single
