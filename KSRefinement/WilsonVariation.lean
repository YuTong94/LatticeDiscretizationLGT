import KSRefinement.WilsonWeight

/-!
# Weak first-variation comparison (G5)

Apply the face-weight error to the curl of the background. One
derivative remains on the test field. The result uses the two actual
Hessians on a full alias fiber.
-/

noncomputable section
namespace KS.Fiber
open Finset Real
open scoped InnerProductSpace

variable {N : ℕ}

theorem curl_H1 (θ : Momentum) (x : Links N) : ‖curl N θ x‖ ≤ H1 θ x := by
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _ : 0 ≤ H1 θ x)).mp
  change _ ≤ H1 θ x ^ 2
  rw [H1_sq,← gradNorm_sq,hodge]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem divergence_H1 (θ : Momentum) (x : Links N) : ‖divergence N θ x‖ ≤ H1 θ x := by
  apply (sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _ : 0 ≤ H1 θ x)).mp
  change _ ≤ H1 θ x ^ 2
  rw [H1_sq,← gradNorm_sq,hodge]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))

theorem curl_mode (θ : Momentum) (x : Links N) (m : Alias N) :
    ∑ ij : Dir × Dir, ‖curl N θ x (m,ij)‖^2 ≤ lambda θ m * ‖mode m x‖^2 := by
  have h := Tent.hodge (q θ m) (fun i => x (m,i))
  rw [Fintype.sum_prod_type,norm_sq]
  change _ ≤ (∑ i, ‖q θ m i‖^2) * (∑ i, ‖x (m,i)‖^2)
  rw [h]
  simp only [curl_apply,norm_div,Complex.norm_of_nonneg (sqrt_nonneg _),div_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sum_div]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem second_curl (θ : Momentum) (x : Links N) :
    ∑ e : FaceIndex N, (√(lambda θ e.1) * ‖curl N θ x e‖)^2 ≤ second θ x ^ 2 := by
  rw [Fintype.sum_prod_type,second_sq]
  apply sum_le_sum
  intro m _
  simp only [mul_pow,sq_sqrt (lambda_nonneg _ _),← mul_sum]
  exact (mul_le_mul_of_nonneg_left (curl_mode θ x m) (lambda_nonneg θ m)).trans_eq
    (by ring)

theorem mode_pair (x y : Links N) :
    ⟪x,y⟫_ℂ = ∑ m, ⟪mode m x,mode m y⟫_ℂ := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type,mode_apply]

end KS.Fiber

namespace KS.Slab
open Fiber Real Finset
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ} {c : ℝ}

def wilsonHessian (N : ℕ) (c : ℝ) (θ : Momentum) :=
  weighted (N := N) θ (fun e => wilson c e.2.1 e.2.2)

def remainder (c : ℝ) (θ : Momentum) (x : Links N) : Faces N :=
  eu fun e => ((faceWeight c θ e - wilson c e.2.1 e.2.2:ℝ):ℂ) * curl N θ x e

theorem remainder_bound (hc : 0 < c) (θ : Momentum) (x : Links N) :
    N * ‖remainder c θ x‖ ≤ consistency c * second θ x := by
  have hw := consistency_pos hc
  have hs : 0 ≤ second θ x := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,norm_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (second_curl θ x) (sq_nonneg _))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  rintro ⟨m,i,j⟩ _
  rw [← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  simp only [remainder,eu_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_error hc θ m i j) (norm_nonneg _)

theorem variation_eq (c : ℝ) (θ : Momentum) (x v : Links N) :
    ⟪v,hessian N c θ x - wilsonHessian N c θ x⟫_ℂ = ⟪curl N θ v,remainder c θ x⟫_ℂ := by
  rw [inner_sub_right,hessian,wilsonHessian,weighted_pair,weighted_pair,← sum_sub_distrib,
    PiLp.inner_apply]
  apply sum_congr rfl
  intro e _
  rw [RCLike.inner_apply',remainder,eu_apply,Complex.ofReal_sub,sub_mul,mul_sub]

theorem G5 (hc : 0 < c) (hN : 0 < N) (θ : Momentum) (x v : Links N) :
    ‖⟪v,hessian N c θ x - wilsonHessian N c θ x⟫_ℂ‖ ≤
      consistency c / N * H2 θ x * H1 θ v := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : second θ x ≤ H2 θ x := le_add_of_nonneg_left (sqrt_nonneg _)
  have hu : ‖remainder c θ x‖ ≤ consistency c / N * H2 θ x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm]
    exact (remainder_bound hc θ x).trans (mul_le_mul_of_nonneg_left hs (consistency_pos hc).le)
  rw [variation_eq,mul_comm _ (H1 θ v)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (curl_H1 θ v) hu (norm_nonneg _) (sqrt_nonneg _))

end KS.Slab
