import KSRefinement.FiberQuadratic

/-!
# A derivative moment of the tent and the correction to the full Laplacian
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent

variable {N : ℕ} (hN : 0 < N) {θ : Momentum} (hθ : ∀ i, |θ i| ≤ π)

include hN

theorem vertex_coordinate (ξ : Momentum) (i : Dir) :
    vertex N ξ ≤ ‖box N (ξ i)‖^2 := by
  rw [vertex,← mul_prod_erase _ _ (mem_univ i)]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ =>
    pow_le_one₀ (norm_nonneg _) (box_norm_le hN (ξ j))

theorem vertex_component (θ : Momentum) (m : Alias N) (i : Dir) :
    ‖q θ m i‖^2 * vertex N (shifted θ m) ≤ 4 := by
  refine (mul_le_mul_of_nonneg_left (vertex_coordinate hN _ i) (sq_nonneg _)).trans ?_
  rw [mul_comm,← mul_pow,← norm_mul,q,box_difference hN]
  have h := norm_sub_le (phase (shifted θ m i)) (1:ℂ)
  rw [phase_norm,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

theorem vertex_lap (θ : Momentum) (m : Alias N) :
    lambda θ m * vertex N (shifted θ m) ≤ 12 := by
  change (∑ i, ‖q θ m i‖^2) * vertex N (shifted θ m) ≤ _
  rw [sum_mul]
  exact (sum_le_sum (fun i _ => vertex_component hN θ m i)).trans_eq (by norm_num [Dir])

theorem derivative_moment (θ : Momentum) :
    ∑ m : Alias N, lambda θ m * vertex N (shifted θ m)^2 ≤ 12 := by
  have hh : (∑ m : Alias N, 12 * vertex N (shifted θ m)) = 12 := by
    rw [← mul_sum,vertex_alias_sum hN,mul_one]
  refine (sum_le_sum ?_).trans_eq hh
  intro m _
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (vertex_lap hN _ _) (vertex_nonneg _ _)

theorem grad_star (θ : Momentum) (z : ℂ) : ‖grad N θ (Mstar N θ z)‖ ≤ 4 * ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h : ‖grad N θ (Mstar N θ z)‖^2 =
      (∑ m : Alias N, lambda θ m * vertex N (shifted θ m)^2) * ‖z‖^2 := by
    rw [links_sq,sum_mul]
    apply sum_congr rfl
    intro m _
    simp only [grad_apply,Mstar_apply,norm_mul,Complex.norm_of_nonneg (vertex_nonneg _ _),
      mul_pow,sum_mul,lambda,lap,q,mul_assoc]
  rw [h,mul_pow]
  exact mul_le_mul_of_nonneg_right ((derivative_moment hN θ).trans (by norm_num)) (sq_nonneg _)

include hθ

theorem coefficient_bound (v : Scalar N) : ‖coefficient N θ v‖ ≤ 4096 * ‖v‖ := by
  have hg := gram_pos hN hθ
  have hh : (1/2:ℝ)^12 ≤ gram N θ :=
    (pow_le_pow_left₀ (by norm_num) half_chord 12).trans (vertex_gram hN hθ).1
  rw [coefficient_apply,norm_mul,norm_inv,Complex.norm_of_nonneg hg.le]
  exact mul_le_mul ((inv_le_iff_one_le_mul₀ hg).mpr (by linarith only [hh]))
    (contractM hN hθ v) (norm_nonneg _) (by norm_num)

theorem coefficient_div (x : Links N) :
    ‖coefficient N θ (divergence N θ x)‖ ≤ 4096 * gradNorm θ x := by
  refine (coefficient_bound hN hθ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ gradNorm θ x from sqrt_nonneg _)).mp
  rw [hodge]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem contractLstar (z : Vector) : ‖Lstar N θ z‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [links_sq,norm_sq,sum_comm]
  apply sum_le_sum
  intro i _
  simp only [Lstar_apply,norm_mul,Complex.norm_conj,mul_pow,← sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (link_gram hN hθ i).2

omit hN hθ in
theorem full_correction (θ : Momentum) (K : Links N →L[ℂ] Links N) (x : Links N) :
    full θ K x = fixed θ K x + grad N θ (Mstar N θ (coefficient N θ (divergence N θ x))) := by
  rw [full_apply,fixed_apply,P_apply,map_sub]
  abel

theorem full_bound (K : Links N →L[ℂ] Links N) (x : Links N) (z : Vector) :
    ‖full θ K x‖ ≤ ‖fixed θ K x + Lstar N θ z‖ + ‖z‖ + 16384 * gradNorm θ x := by
  rw [full_correction]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hh := norm_sub_le (fixed θ K x + Lstar N θ z) (Lstar N θ z)
    rw [add_sub_cancel_right] at hh
    exact hh.trans (add_le_add_right (contractLstar hN hθ _) _)
  exact (grad_star hN θ _).trans ((mul_le_mul_of_nonneg_left
    (coefficient_div hN hθ _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

end KS.Fiber
