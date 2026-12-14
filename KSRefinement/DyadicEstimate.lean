import KSRefinement.DyadicResidual

/-!
# The comparison of constrained slab minimizers (G6)

Test the equation with the difference between the averaged finer
minimizer and the coarser minimizer. Its coarse constraint is exactly
zero. At the end, replace averaging with pointwise restriction.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real
open scoped InnerProductSpace

variable {N : ℕ} {c : ℝ} {θ : Momentum} {Y : Links (2*N)} {w B : Vector}

def rescale (θ : Momentum) (x : Links N) : Links N :=
  eu fun e => (√(1 + lambda θ e.1):ℝ) * x e

theorem rescale_norm (θ : Momentum) (x : Links N) : ‖rescale θ x‖ = H1 θ x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ H1 θ x from sqrt_nonneg _)).mp
  rw [sq_mode_sum,H1_modes]
  apply sum_congr rfl
  intro m _
  rw [norm_sq,norm_sq,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [mode_apply,rescale,eu_apply,norm_mul,mul_pow,Complex.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (add_nonneg zero_le_one (lambda_nonneg _ _))]

theorem H1_triangle (θ : Momentum) (x y : Links N) :
    H1 θ (x-y) ≤ H1 θ x + H1 θ y := by
  have he : rescale θ (x-y) = rescale θ x - rescale θ y := by
    apply PiLp.ext
    intro
    simp [rescale,mul_sub]
  rw [← rescale_norm,he,← rescale_norm,← rescale_norm]
  exact norm_sub_le _ _

theorem gauge_pair (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (hd : P (2*N) θ (divergence (2*N) θ Y) = 0) (D : Links N) :
    N * ‖⟪D,grad N θ (P N θ (divergence N θ (projected θ Y)))⟫_ℂ‖ ≤
      288 * H1 θ D * (H2 θ Y + ‖w‖) := by
  rw [norm_inner_symm,angular]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc]
  have := H2_nonneg θ Y
  exact (mul_le_mul ((div_residual hN hθ hd).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (norm_nonneg w)) (by norm_num))) (divergence_H1 θ D)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem error_pair (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (he : Slab.hessian (2*N) c θ Y + Lstar (2*N) θ w = 0)
    (hd : P (2*N) θ (divergence (2*N) θ Y) = 0)
    {D : Links N} (hl : L N θ D = 0) (B : Vector) :
    N * (⟪D,fixed θ (Slab.hessian N c θ) (projected θ Y - Slab.lift hc hN hθ B)⟫_ℂ).re ≤
      (96 * defect c + 288) * H1 θ D * (H2 θ Y + ‖w‖) := by
  obtain ⟨hx,_,hp⟩ := Slab.constraints hc hN hθ B
  have hz : ⟪D,fixed θ (Slab.hessian N c θ) (Slab.lift hc hN hθ B)⟫_ℂ = 0 := by
    rw [fixed_apply,hp,map_zero,add_zero,eq_neg_of_add_eq_zero_left hx,inner_neg_right,
      ← link_adjoint,hl,inner_zero_left,neg_zero]
  have hu := residual_pair hc hN hθ he D
  rw [inner_add_right,← link_adjoint,hl,inner_zero_left,add_zero] at hu
  rw [map_sub,inner_sub_right,hz,sub_zero,fixed_apply,inner_add_right]
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_add_le _ _))
    (Nat.cast_nonneg N)).trans ?_
  rw [mul_add]
  exact (add_le_add hu (gauge_pair (w := w) hN hθ hd D)).trans_eq (by ring)

def stability (c : ℝ) := ellipticity / Slab.lower c * (96 * defect c + 288)
def cost (c : ℝ) := (stability c + 252) * regularity (Slab.lower c) (Slab.upper c)

theorem stability_pos (hc : 0 < c) : 0 < stability c := by
  have := ellipticity_pos
  have := Slab.lower_pos hc
  have := defect_pos hc
  unfold stability
  positivity

theorem cost_pos (hc : 0 < c) : 0 < cost c := by
  have := stability_pos hc
  have := Strip.regularity_pos hc
  unfold cost
  positivity

theorem projected_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (he : Slab.hessian (2*N) c θ Y + Lstar (2*N) θ w = 0) (hl : L (2*N) θ Y = B)
    (hd : P (2*N) θ (divergence (2*N) θ Y) = 0) :
    N * H1 θ (projected θ Y - Slab.lift hc hN hθ B) ≤ stability c * (H2 θ Y + ‖w‖) := by
  let D := projected θ Y - Slab.lift hc hN hθ B
  have hz : L N θ D = 0 := by
    unfold D
    rw [map_sub,L_projected θ hN,hl,(Slab.constraints hc hN hθ B).2.1,sub_self]
  have hu := (Slab.quadratic N hc θ).coercive hN hθ D
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hu
  have hb : 0 ≤ H1 θ D := sqrt_nonneg _
  have hs := stability_pos hc
  have ht := H2_nonneg θ Y
  change N * H1 θ D ≤ _
  obtain h|h := hb.eq_or_lt
  · rw [← h,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,← sq]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (error_pair hc hN hθ he hd hz B)
    (div_nonneg ellipticity_pos.le (Slab.lower_pos hc).le)).trans_eq (by rw [stability]; ring)

theorem G6 (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (B : Vector) :
    H1 θ (Slab.lift hc hN hθ B - restrict (Slab.lift hc (Nat.mul_pos (by decide : 0 < 2) hN) hθ B))
      ≤ cost c / N * ‖B‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  let Y := Slab.lift hc h2 hθ B
  let W := Slab.multiplier hc h2 hθ B
  let X := Slab.lift hc hN hθ B
  obtain ⟨he,hl,hd⟩ := Slab.constraints hc h2 hθ B
  have ht := H1_triangle θ (projected θ Y - restrict Y) (projected θ Y - X)
  rw [sub_sub_sub_cancel_left] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm]
  refine (mul_le_mul_of_nonneg_left ht hn.le).trans ?_
  rw [mul_add,cost,mul_assoc]
  have hs := stability_pos hc
  refine (add_le_add (restrict_bound hN θ Y) (projected_bound hc hN hθ he hl hd)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Slab.lift_bound hc h2 hθ B) (by positivity))
  change 252 * H2 θ Y + stability c * (H2 θ Y + ‖W‖) ≤
    (stability c + 252) * (H2 θ Y + ‖W‖)
  linarith only [norm_nonneg W]

end KS.Dyadic
