import KSRefinement.DyadicHessian

/-!
# The weak defect in the two-to-one transfer

A vertex-weighted sum of the fine Euler equations preserves the
right-hand side to first order. This is also the factor that pays for
the extra fine derivative in the Hessian error.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ} {c : ℝ} {θ : Momentum} {Y : Links (2*N)} {w : Vector}

theorem hessian_residual (hc : 0 < c) (hN : 0 < N) (θ : Momentum)
    (Y : Links (2*N)) (m : Alias N) (i : Dir) :
    N * ‖Slab.hessian N c θ (projected θ Y) (m,i) - ∑ l : Alias 2,
      (vertex θ m l:ℂ) * Slab.hessian (2*N) c θ Y (join m l,i)‖ ≤
    6 * discrepancy c * bump θ m * groupSize θ Y m := by
  simp only [hessian_apply,projected_apply,mul_sum,mul_sub,← sum_sub_distrib]
  rw [sum_comm,← sum_sub_distrib,groupSize,mul_sum]
  apply sum_error
  intro l
  rw [← sum_sub_distrib,show 6 * discrepancy c * bump θ m * term θ Y m l =
    3 * (2 * (discrepancy c * bump θ m * term θ Y m l)) by ring]
  apply triple_error
  intro j
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg N)).trans ?_
  rw [mul_add,two_mul (discrepancy c * bump θ m * term θ Y m l)]
  exact add_le_add (symbol_residual _ _ _ hc hN _ _ _ _ _)
    (symbol_residual _ _ _ hc hN _ _ _ _ _)

theorem multiplier_term (hN : 0 < N) (θ : Momentum) (w : Vector)
    (m : Alias N) (l : Alias 2) (i : Dir) :
    N * ‖(vertex θ m l:ℂ) *
      (Lstar N θ w (m,i) - Lstar (2*N) θ w (join m l,i))‖ ≤ 7 * bump θ m * load θ w m := by
  have hw : ‖Lstar N θ w (m,i)‖ ≤ load θ w m := by
    rw [Lstar_apply,norm_mul,Complex.norm_conj]
    exact mul_le_mul (Tent.link_le hN _ _) (Strip.component _ _) (norm_nonneg _)
      (Tent.vertex_nonneg _ _)
  have he : Lstar (2*N) θ w (join m l,i) = conj (link θ m l i) * Lstar N θ w (m,i) := by
    rw [Lstar_apply,Lstar_apply,link_join (by decide) hN,map_mul,mul_assoc]
    rfl
  rw [he,← one_sub_mul,norm_mul,Complex.norm_of_nonneg (vertex_nonneg _ _ _),norm_mul,
    norm_sub_rev,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,
    mul_left_comm,← mul_assoc (N:ℝ)]
  have hv := vertex_nonneg θ m l
  have hb := bump_pos θ (join m l)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (link_error θ m l hN i) hw
    (norm_nonneg _) (by positivity)) hv).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (fine_le θ m l hN) (show (0:ℝ) ≤ 7 by norm_num)) (load_nonneg θ w m))
  exact le_of_eq (by ring)

theorem multiplier_residual (hN : 0 < N) (θ : Momentum) (w : Vector) (m : Alias N) (i : Dir) :
    N * ‖Lstar N θ w (m,i) - ∑ l : Alias 2,
      (vertex θ m l:ℂ) * Lstar (2*N) θ w (join m l,i)‖ ≤
    56 * bump θ m * load θ w m := by
  have he : ∑ l : Alias 2, (vertex θ m l:ℂ) * Lstar N θ w (m,i) = Lstar N θ w (m,i) := by
    rw [← sum_mul,← Complex.ofReal_sum,vertex_sum,Complex.ofReal_one,one_mul]
  rw [← he,← sum_sub_distrib]
  simp only [← mul_sub]
  refine (sum_error _ (fun _ => 7 * bump θ m * load θ w m)
    (fun l => multiplier_term hN θ w m l i)).trans_eq ?_
  norm_num [Alias,Dir,Fintype.card_fun]
  ring

def defect (c : ℝ) := 6 * discrepancy c + 56

theorem defect_pos (hc : 0 < c) : 0 < defect c := by
  have := discrepancy_pos hc
  unfold defect
  positivity

theorem residual_entry (hc : 0 < c) (hN : 0 < N)
    (he : Slab.hessian (2*N) c θ Y + Lstar (2*N) θ w = 0) (m : Alias N) (i : Dir) :
    N * ‖(Slab.hessian N c θ (projected θ Y) + Lstar N θ w) (m,i)‖ ≤
      defect c * bump θ m * total θ Y w m := by
  have hz : (∑ l : Alias 2, (vertex θ m l:ℂ) * Slab.hessian (2*N) c θ Y (join m l,i)) +
      ∑ l : Alias 2, (vertex θ m l:ℂ) * Lstar (2*N) θ w (join m l,i) = 0 := by
    rw [← sum_add_distrib]
    simp only [← mul_add,← PiLp.add_apply,he,PiLp.zero_apply,mul_zero,sum_const_zero]
  rw [PiLp.add_apply,← sub_zero (Slab.hessian N _ _ _ _ + _),← hz,add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg N)).trans ?_
  rw [mul_add]
  refine (add_le_add (hessian_residual hc hN θ Y m i) (multiplier_residual hN θ w m i)).trans ?_
  have hb := (bump_pos θ m).le
  have hd := (discrepancy_pos hc).le
  rw [total,mul_add,defect]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hb) (group_nonneg _ _ _))
    (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hb) (load_nonneg _ _ _))

theorem residual_pair (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (he : Slab.hessian (2*N) c θ Y + Lstar (2*N) θ w = 0) (D : Links N) :
    N * ‖⟪D,Slab.hessian N c θ (projected θ Y) + Lstar N θ w⟫_ℂ‖ ≤
      96 * defect c * H1 θ D * (H2 θ Y + ‖w‖) := by
  let Z := Slab.hessian N c θ (projected θ Y) + Lstar N θ w
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hv (m : Alias N) : N * ‖mode m Z‖ ≤ 3 * (defect c * bump θ m * total θ Y w m) := by
    rw [mul_comm,← le_div_iff₀ hn,mul_div_assoc]
    apply Strip.vector_bound
    intro i
    rw [le_div_iff₀ hn,mul_comm]
    exact residual_entry hc hN he m i
  rw [mode_pair]
  refine (sum_error _ (fun m => 3 * defect c * ((bump θ m * ‖mode m D‖) * total θ Y w m))
    ?_).trans ?_
  · intro m
    refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hn.le).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hv m) (norm_nonneg _)).trans_eq (by ring)
  have := defect_pos hc
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_pair hN hθ Y w D) (by positivity)).trans_eq (by ring)

end KS.Dyadic
