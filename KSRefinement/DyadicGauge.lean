import KSRefinement.DyadicNorm

/-!
# Gauge transfer and the error of pointwise restriction

The unweighted sum over the eight fine aliases sends a scalar adjoint
tent to the coarse adjoint tent, with no numerical factor.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real
open scoped ComplexConjugate InnerProductSpace

variable {N : ℕ} {θ : Momentum} {Y : Links (2*N)}

theorem gauge_sum (hN : 0 < N) (θ : Momentum) (t : ℂ) (m : Alias N) :
    ∑ l : Alias 2, Mstar (2*N) θ t (join m l) = Mstar N θ t m := by
  simp only [Mstar_apply,vertex_join (by decide : 0 < 2) hN,Complex.ofReal_mul,← sum_mul,
    ← Complex.ofReal_sum,Tent.vertex_alias_sum (by decide : 0 < 2),Complex.ofReal_one,one_mul]

theorem div_factor (hN : 0 < N) (θ : Momentum) (m : Alias N) (l : Alias 2) (i : Dir) :
    N * ‖conj (q θ m i) * link θ m l i - conj (q θ (join m l) i)‖ ≤
      8 * bump θ (join m l)^2 := by
  have ha := (Complex.norm_conj _).le.trans ((q_le θ m i).trans (coarse_le θ m l hN))
  have hd : N * ‖conj (q θ m i) - conj (q θ (join m l) i)‖ ≤ bump θ (join m l)^2 := by
    rw [← map_sub,Complex.norm_conj]
    exact q_error _ _ _ hN i
  simpa only [mul_one] using (product_error ha hd (link_error θ m l hN i)
    (norm_one (α := ℂ)).le).trans_eq (show _ = 8 * bump θ (join m l)^2 by ring)

theorem div_entry (hN : 0 < N) (Y : Links (2*N)) (θ : Momentum) (m : Alias N) :
    N * ‖divergence N θ (projected θ Y) m -
      ∑ l : Alias 2, divergence (2*N) θ Y (join m l)‖ ≤ 24 * groupSize θ Y m := by
  simp only [divergence_apply,projected_apply,mul_sum]
  rw [sum_comm,← sum_sub_distrib,groupSize,mul_sum]
  apply sum_error
  intro l
  rw [← sum_sub_distrib,show 24 * term θ Y m l = 3 * (8 * term θ Y m l) by ring]
  apply triple_error
  intro i
  rw [← mul_assoc,← sub_mul,norm_mul,← mul_assoc]
  exact (mul_le_mul (div_factor hN θ m l i) (Strip.entry Y _ _) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [term]; ring)

theorem div_residual (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (hd : P (2*N) θ (divergence (2*N) θ Y) = 0) :
    N * ‖P N θ (divergence N θ (projected θ Y))‖ ≤ 288 * H2 θ Y := by
  let t := coefficient (2*N) θ (divergence (2*N) θ Y)
  let D := divergence N θ (projected θ Y) - Mstar N θ t
  have he : divergence (2*N) θ Y = Mstar (2*N) θ t := sub_eq_zero.mp hd
  have hm : P N θ (Mstar N θ t) = 0 := by
    have hg := Complex.ofReal_ne_zero.mpr (gram_pos hN hθ).ne'
    rw [P_apply,coefficient_apply,gram_apply,inv_mul_cancel_left₀ hg,sub_self]
  have hp : P N θ D = P N θ (divergence N θ (projected θ Y)) := by
    unfold D
    rw [map_sub,hm,sub_zero]
  have hu (m : Alias N) : N * ‖D m‖ ≤ 24 * groupSize θ Y m := by
    have h := div_entry hN Y θ m
    simp only [he,gauge_sum hN] at h
    exact h
  rw [← hp]
  refine (mul_le_mul_of_nonneg_left (P_bound hN hθ D) (Nat.cast_nonneg _)).trans ?_
  have := H2_nonneg θ Y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq,mul_sum]
  refine (sum_le_sum (g := fun m => (24 * groupSize θ Y m)^2) (fun m _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hu m) 2)).trans ?_
  simp only [mul_pow,← mul_sum]
  linarith only [sum_groups θ Y,sq_nonneg (H2 θ Y)]

theorem restrict_entry (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) (m : Alias N) (i : Dir) :
    N * bump θ m * ‖(projected θ Y - restrict Y) (m,i)‖ ≤ 7 * groupSize θ Y m := by
  rw [PiLp.sub_apply,projected_apply,restrict_apply,← sum_sub_distrib,groupSize,mul_sum,
    mul_comm (N:ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (sum_error _ (fun l =>
    7 * bump θ (join m l) * ‖mode (join m l) Y‖) ?_) (bump_pos _ _).le).trans ?_
  swap
  · rw [mul_sum]
    apply sum_le_sum
    intro l _
    have := bump_pos θ (join m l)
    exact (mul_le_mul_of_nonneg_right (coarse_le θ m l hN) (by positivity)).trans_eq
      (by rw [term]; ring)
  intro l
  rw [← sub_one_mul,norm_mul,← mul_assoc]
  exact mul_le_mul (link_error θ m l hN i) (Strip.entry _ _ _) (norm_nonneg _)
    (mul_nonneg (by norm_num) (bump_pos _ _).le)

theorem restrict_bound (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) :
    N * H1 θ (projected θ Y - restrict Y) ≤ 252 * H2 θ Y := by
  let D := projected θ Y - restrict Y
  have hg (m : Alias N) : N * (bump θ m * ‖mode m D‖) ≤ 21 * groupSize θ Y m := by
    have hb := bump_pos θ m
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    rw [← mul_assoc,mul_comm,← le_div_iff₀ (by positivity),
      show 21 * groupSize θ Y m = 3 * (7 * groupSize θ Y m) by ring,mul_div_assoc]
    apply Strip.vector_bound
    intro i
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact restrict_entry hN θ Y m i
  have := H2_nonneg θ Y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (H1_bump θ D) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun m => (21 * groupSize θ Y m)^2) (fun m _ => by
    rw [← mul_pow]
    have := bump_pos θ m
    exact pow_le_pow_left₀ (by positivity) (hg m) 2)).trans ?_
  simp only [mul_pow,← mul_sum]
  linarith only [sum_groups θ Y,sq_nonneg (H2 θ Y)]

end KS.Dyadic
