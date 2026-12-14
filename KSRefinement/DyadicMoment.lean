import KSRefinement.DyadicCount

/-!
# A fourth-root rate for the sum of the gradient errors
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real

variable {N : ℕ} {θ : Momentum} {c : ℝ}

theorem restrict_mode (Y : Links (2*N)) (m : Alias N) :
    mode m (restrict Y) = ∑ l : Alias 2, mode (join m l) Y := by
  apply PiLp.ext
  intro i
  simp only [mode_apply,restrict_apply,Strip.sum_apply]

theorem moment_restrict (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) :
    moment θ (restrict Y) ≤ moment θ Y := by
  unfold moment mass
  rw [sum_join (P := 2) (K := N)]
  apply sum_le_sum
  intro m _
  rw [restrict_mode]
  have hb := bump_pos θ m
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hb.le)
    (sqrt_nonneg _)).trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  have hh := coarse_le θ m l hN
  exact mul_le_mul (sqrt_le_sqrt hh) (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    (by positivity) (sqrt_nonneg _)

theorem moment_sub (θ : Momentum) (x y : Links N) :
    moment θ (x-y) ≤ moment θ x + moment θ y := by
  unfold moment mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m _
  rw [map_sub,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
    (bump_pos θ m).le) (sqrt_nonneg _)

theorem moment_lift (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (v : Vector) :
    moment θ (Slab.lift hc hN hθ v) ≤ Strip.momentCost c * ‖v‖ := by
  rw [← Strip.lift_real hc hN hθ]
  exact Strip.summation hc hN hθ (Metric.mem_ball_self (Strip.width_pos hc)) v

def pointCost (c : ℝ) := 16 * cost c + 4 * Strip.momentCost c

theorem pointCost_pos (hc : 0 < c) : 0 < pointCost c := by
  have := cost_pos hc
  have := Strip.momentCost_pos hc
  unfold pointCost
  positivity

theorem sum_difference (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (v : Vector) :
    let D := Slab.lift hc hN hθ v - restrict (Slab.lift hc (Nat.mul_pos (by decide : 0 < 2) hN) hθ v)
    quarter N * (∑ m, mass θ D m) ≤ (16 * cost c + 2 * Strip.momentCost c) * ‖v‖ := by
  let h2 := Nat.mul_pos (by decide : 0 < 2) hN
  let Y := Slab.lift hc h2 hθ v
  let X := Slab.lift hc hN hθ v
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := G6 hc hN hθ v
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm _ (N:ℝ)] at hh
  refine (interpolate hN hθ (X-restrict Y)).trans ?_
  have hu := (moment_sub θ X (restrict Y)).trans (add_le_add (moment_lift hc hN hθ v)
    ((moment_restrict hN θ Y).trans (moment_lift hc h2 hθ v)))
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 16)) hu).trans_eq
    (by ring)

theorem q_quarter (hN : 0 < N) (θ : Momentum) (m : Alias N) (l : Alias 2) (j : Dir) :
    quarter N * ‖q θ m j - q θ (join m l) j‖ ≤
      2 * (√(bump θ (join m l)) * bump θ (join m l)) := by
  have hb := bump_pos θ (join m l)
  have he : ‖q θ m j - q θ (join m l) j‖ ≤ 2 * bump θ (join m l) := by
    rw [two_mul (bump θ (join m l))]
    exact (norm_sub_le _ _).trans (add_le_add ((q_le θ m j).trans (coarse_le θ m l hN))
      (q_le _ _ _))
  have hn : quarter N ≤ √(N:ℝ) := by
    rw [← quarter_sq,sq]
    exact le_mul_of_one_le_right (quarter_pos hN).le (quarter_one hN)
  refine (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg N),sq ‖_‖,← mul_assoc]
  refine (mul_le_mul (q_error θ m l hN j) he (norm_nonneg _) (sq_nonneg _)).trans ?_
  rw [mul_pow,mul_pow,sq_sqrt hb.le]
  linarith only [pow_pos hb 3]

theorem q_sum (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) (i j : Dir) :
    quarter N * (∑ m : Alias N, ∑ l : Alias 2,
      ‖q θ m j - q θ (join m l) j‖ * ‖Y (join m l,i)‖) ≤ 2 * moment θ Y := by
  rw [moment,sum_join,mul_sum,mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro l _
  rw [← mul_assoc]
  have := bump_pos θ (join m l)
  exact (mul_le_mul (q_quarter hN θ m l j) (Strip.entry _ _ _) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [mass]; ring)

end KS.Dyadic
