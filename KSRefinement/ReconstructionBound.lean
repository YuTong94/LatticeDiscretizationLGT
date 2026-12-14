import KSRefinement.PlaneHolder

/-!
# Pointwise interpolation and first-difference bounds on the strip
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric Cover

variable {N : ℕ} {θ : Momentum} {z : Point} {c D : ℝ} {x y : Site}

theorem reconstruct_sum_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (i : Dir) (v : Vector)
    {a : Alias N → ℂ} (hd : 0 ≤ D) (ha : ∀ m, ‖a m‖ ≤ D * √(bump θ m) * bump θ m) :
    ‖∑ m, a m * lift N c z v (m,i)‖ ≤ D * (momentCost c * ‖v‖) := by
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (summation hc hN hθ h v) hd))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [norm_mul,← mul_assoc _ _ (‖_‖),← mul_assoc,← mul_assoc]
  exact mul_le_mul (ha m) (entry _ _ _) (norm_nonneg _) ((norm_nonneg _).trans (ha m))

theorem reconstruct_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (hx : ∀ i, (x i).natAbs ≤ N) (i : Dir) (v : Vector) :
    ‖reconstruct N c x i v z‖ ≤ 27 * (momentCost c * ‖v‖) := by
  unfold reconstruct
  apply reconstruct_sum_bound hc hN hθ h i v (by norm_num)
  intro m
  rw [mul_assoc]
  exact (plane_bound hN (unit_ball h) m hx).trans
    (le_mul_of_one_le_right (by norm_num)
      (one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr (bump_one _ _)) (bump_one _ _)))

theorem slope_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (hx : ∀ i, (x i).natAbs ≤ N)
    (i j : Dir) (v : Vector) : ‖slope N c x i j v z‖ ≤ 54 * (momentCost c * ‖v‖) := by
  rw [slope_sum]
  apply reconstruct_sum_bound hc hN hθ h i v (by norm_num)
  intro m
  rw [norm_mul]
  have hu := unit_ball h
  have hh := mul_le_mul (plane_bound hN hu m hx) (diff_bound hN hu false m j)
    (norm_nonneg _) (by norm_num)
  rw [← mul_assoc,show (27:ℝ)*2 = 54 by norm_num] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (one_le_sqrt.mpr (bump_one _ _))) (bump_pos _ _).le)

theorem holder_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (hx : ∀ i, (x i).natAbs ≤ N)
    (hy : Cover.size y ≤ N) (i j : Dir) (v : Vector) :
    ‖slope N c (x+y) i j v z - slope N c x i j v z‖ ≤
      2592 * √(distance N y) * (momentCost c * ‖v‖) := by
  rw [slope_sum,slope_sum,← sum_sub_distrib]
  simp only [← sub_mul]
  apply reconstruct_sum_bound hc hN hθ h i v (by positivity)
  intro m
  rw [norm_mul]
  have hu := unit_ball h
  exact (mul_le_mul (plane_holder hN hu m hx hy) (diff_bound hN hu false m j)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

end KS.Strip
