import KSRefinement.StripNorm

/-!
# The continued elliptic block as a map from H² to ℓ²

Two factors of the scaled first difference occur at each mode.
The constants only depend on the ratio of temporal and spatial scales.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

theorem sqrtTwo_div (x : ℂ) : ‖x / (√2:ℝ)‖ ≤ ‖x‖ := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr one_le_two)

theorem rotate_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (x : Links N) (m : Alias N) (i j : Dir) :
    ‖rotate (diff false z) x (m,i,j)‖ ≤ 4 * bump θ m * ‖mode m x‖ := by
  have hh (k l : Dir) : ‖diff false z m k * x (m,l)‖ ≤ 2 * bump θ m * ‖mode m x‖ := by
    rw [norm_mul]
    exact mul_le_mul (diff_bound hN h false m k) (entry _ _ _) (norm_nonneg _)
      (mul_nonneg zero_le_two (bump_pos _ _).le)
  rw [rotate_apply]
  exact (sqrtTwo_div _).trans ((norm_sub_le _ _).trans
    ((add_le_add (hh i j) (hh j i)).trans_eq (by ring)))

theorem elastic_entry (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (radius c))
    (x : Links N) (m : Alias N) (i : Dir) :
    ‖elastic N c z x (m,i)‖ ≤ (48 * weightCost c) * (bump θ m ^ 2 * ‖mode m x‖) := by
  let y := faceMap (weight c z) (rotate (diff false z) x)
  have hu := radius_one h
  have hw := weightCost_pos hc
  have hy (j k : Dir) : ‖y (m,j,k)‖ ≤ weightCost c * (4 * bump θ m * ‖mode m x‖) := by
    rw [show y (m,j,k) = _ from faceMap_apply _ _ _,norm_mul]
    exact mul_le_mul (weight_bound hc hN h _) (rotate_bound hN hu x m j k)
      (norm_nonneg _) hw.le
  change ‖reverse (diff true z) y (m,i)‖ ≤ _
  rw [reverse_apply,show (48 * weightCost c) * (bump θ m ^ 2 * ‖mode m x‖) =
    3 * (16 * weightCost c * (bump θ m ^ 2 * ‖mode m x‖)) by ring]
  apply triple
  intro j
  refine (sqrtTwo_div _).trans ?_
  rw [norm_mul]
  exact (mul_le_mul (diff_bound hN hu true m j)
    ((norm_sub_le _ _).trans (add_le_add (hy j i) (hy i j))) (norm_nonneg _)
    (mul_nonneg zero_le_two (bump_pos _ _).le)).trans_eq (by ring)

def modeCost (c : ℝ) := 3 * (48*weightCost c + 12)

theorem modeCost_pos (hc : 0 < c) : 0 < modeCost c := by
  have := weightCost_pos hc
  unfold modeCost
  positivity

theorem elliptic_mode (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (radius c))
    (x : Links N) (m : Alias N) :
    ‖mode m (elliptic N c z x)‖ ≤ modeCost c * (bump θ m ^ 2 * ‖mode m x‖) := by
  rw [modeCost,mul_assoc]
  apply vector_bound
  intro i
  rw [mode_apply,elliptic_apply,PiLp.add_apply,gradient_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,add_mul]
  apply add_le_add (elastic_entry hc hN h _ _ _)
  exact (mul_le_mul (diff_bound hN (radius_one h) _ _ _) (flux_bound hN (radius_one h) x m)
    (norm_nonneg _) (mul_nonneg zero_le_two (bump_pos _ _).le)).trans_eq (by ring)

theorem sum_bump (θ : Momentum) (x : Links N) :
    ∑ m, (bump θ m ^ 2 * ‖mode m x‖)^2 ≤ (4 * H2 θ x)^2 := by
  have he (m : Alias N) : (bump θ m ^ 2 * ‖mode m x‖)^2 ≤
      8 * (‖mode m x‖^2 + (lambda θ m * ‖mode m x‖)^2) := by
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (bump_sq θ m) (norm_nonneg _)) 2).trans ?_
    linarith only [sq_nonneg (‖mode m x‖ - lambda θ m * ‖mode m x‖)]
  refine (sum_le_sum (fun m _ => he m)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sq_mode_sum,← second_sq]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (le_H2 θ x) 2
  have h₂ := pow_le_pow_left₀ (show 0 ≤ second θ x from sqrt_nonneg _)
    (show second θ x ≤ H2 θ x from le_add_of_nonneg_left (sqrt_nonneg _)) 2
  linarith only [h₁,h₂]

theorem elliptic_bound (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (radius c))
    (x : Links N) : ‖elliptic N c z x‖ ≤ (4 * modeCost c) * H2 θ x := by
  have := modeCost_pos hc
  have := H2_nonneg θ x
  rw [mul_comm 4,mul_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_mode_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bump θ x) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (elliptic_mode hc hN h x m) 2

end KS.Strip
