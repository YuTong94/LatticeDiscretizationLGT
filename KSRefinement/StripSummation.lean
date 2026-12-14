import KSRefinement.StripMode

/-!
# Summing the first derivative with a half-order moment

This yields the Hölder exponent needed for the local quadratic-density
comparison, including the longitudinal part of the gauge.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def forcingCost := 6*tentCost*rowCost + 9*tentCost
def gain (c : ℝ) := max 128 (forcingCost / (Slab.lower c / 8))
def amplitude (c : ℝ) := gain c * (2 * realCost c)
def momentCost (c : ℝ) := amplitude c * aliasCost^3

theorem gain_pos (c : ℝ) : 0 < gain c := lt_of_lt_of_le (by norm_num) (le_max_left 128 _)
theorem amplitude_pos (hc : 0 < c) : 0 < amplitude c :=
  mul_pos (gain_pos c) (mul_pos zero_lt_two (realCost_pos hc))
theorem momentCost_pos (hc : 0 < c) : 0 < momentCost c :=
  mul_pos (amplitude_pos hc) (pow_pos aliasCost_pos _)

theorem forcing (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) (m : Alias N) :
    ‖mode m (elliptic N c z (lift N c z v))‖ ≤
      forcingCost * size θ (response N c z v) * major θ m := by
  let p := response N c z v
  have hx : ‖lift N c z v‖ ≤ size θ p := (le_H2 θ p.1).trans
    (le_add_of_nonneg_right (norm_nonneg _))
  have ht : ‖p.2‖ ≤ size θ p := le_add_of_nonneg_left (H2_nonneg _ _)
  have hr := (row_bound hN hθ (radius_gram (bigger (widen h))) (lift N c z v)).trans
    (mul_le_mul_of_nonneg_left hx rowCost_pos.le)
  have hu := unit_ball h
  have hp := tentCost_pos
  have hm := major_pos θ m
  rw [equation hc hN hθ h,map_sub,forcingCost,add_mul,add_mul]
  apply (norm_sub_le _ _).trans
  refine add_le_add ((column_mode hN hu _ m).trans ?_) ((inject_mode hN hu _ m).trans ?_)
  · rw [mul_assoc (6*tentCost) rowCost]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hm.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) hm.le

theorem mode_gain (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) (m : Alias N) :
    bump θ m * ‖mode m (lift N c z v)‖ ≤ gain c * size θ (response N c z v) * decay θ m := by
  have hd := decay_pos θ m
  have hs := size_nonneg θ (response N c z v)
  rcases le_total (lambda θ m) 1 with hl|hl
  · have hx := (mode_le m (lift N c z v)).trans ((le_H2 θ _).trans
      (show H2 θ (lift N c z v) ≤ size θ (response N c z v) from
        le_add_of_nonneg_right (norm_nonneg _)))
    rw [mul_right_comm (gain c)]
    exact mul_le_mul ((small_mode hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le))
      hx (norm_nonneg _) (mul_nonneg (gain_pos c).le hd.le)
  have ha : 0 < Slab.lower c / 8 := div_pos (Slab.lower_pos hc) (by norm_num)
  have hh := (mode_lower hc hN h (lift N c z v) hl).trans (forcing hc hN hθ h v m)
  have hg : forcingCost ≤ gain c * (Slab.lower c / 8) :=
    (div_le_iff₀ ha).mp (le_max_right _ _)
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg hs) (major_pos θ m).le)
  apply le_of_mul_le_mul_left _ (mul_pos ha (bump_pos θ m))
  unfold major at hh'
  linarith only [hh']

theorem pointwise (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) (m : Alias N) :
    bump θ m * ‖mode m (lift N c z v)‖ ≤ amplitude c * ‖v‖ * decay θ m := by
  rw [amplitude,mul_assoc (gain c)]
  exact (mode_gain hc hN hθ h v m).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (response_bound hc hN hθ h v) (gain_pos c).le) (decay_pos _ _).le)

theorem summation (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (v : Vector) :
    ∑ m, √(bump θ m) * (bump θ m * ‖mode m (lift N c z v)‖) ≤ momentCost c * ‖v‖ := by
  rw [momentCost,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_half hN hθ)
    (mul_nonneg (amplitude_pos hc).le (norm_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_left_comm (amplitude c * ‖v‖)]
  exact mul_le_mul_of_nonneg_left (pointwise hc hN hθ h v m) (sqrt_nonneg _)

end KS.Strip
