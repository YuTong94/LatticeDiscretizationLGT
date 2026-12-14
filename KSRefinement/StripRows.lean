import KSRefinement.StripNorm

/-!
# Uniform estimates on the averaging and gauge blocks
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric

def avgCost := 9*tentCost*mass
def columnCost := 6*tentCost*mass
def rowCost := inverseCost * columnCost

theorem avgCost_pos : 0 < avgCost :=
  mul_pos (mul_pos (by norm_num) tentCost_pos) mass_pos
theorem columnCost_pos : 0 < columnCost :=
  mul_pos (mul_pos (by norm_num) tentCost_pos) mass_pos
theorem rowCost_pos : 0 < rowCost := mul_pos inverseCost_pos columnCost_pos

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

theorem average_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) 1)
    (x : Links N) : ‖average N z x‖ ≤ avgCost * ‖x‖ := by
  have ht := tentCost_pos
  rw [show avgCost * ‖x‖ = 3 * (3*tentCost * (mass*‖x‖)) by unfold avgCost; ring]
  apply vector_bound
  intro i
  rw [average_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_major hN hθ x) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul ((link_bound hN h false m i).trans
    (mul_le_mul_of_nonneg_left (major_le _ _) (by positivity)))
    (entry _ _ _) (norm_nonneg _) (mul_nonneg (by positivity) (major_pos _ _).le)

theorem inject_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) 1)
    (v : Vector) : ‖inject N z v‖ ≤ avgCost * ‖v‖ := by
  have ht := tentCost_pos
  rw [avgCost,mul_right_comm]
  exact majorize hN hθ (by positivity) (inject_mode hN h _)

theorem column_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) 1)
    (t : ℂ) : ‖column N z t‖ ≤ columnCost * ‖t‖ := by
  have ht := tentCost_pos
  rw [columnCost,mul_right_comm]
  exact majorize hN hθ (by positivity) (column_mode hN h _)

theorem row_bound (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) gramRadius)
    (x : Links N) : ‖row N z x‖ ≤ rowCost * ‖x‖ := by
  have ht := tentCost_pos
  rw [row_apply,norm_mul,rowCost,mul_assoc]
  apply mul_le_mul (inverse_bound hN hθ h) _ (norm_nonneg _) inverseCost_pos.le
  rw [columnCost,mul_assoc]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_major hN hθ x) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [norm_mul]
  have hv := vertex_bound hN (Disk.enlarge h) m
  exact (mul_le_mul hv (flux_bound hN (Disk.enlarge h) x m)
    (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq (by unfold major; ring)

end KS.Strip
