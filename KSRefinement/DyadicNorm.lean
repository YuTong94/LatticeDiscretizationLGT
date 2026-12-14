import KSRefinement.DyadicTransfer

/-!
# Uniform summation of dyadic errors over all aliases

A group of eight frequencies is measured by the second order norm on
the finer grid. The multiplier carries the coarse tent. The squared
sum of these majorants has no dependence on the number of groups.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real
open scoped InnerProductSpace

variable {N : ℕ} {θ : Momentum}

def term (θ : Momentum) (Y : Links (2*N)) (m : Alias N) (l : Alias 2) :=
  bump θ (join m l) ^ 2 * ‖mode (join m l) Y‖

def groupSize (θ : Momentum) (Y : Links (2*N)) (m : Alias N) :=
  ∑ l, term θ Y m l

def load (θ : Momentum) (w : Vector) (m : Alias N) :=
  Tent.vertex N (Tent.shifted θ m) * ‖w‖

def total (θ : Momentum) (Y : Links (2*N)) (w : Vector) (m : Alias N) :=
  groupSize θ Y m + load θ w m

theorem term_nonneg (θ : Momentum) (Y : Links (2*N)) (m : Alias N) (l : Alias 2) :
    0 ≤ term θ Y m l := mul_nonneg (sq_nonneg _) (norm_nonneg _)

theorem group_nonneg (θ : Momentum) (Y : Links (2*N)) (m : Alias N) :
    0 ≤ groupSize θ Y m := sum_nonneg fun _ _ => term_nonneg _ _ _ _

theorem load_nonneg (θ : Momentum) (w : Vector) (m : Alias N) :
    0 ≤ load θ w m := mul_nonneg (Tent.vertex_nonneg _ _) (norm_nonneg _)

theorem total_nonneg (θ : Momentum) (Y : Links (2*N)) (w : Vector) (m : Alias N) :
    0 ≤ total θ Y w m := add_nonneg (group_nonneg _ _ _) (load_nonneg _ _ _)

theorem sum_eight (f : Alias 2 → ℝ) :
    (∑ i, f i)^2 ≤ 8 * ∑ i, f i^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Alias 2 => (1:ℝ)) f
  simpa [Alias,Dir,Fintype.card_fun] using hh

theorem sum_groups (θ : Momentum) (Y : Links (2*N)) :
    ∑ m, groupSize θ Y m ^ 2 ≤ 8 * (4 * H2 θ Y)^2 := by
  refine (sum_le_sum fun m _ => sum_eight (term θ Y m)).trans ?_
  rw [← mul_sum]
  have hh := Strip.sum_bump θ Y
  rw [sum_join] at hh
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem sum_total (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (Y : Links (2*N)) (w : Vector) :
    ∑ m, total θ Y w m ^ 2 ≤ (16 * (H2 θ Y + ‖w‖))^2 := by
  have hs : ∑ m : Alias N, load θ w m^2 ≤ ‖w‖^2 := by
    simp only [load,mul_pow,← sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (Tent.vertex_gram hN hθ).2
  have he (m : Alias N) : total θ Y w m^2 ≤ 2 * (groupSize θ Y m ^ 2 + load θ w m ^ 2) := by
    rw [total]
    linarith only [sq_nonneg (groupSize θ Y m - load θ w m)]
  refine (sum_le_sum fun m _ => he m).trans ?_
  rw [← mul_sum,sum_add_distrib]
  linarith only [sum_groups θ Y,hs,mul_nonneg (H2_nonneg θ Y) (norm_nonneg w),sq_nonneg ‖w‖]

theorem H1_modes (θ : Momentum) (D : Links N) :
    H1 θ D ^ 2 = ∑ m, (1 + lambda θ m) * ‖mode m D‖^2 := by
  simp only [H1_sq,energy_mode,sq_mode_sum,add_mul,one_mul,sum_add_distrib]

theorem H1_bump (θ : Momentum) (D : Links N) :
    H1 θ D ^ 2 ≤ ∑ m, (bump θ m * ‖mode m D‖)^2 := by
  rw [H1_modes]
  apply sum_le_sum
  intro m _
  rw [mul_pow,bump]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [sqrt_nonneg (lambda θ m),sq_sqrt (lambda_nonneg θ m)]

theorem sum_first (θ : Momentum) (D : Links N) :
    ∑ m, (bump θ m * ‖mode m D‖)^2 ≤ (2 * H1 θ D)^2 := by
  rw [mul_pow,H1_modes,mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((bump_sq _ _).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (add_nonneg zero_le_one (lambda_nonneg _ _))))
    (sq_nonneg _)

theorem sum_pair (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (Y : Links (2*N)) (w : Vector) (D : Links N) :
    ∑ m, (bump θ m * ‖mode m D‖) * total θ Y w m ≤
      (2 * H1 θ D) * (16 * (H2 θ Y + ‖w‖)) := by
  have := H2_nonneg θ Y
  have : 0 ≤ H1 θ D := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (sum_first θ D)
    (sum_total hN hθ Y w) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end KS.Dyadic
