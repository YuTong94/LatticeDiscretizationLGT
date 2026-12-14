import KSRefinement.ContinuedSystem

/-!
# Bounds for the alias sum and the three link components
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric

variable {N : ℕ} {θ : Momentum} {z : Point} {c D : ℝ}

theorem component (v : Vector) (i : Dir) : ‖v i‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  exact single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem entry (x : Links N) (m : Alias N) (i : Dir) : ‖x (m,i)‖ ≤ ‖mode m x‖ :=
  component (mode m x) i

theorem vector_bound {v : Vector} (hv : ∀ i, ‖v i‖ ≤ D) : ‖v‖ ≤ 3 * D := by
  have hd := (norm_nonneg _).trans (hv 0)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq]
  refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith only [sq_nonneg D]

theorem triple {f : Dir → ℂ} (hf : ∀ i, ‖f i‖ ≤ D) : ‖∑ i, f i‖ ≤ 3 * D := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hf i)).trans_eq ?_)
  simp [Dir]

def major (θ : Momentum) (m : Alias N) := bump θ m * decay θ m
def mass := √(aliasCost^3)

theorem major_pos (θ : Momentum) (m : Alias N) : 0 < major θ m :=
  mul_pos (bump_pos _ _) (decay_pos _ _)

theorem major_le (θ : Momentum) (m : Alias N) : decay θ m ≤ major θ m :=
  le_mul_of_one_le_left (decay_pos _ _).le (bump_one _ _)

theorem mass_pos : 0 < mass := sqrt_pos.mpr (pow_pos aliasCost_pos _)

theorem sum_major_sq (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) :
    ∑ m : Alias N, major θ m ^ 2 ≤ mass ^ 2 := by
  rw [mass,sq_sqrt (pow_pos aliasCost_pos 3).le]
  exact (sum_le_sum fun m _ => bump_decay_sq θ m).trans (sum_decay hN hθ)

theorem sum_major (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (x : Links N) :
    ∑ m, major θ m * ‖mode m x‖ ≤ mass * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg mass_pos.le (norm_nonneg _))
  rw [mul_pow,sq_mode_sum]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (sum_major_sq hN hθ) (sum_nonneg fun _ _ => sq_nonneg _))

theorem majorize (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) {v : Links N} (hd : 0 ≤ D)
    (hv : ∀ m, ‖mode m v‖ ≤ D * major θ m) : ‖v‖ ≤ D * mass := by
  apply le_of_sq_le_sq _ (mul_nonneg hd mass_pos.le)
  rw [mul_pow,sq_mode_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_major_sq hN hθ) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hv m) 2

theorem flux_bound (hN : 0 < N) (h : z ∈ ball (center θ) 1) (x : Links N) (m : Alias N) :
    ‖flux N z x m‖ ≤ 3 * (2 * bump θ m * ‖mode m x‖) := by
  rw [flux_apply]
  apply triple
  intro i
  rw [norm_mul]
  exact mul_le_mul (diff_bound hN h true m i) (entry x m i) (norm_nonneg _)
    (mul_nonneg zero_le_two (bump_pos _ _).le)

theorem inject_mode (hN : 0 < N) (h : z ∈ ball (center θ) 1) (v : Vector) (m : Alias N) :
    ‖mode m (inject N z v)‖ ≤ (9*tentCost) * ‖v‖ * major θ m := by
  have ht := tentCost_pos
  rw [show (9*tentCost) * ‖v‖ * major θ m = 3 * ((3*tentCost) * major θ m * ‖v‖) by ring]
  apply vector_bound
  intro i
  rw [mode_apply,inject_apply,norm_mul]
  exact mul_le_mul ((link_bound hN h true m i).trans
    (mul_le_mul_of_nonneg_left (major_le _ _) (by positivity))) (component _ _)
    (norm_nonneg _) (mul_nonneg (by positivity) (major_pos _ _).le)

theorem column_mode (hN : 0 < N) (h : z ∈ ball (center θ) 1) (t : ℂ) (m : Alias N) :
    ‖mode m (column N z t)‖ ≤ (6*tentCost) * ‖t‖ * major θ m := by
  rw [show (6*tentCost) * ‖t‖ * major θ m =
    3 * (2*bump θ m * (tentCost * decay θ m * ‖t‖)) by unfold major; ring]
  apply vector_bound
  intro i
  rw [mode_apply,column_apply,norm_mul,norm_mul]
  exact mul_le_mul (diff_bound hN h _ m i)
    (mul_le_mul_of_nonneg_right (vertex_bound hN h m) (norm_nonneg _))
    (by positivity) (mul_nonneg zero_le_two (bump_pos _ _).le)

end KS.Strip
