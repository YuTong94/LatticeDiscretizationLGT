import KSRefinement.AliasExponent
import KSRefinement.ReconstructionBound

/-!
# Hölder estimates for the continued slope

For a displacement of physical length d one can use either the bound on
the plane wave itself or a telescoping estimate of order d times the
frequency. Interpolating before summation retains the whole range γ < 1.
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric Cover

variable {N : ℕ} {θ : Momentum} {z : Point} {c γ : ℝ} {x y : Site}

def momentBound (c γ : ℝ) := amplitude c * aliasMoment γ ^ 3

theorem momentBound_pos (hc : 0 < c) (hγ : γ < 1) : 0 < momentBound c γ :=
  mul_pos (amplitude_pos hc) (pow_pos (aliasMoment_pos hγ) 3)

theorem moment_estimate (hc : 0 < c) (h₀ : 0 ≤ γ) (hγ : γ < 1)
    (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (h : z ∈ ball (center θ) (width c)) (v : Vector) :
    ∑ m, (bump θ m)^γ * (bump θ m * ‖mode m (lift N c z v)‖) ≤ momentBound c γ * ‖v‖ := by
  rw [momentBound,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_moment h₀ hγ hN hθ)
    (mul_nonneg (amplitude_pos hc).le (norm_nonneg _)))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  rw [mul_left_comm (amplitude c * ‖v‖)]
  exact mul_le_mul_of_nonneg_left (pointwise hc hN hθ h v m)
    (Real.rpow_nonneg (bump_pos _ _).le _)

private theorem plane_first (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N)
    (hy : Cover.size y ≤ N) :
    ‖plane z m y - 1‖ ≤ 78 * (distance N y * bump θ m) := by
  let p := fun i => wave false z m i ^ (y i)
  have hp (i : Dir) : ‖p i‖ ≤ 3 := wave_zpow hN h m i ((coord_le y i).trans hy)
  have hd (i : Dir) : ‖p i - 1‖ ≤ 6 * distance N y * bump θ m := axis_delta hN h m i hy
  have he : plane z m y - 1 = (p 0 - 1)*p 1*p 2 + (p 1 - 1)*p 2 + (p 2 - 1) := by
    change (∏ i, p i) - 1 = _
    rw [Fin.prod_univ_three]
    ring
  have hpos := (norm_nonneg _).trans (hd 0)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (hd 2)).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul (hd 0) (hp 1) (norm_nonneg _) hpos) (hp 2)
      (norm_nonneg _) (by positivity))
    (mul_le_mul (hd 1) (hp 2) (norm_nonneg _) hpos)) (le_refl _)).trans_eq (by ring)

theorem plane_fractional (h₀ : 0 < γ) (hγ : γ < 1) (hN : 0 < N)
    (h : z ∈ ball (center θ) 1) (m : Alias N)
    (hx : ∀ i, (x i).natAbs ≤ N) (hy : Cover.size y ≤ N) :
    ‖plane z m (x+y) - plane z m x‖ ≤
      2106 * (distance N y)^γ * (bump θ m)^γ := by
  have hd := distance_nonneg N y
  have hb := bump_pos θ m
  have hf : ‖plane z m y - 1‖ ≤ 78 * (distance N y * bump θ m)^γ := by
    rcases le_total (distance N y * bump θ m) 1 with hl|hl
    · exact (plane_first hN h m hy).trans (mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (mul_nonneg hd hb.le) hl hγ.le) (by norm_num))
    refine (norm_sub_le _ _).trans (le_trans ?_
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hl h₀.le)))
    rw [norm_one]
    linarith only [plane_bound hN h m (fun i => (coord_le y i).trans hy)]
  rw [Real.mul_rpow hd hb.le] at hf
  rw [plane_add,← mul_sub_one,norm_mul]
  exact (mul_le_mul (plane_bound hN h m hx) hf (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem slope_fractional (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1)
    (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (width c)) (hx : ∀ i, (x i).natAbs ≤ N)
    (hy : Cover.size y ≤ N) (i j : Dir) (v : Vector) :
    ‖slope N c (x+y) i j v z - slope N c x i j v z‖ ≤
      4212 * (distance N y)^γ * (momentBound c γ * ‖v‖) := by
  rw [slope_sum,slope_sum,← sum_sub_distrib]
  simp only [← sub_mul]
  have hd := distance_nonneg N y
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (moment_estimate hc h₀.le hγ hN hθ h v) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  have hu := unit_ball h
  have hb := bump_pos θ m
  rw [norm_mul, norm_mul]
  have hp := plane_fractional h₀ hγ hN hu m hx hy
  exact (mul_le_mul (mul_le_mul hp (diff_bound hN hu false m j)
    (norm_nonneg _) ((norm_nonneg _).trans hp)) (entry _ _ _) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

end KS.Strip
