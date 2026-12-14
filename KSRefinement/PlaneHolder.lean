import KSRefinement.StripReconstruction
import KSRefinement.CoverFilling

/-!
# The half-order difference of the reconstruction factors

The two offsets need not lie on the same side of a cell boundary.
Only the starting offset and the displacement are bounded by one cell.
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset Metric Cover

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ} {x y : Site}

def distance (N : ℕ) (y : Site) : ℝ := (Cover.size y:ℝ) / N

theorem distance_nonneg (N : ℕ) (y : Site) : 0 ≤ distance N y := by unfold distance; positivity

theorem power_delta (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (rev : Bool) (m : Alias N) (i : Dir) {j : ℕ} (hj : j ≤ N) :
    ‖wave rev z m i ^ j - 1‖ ≤ 6 * ((j:ℝ) / N) * bump θ m := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := diff_bound hN h rev m i
  rw [diff,norm_mul,Complex.norm_natCast] at hh
  have hw : ‖wave rev z m i - 1‖ ≤ 2 * bump θ m / N := by rwa [le_div_iff₀ hn,mul_comm]
  have hs : ‖∑ l ∈ range j, wave rev z m i ^ l‖ ≤ (j:ℝ) * 3 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun l hl =>
      wave_pow hN h rev m i ((mem_range.mp hl).le.trans hj)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [← geom_sum_mul,norm_mul]
  exact (mul_le_mul hs hw (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem axis_delta (hN : 0 < N) (h : z ∈ ball (center θ) 1)
    (m : Alias N) (i : Dir) (hy : Cover.size y ≤ N) :
    ‖wave false z m i ^ (y i) - 1‖ ≤ 6 * distance N y * bump θ m := by
  have hk := coord_le y i
  have hh : ‖wave false z m i ^ (y i) - 1‖ ≤ 6 * (((y i).natAbs:ℝ) / N) * bump θ m := by
    have hl := hk.trans hy
    generalize y i = j at hl ⊢
    cases j with
    | ofNat n => simpa using power_delta hN h false m i (j := n) hl
    | negSucc n =>
      rw [zpow_negSucc,← inv_pow,wave_inv]
      exact power_delta hN h true m i hl
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast hk : ((y i).natAbs:ℝ) ≤ Cover.size y)
      (Nat.cast_nonneg _)) (by norm_num)) (bump_pos _ _).le)

private theorem triple_delta (p : Dir → ℂ) {D : ℝ} (h : ∀ i, ‖p i‖ ≤ 3)
    (hd : ∀ i, ‖p i - 1‖ ≤ D) : ‖∏ i, p i - 1‖ ≤ 13 * D := by
  have he : (∏ i, p i) - 1 = (p 0 - 1)*p 1*p 2 + (p 1-1)*p 2 + (p 2-1) := by
    rw [Fin.prod_univ_three]; ring
  have hp := (norm_nonneg _).trans (hd 0)
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (hd 2)).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul (hd 0) (h 1) (norm_nonneg _) hp) (h 2)
      (norm_nonneg _) (by positivity))
    (mul_le_mul (hd 1) (h 2) (norm_nonneg _) hp)) (le_refl D)).trans_eq (by ring)

theorem plane_delta (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N)
    (hy : Cover.size y ≤ N) : ‖plane z m y - 1‖ ≤
      48 * √(distance N y) * √(bump θ m) := by
  have hd := distance_nonneg N y
  have hb := bump_pos θ m
  have hw := triple_delta _ (fun i => wave_zpow hN h m i ((coord_le y i).trans hy))
    (fun i => axis_delta hN h m i hy)
  have hp : ‖plane z m y - 1‖ ≤ 28 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith only [plane_bound hN h m (fun i => (coord_le y i).trans hy)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hd,sq_sqrt hb.le,sq]
  exact (mul_le_mul hp hw (norm_nonneg _) (by norm_num)).trans (by
    linarith only [mul_nonneg hd hb.le])

theorem plane_holder (hN : 0 < N) (h : z ∈ ball (center θ) 1) (m : Alias N)
    (hx : ∀ i, (x i).natAbs ≤ N) (hy : Cover.size y ≤ N) :
    ‖plane z m (x+y) - plane z m x‖ ≤ 1296 * √(distance N y) * √(bump θ m) := by
  rw [plane_add,← mul_sub_one,norm_mul]
  exact (mul_le_mul (plane_bound hN h m hx) (plane_delta hN h m hy)
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end KS.Strip
