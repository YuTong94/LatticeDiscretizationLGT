import KSRefinement.LocalGaussianError

/-!
# Volume-linear cubic error of the actual Gaussian term

The constant is independent of the two periods, the grouping and the
input ratio. The only smallness condition here is entry into the
logarithm chart at the fine links.
-/
noncomputable section
namespace KS.Flat
open Cover Axial Finset SlabTime
open Grid (Point)
open scoped Classical

variable {N T k m : ℕ} [NeZero N] [NeZero T] {c : ℝ}

def state (x : Source N T k → ℝ) := Grid.sample (N*2^k) (T*2^k) (nonlinear x)

theorem lift_state (x : Source N T k → ℝ) : Grid.lift (state x) = nonlinear x :=
  Grid.lift_sample (Cube.realize_period (by positivity : 0 < 2^k)
    (N := N) (T := T) (B := 1) (fun _ _ _ _ => rfl) (Cube.inflate_period _))

def rootCost (hc : 0 < c) :=
  densityCost c * polynomialCost hc 2 * (1764 * Axial.logCost) *
    polynomialCost hc 1 * (24 * coordCost + 8)

theorem rootCost_nonneg (hc : 0 < c) : 0 ≤ rootCost hc := by
  have := densityCost_pos hc
  have := polynomialCost_nonneg hc 1
  have := polynomialCost_nonneg hc 2
  have := coordCost_nonneg
  have := logCost_pos
  unfold rootCost
  positivity

theorem cubic_root (hc : Short c) (hm : 0 < m) {x : Source N T k → ℝ} (hx : ‖x‖ < logRadius)
    (z : Site) (i : Fin 3) :
    |assigned m c 0 (coordinates z (nonlinear x) i) - assigned m c z (linearInput x i)| ≤
      rootCost hc.1 * ‖x‖^3 := by
  let A := coordinates z (nonlinear x) i
  let B := tree (move z (linearInput x i))
  have ha : Tempered A := tempered_of_bounded (coordinates_bounded _ _ _)
  have hb := linearInput_bounded x i
  have ht : Tempered B := tree_tempered (shifted_bounded hb z)
  rw [assigned_tree hc hm hb]
  refine (assigned_difference hc hm ha ht).trans ?_
  have h1 := polynomial_estimate hc.1 1
    (mul_nonneg (mul_nonneg (by norm_num) coordCost_nonneg) (norm_nonneg x))
    (nonlinear_tree_bound x z i)
  have h2 := polynomial_estimate hc.1 1 (by positivity) (linear_tree_bound x z i)
  have h3 := polynomial_estimate hc.1 2
    (mul_nonneg (mul_nonneg (by norm_num) logCost_pos.le) (sq_nonneg _)) (tree_error hx z i)
  rw [mul_comm (sizeAtRoot c B),← mul_add]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h3 (add_le_add h1 h2) (add_nonneg (sizeAtRoot_nonneg _ _) (sizeAtRoot_nonneg _ _))
      ((sizeAtRoot_nonneg _ _).trans h3)) (densityCost_pos hc.1).le).trans_eq ?_
  unfold rootCost
  ring

theorem cubic_power (hc : Short c) (hm : 0 < m) {x : Source N T k → ℝ} (hx : ‖x‖ < logRadius) :
    |totalPower m c (state x) - gaussian N T k m c x| ≤
      Fintype.card (Point (N*2^k) (T*2^k)) * (3 * rootCost hc.1 * ‖x‖^3) := by
  simp only [totalPower,gaussian,Flat.power,lift_state,colorPower]
  rw [sum_comm (s := univ (α := Fin 3)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 3 * rootCost hc.1 * ‖x‖^3) ?_).trans_eq ?_
  · intro z _
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ)
      (fun i _ => cubic_root hc hm hx (Grid.site z) i)).trans_eq (by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring))
  rw [sum_const,card_univ,nsmul_eq_mul]

end KS.Flat
