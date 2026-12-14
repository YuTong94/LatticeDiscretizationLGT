import KSRefinement.DyadicMoment

/-!
# Comparing fields and their physical first differences at common sites
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real Cover
open Strip (center plane reconstruct slope)

variable {N : ℕ} {θ : Momentum} {c : ℝ}

def evaluate (θ : Momentum) (X : Links N) (x : Site) (i : Dir) :=
  ∑ m, plane (center θ) m x * X (m,i)

def evaluateSlope (θ : Momentum) (X : Links N) (x : Site) (i j : Dir) :=
  ∑ m, plane (center θ) m x * q θ m j * X (m,i)

theorem evaluate_real (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (x : Site) (i : Dir) (v : Vector) :
    reconstruct N c x i v (center θ) = evaluate θ (Slab.lift hc hN hθ v) x i := by
  rw [Strip.reconstruct,Strip.lift_real hc hN hθ,evaluate]

theorem slope_real (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (x : Site) (i j : Dir) (v : Vector) :
    slope N c x i j v (center θ) = evaluateSlope θ (Slab.lift hc hN hθ v) x i j := by
  simp only [Strip.slope_sum,Strip.lift_real hc hN hθ,Strip.diff_real,evaluateSlope]

theorem plane_double (hN : 0 < N) (θ : Momentum) (m : Alias N) (l : Alias 2) (x : Site) :
    plane (center θ) (join m l) ((2:ℕ) • x) = plane (center θ) m x := by
  rw [plane_join (by decide) hN,Strip.plane_coarse (by decide),plane_middle]

theorem plane_unit (θ : Momentum) (m : Alias N) (x : Site) : ‖plane (center θ) m x‖ = 1 :=
  (congrArg norm (plane_middle θ m x)).trans (Strip.character_norm _ _)

theorem field_restrict (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) (x : Site) (i : Dir) :
    evaluate θ Y ((2:ℕ) • x) i = evaluate θ (restrict Y) x i := by
  rw [evaluate,sum_join,evaluate]
  simp only [plane_double hN,restrict_apply,mul_sum]

theorem evaluate_sub (θ : Momentum) (X Z : Links N) (x : Site) (i : Dir) :
    ‖evaluate θ X x i - evaluate θ Z x i‖ ≤ ∑ m, mass θ (X-Z) m := by
  rw [evaluate,evaluate,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro m _
  rw [← mul_sub,norm_mul,plane_unit,one_mul,← PiLp.sub_apply]
  exact (Strip.entry _ _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (bump_one _ _))

theorem slope_sub (θ : Momentum) (X Z : Links N) (x : Site) (i j : Dir) :
    ‖evaluateSlope θ X x i j - evaluateSlope θ Z x i j‖ ≤ ∑ m, mass θ (X-Z) m := by
  rw [evaluateSlope,evaluateSlope,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro m _
  rw [← mul_sub,norm_mul,norm_mul,plane_unit,one_mul,← PiLp.sub_apply]
  exact mul_le_mul (q_le _ _ _) (Strip.entry _ _ _) (norm_nonneg _) (bump_pos _ _).le

theorem slope_restrict (hN : 0 < N) (θ : Momentum) (Y : Links (2*N)) (x : Site) (i j : Dir) :
    quarter N * ‖evaluateSlope θ (restrict Y) x i j -
      evaluateSlope θ Y ((2:ℕ) • x) i j‖ ≤ 2 * moment θ Y := by
  refine le_trans ?_ (q_sum hN θ Y i j)
  apply mul_le_mul_of_nonneg_left _ (quarter_pos hN).le
  rw [evaluateSlope,evaluateSlope,sum_join (P := 2) (K := N),← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro m _
  rw [restrict_apply,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro l _
  rw [plane_double hN,← sub_mul,← mul_sub,norm_mul,norm_mul,plane_unit,one_mul]

theorem field_error (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (x : Site) (i : Dir) (v : Vector) :
    quarter N * ‖reconstruct N c x i v (center θ) -
      reconstruct (2*N) c ((2:ℕ) • x) i v (center θ)‖ ≤ pointCost c * ‖v‖ := by
  rw [evaluate_real hc hN hθ,evaluate_real hc (Nat.mul_pos (by decide) hN) hθ,field_restrict hN]
  refine ((mul_le_mul_of_nonneg_left (evaluate_sub θ _ _ x i) (quarter_pos hN).le).trans
    (sum_difference hc hN hθ v)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pointCost]
  linarith only [Strip.momentCost_pos hc]

theorem slope_error (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (x : Site) (i j : Dir) (v : Vector) :
    quarter N * ‖slope N c x i j v (center θ) -
      slope (2*N) c ((2:ℕ) • x) i j v (center θ)‖ ≤ pointCost c * ‖v‖ := by
  have h2 := Nat.mul_pos (by decide : 0 < 2) hN
  let Y := Slab.lift hc h2 hθ v
  rw [slope_real hc hN hθ,slope_real hc h2 hθ]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (evaluateSlope θ (restrict Y) x i j) _) (quarter_pos hN).le).trans ?_
  rw [mul_add]
  refine (add_le_add ((mul_le_mul_of_nonneg_left (slope_sub θ _ _ x i j)
    (quarter_pos hN).le).trans (sum_difference hc hN hθ v)) ((slope_restrict hN θ Y x i j).trans
      (mul_le_mul_of_nonneg_left (moment_lift hc h2 hθ v) zero_le_two))).trans_eq ?_
  rw [pointCost]
  ring

end KS.Dyadic
