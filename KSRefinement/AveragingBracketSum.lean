import KSRefinement.AveragingPairSum

/-!
# The gain for the outer average in the quadratic flow term

Only the first argument carries the factor from the outer average.
Taking a power strictly smaller than one half keeps its scale sum
uniform. The other argument contributes the usual linear sum.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {a b α η U V H : ℝ} {u : R.Fields}
def outerCost := gainCost (1/2) + gainCost (1/10)
def bracketCost := outerCost * gainCost (1/2)

theorem outerCost_pos : 0 < outerCost :=
  add_pos (gainCost_pos (by norm_num) (by norm_num)) (gainCost_pos (by norm_num) (by norm_num))

theorem bracketCost_pos : 0 < bracketCost :=
  mul_pos outerCost_pos (gainCost_pos (by norm_num) (by norm_num))

theorem gain_max (ha : 0 < a) (hu : 0 < U) (hv : 0 < V) :
    gain (max U a) V ≤ (U ^ (2/5:ℝ) + a ^ (2/5:ℝ)) / V ^ (2/5:ℝ) := by
  apply (gain_power (lt_max_of_lt_left hu) hv (by norm_num : (0:ℝ) ≤ 2/5)
    (by norm_num)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases max_choice U a with he|he <;> rw [he]
  · exact le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_left (by positivity)

omit [NeZero T] in
theorem atten_extra (R : Route N T n k) (hu : 0 < U) (j l : ℕ) :
    ∑ i ∈ R.band j l, R.atten U i * R.spacing i ^ (2/5:ℝ) ≤
      gainCost (1/10) * U ^ (-(1/10):ℝ) := by
  apply le_trans _ (R.gain_sum (R.band j l) (by norm_num : (0:ℝ) < 1/10) (by norm_num) hu)
  refine sum_le_sum fun i _ => ?_
  rw [atten,mul_right_comm,strength_eq,← rpow_add (R.spacing_pos _),
    show -(1/2:ℝ)+2/5 = -(1/10:ℝ) by norm_num]

omit [NeZero T] in
theorem outer_sum (R : Route N T n k) (hu : 0 < U) (hv : 0 < V) (j l : ℕ) :
    ∑ p ∈ R.band j l, R.atten U p * gain (max U (R.spacing p)) V ≤
      outerCost * U ^ (-(1/2):ℝ) * min 1 (U ^ (2/5:ℝ) / V ^ (2/5:ℝ)) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg outerCost_pos.le (by positivity)),mul_one]
  refine le_min ?_ ?_
  · apply (sum_le_sum (s := R.band j l) fun p _ =>
      mul_le_of_le_one_right (R.atten_nonneg hu p) (gain_le (max U (R.spacing p)) V)).trans
    exact (R.atten_full hu j l).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (gainCost_pos (by norm_num) (by norm_num)).le) (by positivity))
  apply (sum_le_sum (s := R.band j l) fun p _ => mul_le_mul_of_nonneg_left
    (gain_max (R.spacing_pos p) hu hv) (R.atten_nonneg hu p)).trans
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← sum_mul]
  apply (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right
    (R.atten_full hu j l) (by positivity : 0 ≤ U ^ (2/5:ℝ))) (R.atten_extra hu j l))
      (by positivity : 0 ≤ V ^ (2/5:ℝ))).trans_eq
  rw [← show -(1/2:ℝ)+2/5 = -(1/10:ℝ) by norm_num,rpow_add hu,outerCost]
  ring

omit [NeZero T] in
theorem bracket_series (R : Route N T n k) (hu : 0 < U) (hv : 0 < V) (j l : ℕ) :
    (∑ p ∈ R.band j l, ∑ q ∈ R.band j l,
      R.atten U p * gain (max U (R.spacing p)) V * R.atten U q) ≤
      bracketCost * U⁻¹ * min 1 (U ^ (2/5:ℝ) / V ^ (2/5:ℝ)) := by
  simp only [← mul_sum,← sum_mul]
  have hn : 0 ≤ min 1 (U ^ (2/5:ℝ) / V ^ (2/5:ℝ)) := by positivity
  apply (mul_le_mul (R.outer_sum hu hv j l) (R.atten_full hu j l)
    (sum_nonneg fun i _ => R.atten_nonneg hu i)
    (mul_nonneg (mul_nonneg outerCost_pos.le (by positivity)) hn)).trans_eq
  have he : U ^ (-(1/2):ℝ) * U ^ (-(1/2):ℝ) = U⁻¹ := by
    rw [← rpow_add hu,show -(1/2:ℝ) + -(1/2:ℝ) = -1 by norm_num,rpow_neg_one]
  rw [← he,bracketCost]
  ring

end KS.Tile.Route
