import KSRefinement.RouteGeometricTail

/-!
# The gain from smoothing at a spatial scale U

For any selected shells the factor min(1,p/U) changes a power
p^(-α), with 0 < α < 1, into a summable expression of size U^(-α).
The summation depends only on the ratio of successive spacings.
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
def gain (p U : ℝ) := min 1 (p/U)

theorem gain_nonneg (ha : 0 ≤ a) (hu : 0 < U) : 0 ≤ gain a U :=
  le_min zero_le_one (div_nonneg ha hu.le)

theorem gain_le (a U : ℝ) : gain a U ≤ 1 := min_le_left ..

theorem gain_power (ha : 0 < a) (hu : 0 < U) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    gain a U ≤ a ^ α / U ^ α := by
  have ht := div_pos ha hu
  rw [← div_rpow ha.le hu.le]
  rcases le_total (a/U) 1 with h|h
  · apply (min_le_right ..).trans
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge ht h hα'
  exact (min_le_left ..).trans (one_le_rpow h hα)

theorem gain_cancel (ha : 0 < a) (U α : ℝ) :
    a^(-α) * gain a U ≤ a^(1-α) / U := by
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) (rpow_pos_of_pos ha (-α)).le).trans_eq
  rw [rpow_sub ha,rpow_one,rpow_neg ha.le]
  ring

def gainCost (α : ℝ) := series (1-α) + series α

theorem gainCost_pos (ha : 0 < α) (ha' : α < 1) : 0 < gainCost α :=
  add_pos (series_pos (sub_pos.mpr ha')) (series_pos ha)

omit [NeZero T] in
theorem fine_sum (s : Finset (Fin R.J)) (ha' : α < 1)
    (hu : 0 < U) (hh : ∀ i ∈ s, R.spacing i ≤ U) :
    ∑ i ∈ s, R.spacing i ^ (-α) * gain (R.spacing i) U ≤ series (1-α) * U ^ (-α) := by
  have he := sub_pos.mpr ha'
  have hi := geometric_positive (R := R) (s := s) he (rpow_nonneg hu.le (1-α))
    (fun i h => rpow_le_rpow (R.spacing_pos _).le (hh i h) he.le)
  apply (sum_le_sum (s := s) fun i _ => gain_cancel (R.spacing_pos i) U α).trans
  rw [← sum_div]
  apply (div_le_div_of_nonneg_right hi hu.le).trans_eq
  rw [rpow_sub hu,rpow_one,rpow_neg hu.le]
  field_simp
  ring

omit [NeZero T] in
theorem coarse_sum (s : Finset (Fin R.J)) (ha : 0 < α)
    (hu : 0 < U) (hh : ∀ i ∈ s, U ≤ R.spacing i) :
    ∑ i ∈ s, R.spacing i ^ (-α) * gain (R.spacing i) U ≤ series α * U ^ (-α) := by
  apply (sum_le_sum (s := s) fun i _ => mul_le_of_le_one_right
    (rpow_nonneg (R.spacing_pos i).le (-α)) (gain_le (R.spacing i) U)).trans
  exact geometric_negative ha (rpow_nonneg hu.le _) fun i h =>
    rpow_le_rpow_of_nonpos hu (hh i h) (neg_nonpos.mpr ha.le)

omit [NeZero T] in
theorem gain_sum (R : Route N T n k) (s : Finset (Fin R.J))
    (ha : 0 < α) (ha' : α < 1) (hu : 0 < U) :
    ∑ i ∈ s, R.spacing i ^ (-α) * gain (R.spacing i) U ≤ gainCost α * U ^ (-α) := by
  rw [← sum_filter_add_sum_filter_not s (fun i => R.spacing i ≤ U),gainCost,add_mul]
  exact add_le_add (fine_sum _ ha' hu (fun _ h => (mem_filter.mp h).2))
    (coarse_sum _ ha hu (fun _ h => le_of_not_ge (mem_filter.mp h).2))

end KS.Tile.Route
