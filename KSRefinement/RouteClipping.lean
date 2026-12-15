import KSRefinement.RouteSpacing

/-!
# Total clipping cost at the physical variances
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} [IsFiniteMeasure ξ] {d : ℕ → ℝ} {μ ρ B z : ℝ}
    {v : ℕ → Jets}
open Real Finset
variable {q d₀ C : ℝ}

def clipRate (ρ z : ℝ) := z^2/8 * ρ^(-1/50:ℝ)

theorem clipRate_pos (hr : 0 < ρ) (hz : 0 < z) : 0 < clipRate ρ z := by
  unfold clipRate
  positivity

theorem clipping_le (hr : 0 < ρ) (hz : 0 < z) (hj : j < R.J) :
    R.clipping ρ z j ≤ levelCost (72*T/N) (clipRate ρ z) (R.spacing j) := by
  have hp := R.spacing_pos j
  have hi := rpow_le_rpow_of_exponent_ge hp (R.spacing_le_one j)
    (by norm_num : (-1/50:ℝ) ≤ -1/100)
  have ht : 0 < R.variance ρ j := localCoupling_pos hr _ _
  rw [clipping,Shell.clipFee_eq _ _ ht,R.variance_eq,mul_rpow hr.le hp.le,levelCost,
    ← mul_assoc]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · have he := mul_le_mul_of_nonneg_left (axes_bound hj) (by norm_num : (0:ℝ) ≤ 8)
    convert he using 1 <;> ring
  apply exp_le_exp.mpr
  rw [← mul_assoc,neg_mul (z^2/8),clipRate]
  exact mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr (by positivity))

theorem clipping_tail (hr : 0 < ρ) (hz : 0 < z)
    (h : threshold (72*T/N) (clipRate ρ z) q ≤ R.final) :
    R.paid ρ z R.J ≤ rare q R.final :=
  sum_envelope (clipRate_pos hr hz) h (fun _ hj => clipping_le hr hz hj)

end KS.Tile.Route
