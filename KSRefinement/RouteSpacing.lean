import KSRefinement.RouteInputs
import KSRefinement.HistoryTail

/-!
# Summable physical error envelopes on a stopped route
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

def spacing (R : Route N T n k) (j : ℕ) := (R.side j)⁻¹

omit [NeZero T] in
theorem spacing_pos (R : Route N T n k) (j : ℕ) : 0 < R.spacing j :=
  inv_pos.mpr (R.side_pos j)

omit [NeZero T] in
theorem spacing_le_one (R : Route N T n k) (j : ℕ) : R.spacing j ≤ 1 := by
  rw [spacing,R.exponential,← exp_neg]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (Trial.nonneg _ _))

omit [NeZero T] in
theorem variance_eq (R : Route N T n k) (ρ : ℝ) (j : ℕ) :
    R.variance ρ j = ρ * R.spacing j := by
  rw [variance,localCoupling,div_eq_mul_inv,spacing,R.exponential]

omit [NeZero T] in
theorem spacing_step (hj : j < R.J) : 2 * R.spacing j ≤ R.spacing (j+1) := by
  rw [spacing,spacing,← div_eq_mul_inv,div_le_iff₀ (R.side_pos _),
    ← div_eq_inv_mul,le_div_iff₀ (R.side_pos _)]
  exact R.ratio j hj

omit [NeZero T] in
theorem spacing_sum (hj : j ≤ R.J) :
    ∑ l ∈ Finset.range j, R.spacing l ≤ R.spacing j := by
  induction j with
  | zero => simpa using (R.spacing_pos 0).le
  | succ j ih =>
    rw [sum_range_succ]
    exact (add_le_add (ih (by omega)) le_rfl).trans
      (by rw [← two_mul]; exact spacing_step hj)

omit [NeZero T] in
theorem spacing_level (hj : j ≤ R.J) : R.final ≤ -log (R.spacing j) := by
  rw [spacing,log_inv,neg_neg]
  have he := Real.log_le_log (R.side_pos _) (R.lower hj)
  rw [R.exponential R.J,log_exp] at he
  exact he

omit [NeZero T] in
theorem sum_envelope {f : ℕ → ℝ} (hd : 0 < d₀) (hz : threshold C d₀ q ≤ R.final)
    (hf : ∀ j, j < R.J → f j ≤ levelCost C d₀ (R.spacing j)) :
    ∑ j ∈ Finset.range R.J, f j ≤ rare q R.final := by
  apply le_trans _ (mul_le_of_le_one_left (show 0 ≤ rare q R.final from (exp_pos _).le)
    ((spacing_sum (R := R) le_rfl).trans (R.spacing_le_one _)))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hu := spacing_level hj'.le
  exact (hf j hj').trans ((absorb_volume hd (R.spacing_pos j) (hz.trans hu)).trans
    (mul_le_mul_of_nonneg_left (le_trans (b := strongTail d₀ R.final)
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (exp_le_exp.mpr (by linarith)) (by linarith)))
      (strongTail_le hd hz)) (R.spacing_pos j).le))

theorem axes_bound (hj : j < R.J) :
    (Fintype.card (R.Axes j) : ℝ) ≤ (9*T/N) / (R.spacing j)^3 := by
  have hn := NeZero.pos N
  apply (trial_card N T (R.stride j hj).1.le).trans_eq
  rw [spacing,inv_pow,div_inv_eq_mul,R.exponential,Trial.mesh,Trial.volume]
  push_cast
  field_simp
  ring

end KS.Tile.Route
