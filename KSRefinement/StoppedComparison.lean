import KSRefinement.StoppedRoute

/-!
# Accumulation of one-step likelihood errors at every prefix

Only the microscopic comparison involves the microscopic KS law.
All subsequent tests compare a single restricted pushforward of a
trial measure with the trial measure at the next retained mesh.
-/

noncomputable section
namespace KS.Tile.Route
open MeasureTheory Real Transport Trial Block

variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} {d : ℕ → ℝ} {μ ρ A : ℝ} {v : ℕ → Jets}

def fee (R : Route N T n k) (A : ℝ) (j : ℕ) := A / 2 * exp (-2*level N (R.L j).i)

omit [NeZero N] [NeZero T] in
theorem fee_nonneg (R : Route N T n k) (ha : 0 ≤ A) (j : ℕ) : 0 ≤ R.fee A j :=
  mul_nonneg (div_nonneg ha zero_le_two) (exp_pos _).le

omit [NeZero T] in
theorem fee_eq (R : Route N T n k) (A : ℝ) (j : ℕ) :
    R.fee A j = (A/2) / (R.side j)^2 := by
  rw [fee,R.exponential,neg_mul,exp_neg,two_mul,exp_add,sq,div_eq_mul_inv (A/2)]

omit [NeZero T] in
theorem fee_step (R : Route N T n k) (ha : 0 ≤ A) (hj : j+1 ≤ R.J) :
    R.fee A j + R.fee A j ≤ R.fee A (j+1) := by
  rw [fee_eq,fee_eq,← add_div,div_le_div_iff₀ (pow_pos (R.side_pos _) _)
    (pow_pos (R.side_pos _) _)]
  have he := pow_le_pow_left₀ (mul_nonneg zero_le_two (R.side_pos _).le) (R.ratio j hj) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (div_nonneg ha zero_le_two))
  linarith only [mul_nonneg ha (sq_nonneg (R.side (j+1)))]

structure Steps (R : Route N T n k) (ξ : Measure (States N T n))
    (μ ρ : ℝ) (v : ℕ → Jets) (d : ℕ → ℝ) (A : ℝ) : Prop where
  seed : Ratio (R.fee A 0) (ξ.restrict (support _ _ (d 0)))
    (Trial.raw N T μ ρ n (d 0) (v 0))
  step : ∀ j, j+1 ≤ R.J → Ratio (R.fee A j)
    (forward N T (R.L j).i (R.L (j+1)).i (d (j+1)) (R.trial d μ ρ v j))
    (R.trial d μ ρ v (j+1))

theorem Steps.stopped (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) (hj : j ≤ R.J) :
    Ratio (R.fee A j) (R.stopped ξ d j) (R.trial d μ ρ v j) := by
  induction j with
  | zero => exact R.stopped_seed ξ d h.seed
  | succ j ih =>
    rw [R.stopped_step ξ d hj]
    exact ((forward_ratio (ih (by omega)) _ _).trans (h.step j hj)).weaken (R.fee_step ha hj)

theorem Steps.matched [IsFiniteMeasure ξ] (h : R.Steps ξ μ ρ v d A)
    (hm : 0 < μ) (ha : 0 ≤ A) (hj : j ≤ R.J) :
    Matched ξ (R.passes d (j+1)) (R.L j) μ ρ (v (n-(R.L j).i)) (d j) (R.fee A j) := by
  letI : IsFiniteMeasure (R.trial d μ ρ v j) := raw_finite N T hm ρ (R.L j).i (d j) (v (n-(R.L j).i))
  exact (h.stopped ha hj).endpoint (R.fee_nonneg ha _) (raw_density _ _ hm _ _ _ _)
    (Binary.measurable_endpoint _ _ _ _) (R.passes_measurable d _)

theorem Steps.matching [IsFiniteMeasure ξ] (h : R.Steps ξ μ ρ v d A)
    (hm : 0 < μ) (ha : 0 ≤ A) : R.Matching ξ μ ρ v d A :=
  fun j _ hj => h.matched hm ha (by omega : j ≤ R.J)

end KS.Tile.Route
