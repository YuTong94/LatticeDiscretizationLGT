import KSRefinement.ConditionalSupport
import KSRefinement.FutureHistory
import KSRefinement.StoppedComparison

/-!
# The trial backward kernels of a retained route

Use regular conditional distributions of the unnormalized Haar trial
weights under the actual grouped steps. The recursion starts at the
exact terminal marginal of the regular histories.
-/

noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Transport
set_option synthInstance.maxSize 2048

variable {N T n k j : ℕ} [NeZero N] [NeZero T] {μ A : ℝ}
    (R : Route N T n k) (ξ : Measure (States N T n)) (d : ℕ → ℝ) (hm : 0 < μ)
    (ρ : ℝ) (v : ℕ → Jets)

include hm in
theorem trial_finite (j : ℕ) : IsFiniteMeasure (R.trial d μ ρ v j) :=
  raw_finite _ _ hm _ _ _ _

def reverse (j : ℕ) :
    ProbabilityTheory.Kernel (States N T (R.L (j+1)).i) (States N T (R.L j).i) :=
  letI := R.trial_finite d hm ρ v j
  condDistrib id (R.stepMap j) (R.trial d μ ρ v j)

instance reverse_markov (j : ℕ) : IsMarkovKernel (R.reverse d hm ρ v j) := by
  letI := R.trial_finite d hm ρ v j
  unfold reverse
  infer_instance

def down : ℕ → (j : ℕ) → Measure (States N T (R.L j).i)
  | 0,j => R.full ξ d j
  | l+1,j => R.reverse d hm ρ v j ∘ₘ down l (j+1)

def rebuilt (j : ℕ) := R.down ξ d hm ρ v (R.J-j) j

theorem terminal_rebuilt : R.rebuilt ξ d hm ρ v R.J = R.full ξ d R.J := by
  rw [rebuilt,Nat.sub_self,down]

theorem rebuilt_step (hj : j+1 ≤ R.J) :
    R.rebuilt ξ d hm ρ v j = R.reverse d hm ρ v j ∘ₘ R.rebuilt ξ d hm ρ v (j+1) := by
  rw [rebuilt,show R.J - j = R.J - (j+1) + 1 by omega,down,rebuilt]

theorem rebuilt_mass (hj : j ≤ R.J) :
    R.rebuilt ξ d hm ρ v j Set.univ = ξ (R.past d) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [terminal_rebuilt,full,Measure.map_apply (R.project_measurable _) MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ]
  | of_succ j hj ih =>
    rw [R.rebuilt_step ξ d hm ρ v hj,Measure.comp_apply_univ,ih]

variable {R ξ d ρ v} [IsFiniteMeasure ξ]

theorem Steps.reverse_step (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) (hj : j+1 ≤ R.J) :
    TwoWay (2 * R.fee A j) (R.full ξ d j)
      (R.reverse d hm ρ v j ∘ₘ R.full ξ d (j+1)) := by
  letI := R.trial_finite d hm ρ v j
  rw [← R.full_map ξ d hj,R.full_restrict ξ d hj]
  exact (h.stopped ha (by omega : j ≤ R.J)).reverse (R.step_measurable j)
    (R.future_measurable _ _)

theorem Steps.backward (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) (hj : j ≤ R.J) :
    TwoWay (2 * (R.fee A R.J - R.fee A j)) (R.full ξ d j) (R.rebuilt ξ d hm ρ v j) := by
  induction hj using Nat.decreasingInduction with
  | self => rw [sub_self,mul_zero,terminal_rebuilt]; exact TwoWay.refl _
  | of_succ j hj ih =>
    rw [R.rebuilt_step ξ d hm ρ v hj]
    refine ((h.reverse_step hm ha hj).trans (ih.comp _)).weaken ?_
    linarith only [R.fee_step ha hj]

theorem Steps.rebuilt_map (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) (hj : j+1 ≤ R.J) :
    (R.rebuilt ξ d hm ρ v j).map (R.stepMap j) = R.rebuilt ξ d hm ρ v (j+1) := by
  letI := R.trial_finite d hm ρ v j
  have hu := (h.backward hm ha hj).right.ac
  rw [← R.full_map ξ d hj,R.full_restrict ξ d hj] at hu
  have hv := (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := R.stepMap j ⁻¹' R.future d (j+1)))).trans
    (h.stopped ha (by omega : j ≤ R.J)).ac
  rw [R.rebuilt_step ξ d hm ρ v hj]
  exact kernel_map (R.step_measurable j) (hu.trans (hv.map (R.step_measurable j)))

end KS.Tile.Route
