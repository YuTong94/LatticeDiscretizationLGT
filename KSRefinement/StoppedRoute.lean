import KSRefinement.StoppedDensity
import KSRefinement.UniformHistory

/-!
# Exact recursion for the law stopped on the regular history

One step applies the raw grouped block and restricts to the next open
plaquette set. The endpoint equality holds for the actual pushforward of
the microscopic history with its original indicators.
-/

noncomputable section
namespace KS.Tile
open MeasureTheory Binary Trial Transport Block

def forward (N T i j : ℕ) (d : ℝ) (μ : Measure (States N T i)) :=
  (μ.map (endpoint N T i j)).restrict (support _ _ d)

variable {N T n k i j : ℕ} [NeZero N] [NeZero T] {ε : ℝ}

theorem forward_ratio {ξ ν : Measure (States N T i)} (h : Ratio ε ξ ν) (d : ℝ) (j : ℕ) :
    Ratio ε (forward N T i j d ξ) (forward N T i j d ν) :=
  (h.map (measurable_endpoint _ _ _ _)).restrict _ (support_measurable _ _ _)

namespace Route
variable (R : Route N T n k) (ξ : Measure (States N T n)) (d : ℕ → ℝ)

def stopped (j : ℕ) : Measure (States N T (R.L j).i) :=
  (ξ.restrict (R.passes d (j+1))).map (endpoint N T n (R.L j).i)

instance stopped_finite [IsFiniteMeasure ξ] (j : ℕ) : IsFiniteMeasure (R.stopped ξ d j) := by
  unfold stopped
  infer_instance

def trial (μ ρ : ℝ) (v : ℕ → Jets) (j : ℕ) :=
  Trial.raw N T μ ρ (R.L j).i (d j) (v (n-(R.L j).i))

omit [NeZero N] [NeZero T] in
theorem passes_step (j : ℕ) : R.passes d (j+1) =
    (endpoint N T n (R.L j).i ⁻¹' support _ _ (d j)) ∩ R.passes d j := by
  change R.passes d (j+1) = (R.L j).regular n (d j) ∩ R.passes d j
  ext U
  simp [passes,Finset.range_add_one]

theorem stopped_step (hj : j+1 ≤ R.J) : R.stopped ξ d (j+1) =
    forward N T (R.L j).i (R.L (j+1)).i (d (j+1)) (R.stopped ξ d j) := by
  have he : endpoint N T (R.L j).i (R.L (j+1)).i ∘ endpoint N T n (R.L j).i =
      endpoint N T n (R.L (j+1)).i :=
    funext (endpoint_comp (R.upper (by omega)) (R.stride _ hj).1.le)
  rw [stopped,forward,stopped,Measure.map_map (measurable_endpoint _ _ _ _)
    (measurable_endpoint _ _ _ _),he,Measure.restrict_map (measurable_endpoint _ _ _ _)
      (support_measurable _ _ _),Measure.restrict_restrict
      ((measurable_endpoint _ _ _ _) (support_measurable _ _ _)),R.passes_step d (j+1)]

theorem stopped_seed {μ ρ : ℝ} {v : ℕ → Jets}
    (h : Ratio ε (ξ.restrict (support _ _ (d 0))) (Trial.raw N T μ ρ n (d 0) (v 0))) :
    Ratio ε (R.stopped ξ d 0) (R.trial d μ ρ v 0) := by
  have he : R.passes d 0 = Set.univ := by simp [passes]
  rw [stopped,R.passes_step,he,Set.inter_univ,trial,R.start,Nat.sub_self,
    show endpoint N T n n = id from funext endpoint_refl,Set.preimage_id,Measure.map_id]
  exact h

end Route
end KS.Tile
