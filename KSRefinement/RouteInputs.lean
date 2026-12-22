import KSRefinement.ReplayScore
import KSRefinement.PhysicalDraws

/-!
# The joint unrestricted normal inputs of a stopped physical route

The input at each level contains one real coordinate per free-link
axis, including the auxiliary normal sector.
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} [IsFiniteMeasure ξ] {d : ℕ → ℝ} {μ ρ B z : ℝ}
    {v : ℕ → Jets}

abbrev Axes (R : Route N T n k) (j : ℕ) :=
  Source (N*2^(R.L (j+1)).i) (T*2^(R.L (j+1)).i) ((R.L j).i-(R.L (j+1)).i)

abbrev Inputs (R : Route N T n k) := ∀ j : Fin R.J, R.Axes j → ℝ

def normalAt (R : Route N T n k) (i : Fin R.J) := normals (R.Axes i)

instance normalAt_probability (R : Route N T n k) (i : Fin R.J) :
    IsProbabilityMeasure (R.normalAt i) := by unfold normalAt; infer_instance

def joint (R : Route N T n k) : Measure R.Inputs := Measure.pi R.normalAt

instance joint_probability (R : Route N T n k) : IsProbabilityMeasure R.joint := by
  unfold joint
  infer_instance

def variance (R : Route N T n k) (ρ : ℝ) (j : ℕ) := localCoupling N ρ (R.L j).i

def clipping (R : Route N T n k) (ρ z : ℝ) (j : ℕ) :=
  2 * Shell.clipFee (R.Axes j) z (R.variance ρ j)

def paid (R : Route N T n k) (ρ z : ℝ) (j : ℕ) :=
  ∑ l ∈ Finset.range j, R.clipping ρ z l

theorem clipping_nonneg (R : Route N T n k) (ρ z : ℝ) (j : ℕ) : 0 ≤ R.clipping ρ z j := by
  unfold clipping Shell.clipFee Shell.exit
  positivity

theorem paid_nonneg (R : Route N T n k) (ρ z : ℝ) (j : ℕ) : 0 ≤ R.paid ρ z j :=
  Finset.sum_nonneg fun _ _ => R.clipping_nonneg ρ z _

theorem paid_succ (R : Route N T n k) (ρ z : ℝ) (j : ℕ) :
    R.paid ρ z (j+1) = R.paid ρ z j + R.clipping ρ z j := Finset.sum_range_succ _ _

theorem Steps.exact_endpoint (h : R.Steps ξ μ ρ v d B) (hm : 0 < μ) (hb : 0 ≤ B)
    (hj : j+1 ≤ R.J) :
    ∀ᵐ U ∂R.replay ξ d hm ρ v (j+1), ∀ᵐ V ∂R.reverse d hm ρ v j U,
      R.stepMap j V = U := by
  let := R.trial_finite d hm ρ v j
  have hr := h.forward_ac hm hb hj
  have hs : R.replay ξ d hm ρ v (j+1) ≪ (R.trial d μ ρ v j).map (R.stepMap j) :=
    hr.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  apply hs.ae_le
  have he : ∀ᵐ p ∂(R.trial d μ ρ v j).map (R.stepMap j) ⊗ₘ R.reverse d hm ρ v j,
      R.stepMap j p.2 = p.1 := by
    rw [reverse,compProd_map_condDistrib (R.step_measurable j).aemeasurable aemeasurable_id]
    have he' : MeasurableSet {p : States N T (R.L (j+1)).i ×
        States N T (R.L j).i | R.stepMap j p.2 = p.1} :=
      isClosed_diagonal.measurableSet.preimage
        (((R.step_measurable j).comp measurable_snd).prodMk measurable_fst)
    exact (ae_map_iff ((R.step_measurable j).prodMk measurable_id).aemeasurable he').mpr
      (ae_of_all _ fun _ => rfl)
  exact Measure.ae_ae_of_ae_compProd he

end KS.Tile.Route
