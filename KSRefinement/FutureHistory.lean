import KSRefinement.StoppedRoute

/-!
# A future regularity test factors through the next endpoint

This is the reason the backward comparison only needs the density
stopped through the current scale. All later tests survive as the
restriction of the next marginal to one measurable set.
-/

noncomputable section
namespace KS.Tile.Route
open MeasureTheory Binary Trial Finset

variable {N T n k j : ℕ} [NeZero N] [NeZero T] (R : Route N T n k)
    (ξ : Measure (States N T n)) (d : ℕ → ℝ)

def projectTo (j : ℕ) := endpoint N T n (R.L j).i

def stepMap (j : ℕ) := endpoint N T (R.L j).i (R.L (j+1)).i

theorem project_measurable (j : ℕ) : Measurable (R.projectTo j) := measurable_endpoint _ _ _ _
theorem step_measurable (j : ℕ) : Measurable (R.stepMap j) := measurable_endpoint _ _ _ _

theorem project_step (hj : j+1 ≤ R.J) :
    R.stepMap j ∘ R.projectTo j = R.projectTo (j+1) :=
  funext (endpoint_comp (R.upper (by omega)) (R.stride _ hj).1.le)

def past := R.passes d (R.J+1)

theorem past_measurable : MeasurableSet (R.past d) := R.passes_measurable _ _

def future (j : ℕ) : Set (States N T (R.L j).i) :=
  ⋂ l ∈ Icc j R.J, (R.L l).regular (R.L j).i (d l)

theorem future_measurable (j : ℕ) : MeasurableSet (R.future d j) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => Layout.regular_measurable _ _ _

theorem past_split (j : ℕ) (hj : j ≤ R.J+1) :
    R.past d = R.projectTo j ⁻¹' R.future d j ∩ R.passes d j := by
  ext U
  have h (l : ℕ) (hjl : j ≤ l) (hl : l ≤ R.J) :
      R.projectTo j U ∈ (R.L l).regular (R.L j).i (d l) ↔ U ∈ (R.L l).regular n (d l) := by
    simp only [Layout.regular,Set.mem_preimage,Layout.V,projectTo,
      endpoint_comp (R.upper (hjl.trans hl)) (R.span hjl hl).1]
  simp only [past,passes,Set.mem_iInter,Set.mem_inter_iff,mem_range,
    Set.mem_preimage,future,mem_Icc]
  constructor
  · intro ha
    exact ⟨fun l hl => (h l hl.1 hl.2).mpr (ha l (by omega)),fun l hl => ha l (by omega)⟩
  rintro ⟨ha,hb⟩ l hl
  rcases lt_or_ge l j with he|he
  · exact hb l he
  exact (h l he (by omega)).mp (ha l ⟨he,by omega⟩)

def full (j : ℕ) := (ξ.restrict (R.past d)).map (R.projectTo j)

instance full_finite [IsFiniteMeasure ξ] (j : ℕ) : IsFiniteMeasure (R.full ξ d j) := by
  unfold full
  infer_instance

theorem full_map (hj : j+1 ≤ R.J) :
    (R.full ξ d j).map (R.stepMap j) = R.full ξ d (j+1) := by
  rw [full,full,Measure.map_map (R.step_measurable _) (R.project_measurable _),R.project_step hj]

theorem full_restrict (hj : j+1 ≤ R.J) :
    R.full ξ d j = (R.stopped ξ d j).restrict (R.stepMap j ⁻¹' R.future d (j+1)) := by
  have ht := (R.step_measurable j) (R.future_measurable d (j+1))
  change _ = ((ξ.restrict (R.passes d (j+1))).map (R.projectTo j)).restrict _
  rw [Measure.restrict_map (R.project_measurable _) ht,Measure.restrict_restrict
    ((R.project_measurable j) ht),← Set.preimage_comp,R.project_step hj,
    ← R.past_split d (j+1) (by omega),full]

end KS.Tile.Route
