import KSRefinement.RouteTracking

/-!
# One comparison step for an arbitrary deterministic tracking relation
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set Reconstruction Axial KS.Grid Cube Wilson
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n j : ℕ} [NeZero N] [NeZero T] {S : Schedule} {A : Interaction S}
    {hA : A.Regular} {R : Route N T n S.k} {ξ : Measure (States N T n)} [IsFiniteMeasure ξ]
    {c ρ B : ℝ} {H : RecoveryBounds N A hA ρ c}
    {E : Set R.Inputs} {D : Set (States N T n)}

def Dominated (P : R.Tracking H E D) (j : ℕ) (U : States N T (R.L j).i) :=
  ∀ x, P.path j U x →
    R.errorScore H D j U ≤ remaining R.normalAt E j x + R.paid ρ H.z j

namespace Tracking

variable (P : R.Tracking H E D)

theorem zero (hE : MeasurableSet E) (U : States N T (R.L 0).i) : Dominated P 0 U := by
  intro x hx
  change (R.home ⁻¹' D).indicator (fun _ => (1:ℝ)) U ≤ _
  by_cases he : x ∈ E
  · rw [remaining,indicator_of_mem he]
    apply le_trans _ (le_add_of_nonneg_right (R.paid_nonneg _ _ _))
    by_cases hu : R.home U ∈ D <;> simp [indicator,hu]
  rw [indicator_of_notMem (show U ∉ R.home ⁻¹' D from P.finish _ _ hx he)]
  exact add_nonneg ((remaining_score R.normalAt hE 0).nonneg _) (R.paid_nonneg _ _ _)

theorem step (hD : MeasurableSet D) (hE : MeasurableSet E) (hj : j < R.J)
    {U : States N T (R.L (j+1)).i} (hU : R.Recovered H j hj U)
    (hv : ∀ᵐ V ∂R.reverse (R.heights H) S.positive ρ A.atRatio j U,
      R.stepMap j V = U ∧ Dominated P j V) :
    Dominated P (j+1) U := by
  intro x hx
  by_cases he : viable E (j+1) x
  case neg =>
    rw [remaining_one _ hj he]
    exact (R.error_score H hD _).bound _ |>.trans (le_add_of_nonneg_right (R.paid_nonneg _ _ _))
  obtain ⟨hu,hr⟩ := hU
  rw [R.cuts_pos _ _ (Nat.succ_pos j)] at hu
  obtain ⟨g,hg,W,hw,d,hd,hd',hu',ha⟩ := P.next j hj U hu x hx he
  obtain ⟨hn,F,hF,htv,hcost,hbox⟩ := hr g hg W hw d hd hd' hu'
  let i : Fin R.J := ⟨j,hj⟩
  have hs := remaining_score R.normalAt hE j
  have hs' : Score (fun z => remaining R.normalAt E j (Function.update x i z)) :=
    ⟨hs.meas.comp (measurable_update x),fun _ => hs.nonneg _,fun _ => hs.bound _⟩
  have hp := ShellChart.carried_measurable (g := g) |>.comp
    (readFine_continuous N T (R.stride _ hj).1.le).measurable
  have hq := (ShellChart.restoration_measurable hn (n-(R.L j).i)).comp hF
  rw [R.paid_succ,← add_assoc,remaining,dite_eq_left hj]
  refine Score.fiber_compare (μ := R.reverse (R.heights H) S.positive ρ A.atRatio j U)
    (Z := R.Axes j → ℝ) (ν := normals (R.Axes j)) hp hq htv (R.error_score H hD j) hs' (R.paid_nonneg _ _ _) ?_
  filter_upwards [hv] with V hV
  intro z hz
  by_cases h : viable E j (Function.update x i z)
  · exact hV.2 _ (ha hn z h (F z) (hcost z) (hbox z) V hV.1 hz)
  rw [remaining_one _ (by omega : j ≤ R.J) h]
  exact (R.error_score H hD j).bound _ |>.trans (le_add_of_nonneg_right (R.paid_nonneg _ _ _))

end Tracking
end KS.Tile.Route
