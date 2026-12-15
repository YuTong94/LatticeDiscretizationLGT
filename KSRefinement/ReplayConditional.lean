import KSRefinement.TrialConditional
import KSRefinement.ReplayedLaw

/-!
# The sharp link law at a backward step of the replay

All later cutoffs are included in the law on the left. They do not
change the kernel. The exceptional set for the conditional law is
negligible under this particular distribution of the coarse input.
-/
noncomputable section
namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Flat Transport Set
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} [IsFiniteMeasure ξ] {d : ℕ → ℝ} {μ ρ A : ℝ} {v : ℕ → Jets}

theorem Steps.forward_ac (h : R.Steps ξ μ ρ v d A) (hm : 0 < μ) (ha : 0 ≤ A)
    (hj : j+1 ≤ R.J) :
    R.replay ξ d hm ρ v (j+1) ≪ forward N T (R.L j).i (R.L (j+1)).i (d (j+1))
      (R.trial d μ ρ v j) := by
  have hu := ((h.backward hm ha hj).right.ac).smul_left (ξ (R.past d))⁻¹
  have hp : R.past d ⊆ R.passes d (j+1+1) := by
    rw [R.past_split d (j+1+1) (by omega)]
    exact inter_subset_right
  have hv : R.full ξ d (j+1) ≪ R.stopped ξ d (j+1) :=
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hp (le_refl ξ))).map
      (R.project_measurable _)
  apply (hu.trans hv).trans
  rw [R.stopped_step ξ d hj]
  letI : IsFiniteMeasure (forward N T (R.L j).i (R.L (j+1)).i (d (j+1))
      (R.stopped ξ d j)) := by unfold forward; infer_instance
  exact (forward_ratio (h.stopped ha (by omega : j ≤ R.J)) _ _).ac

theorem Steps.reverse_law (h : R.Steps ξ μ ρ v d A) (hm : 0 < μ) (hr : 0 < ρ)
    (ha : 0 ≤ A) (hj : j+1 ≤ R.J) (P : Radii ((R.L j).i-(R.L (j+1)).i))
    (hb : 2*d j ≤ P.σ^2) (hc : 2*d (j+1) ≤ P.σ^2) :
    let i := (R.L j).i
    let l := (R.L (j+1)).i
    let t := localCoupling N ρ i
    let V := trialFree (N*2^l) (T*2^l) (i-l) μ t (v (n-i))
    ∀ᵐ U ∂R.replay ξ d hm ρ v (j+1), ∀ E : ℝ,
      0 < (P.freeLaw (readB U) V (d j) t E).real univ →
      (R.reverse d hm ρ v j U).map (readFine N T (R.stride _ hj).1.le) =
        cond (P.freeLaw (readB U) V (d j) t E) univ :=
  (backward_law (R := P) N T hm hr (R.stride _ hj).1.le hb hc (v (n-(R.L j).i))).filter_mono
    (Measure.ae_le_iff_absolutelyContinuous.mpr (h.forward_ac hm ha hj))

end KS.Tile.Route
