import KSRefinement.TrackingTransfer
import KSRefinement.RouteOverflow

/-!
# Tracking on the sharp terminal support with all coordinate tails paid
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

def Initial {k : ℕ} (R : Route N T n k) (C : ℝ) (U : States N T (R.L R.J).i) :=
  ∃ G : Selection (N*2^(R.L R.J).i) (T*2^(R.L R.J).i), G.Valid U C R.final

def Tracking.starts (P : R.Tracking H E D) (C : ℝ) :=
  ∀ U, R.Initial C U → ∀ x, viable E R.J x → P.path R.J U x

theorem terminal_support (R : Route N T n S.k) (H : RecoveryBounds N A hA ρ c)
    (ξ : Measure (States N T n)) [IsFiniteMeasure ξ] :
    ∀ᵐ U ∂R.replay ξ (R.heights H) S.positive ρ A.atRatio R.J,
      U ∈ Trial.support _ _ (width N (R.L R.J).i c) := by
  rw [terminal_law]
  have hm := Trial.support_measurable (N*2^(R.L R.J).i) (T*2^(R.L R.J).i) (width N (R.L R.J).i c)
  refine (ae_map_iff (R.project_measurable _).aemeasurable hm).mpr ?_
  rw [ProbabilityTheory.cond]
  apply (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _).ae_le
  refine (ae_restrict_mem (R.past_measurable _)).mono ?_
  intro U hU
  have hh := past_support (R := R) (d := R.heights H) hU (le_refl R.J)
  rw [heights,R.cuts_last] at hh
  exact hh

def lossThreshold (N T : ℕ) (ρ z q : ℝ) :=
  max (threshold (18*T/N) (1/2) q) (threshold (72*T/N) (clipRate ρ z) q)

theorem Tracking.tail (P : R.Tracking H (E ∪ R.overflow) D)
    (h : R.Steps ξ S.μ ρ A.atRatio (R.heights H) B) (hb : 0 ≤ B)
    (hf : R.FullAfterFirst) (hi : H.first ≤ (R.L R.J).i) (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hp : ξ (R.past (R.heights H)) ≠ 0)
    {C q : ℝ} (hs : P.starts C)
    (hg : ∀ U ∈ Trial.support _ _ (width N (R.L R.J).i c), R.Initial C U)
    (hr : 0 < ρ) (hz : lossThreshold N T ρ H.z q ≤ R.final) :
    (R.reverseLaw ξ (R.heights H) S.positive ρ A.atRatio).real D ≤
      R.joint.real E + 2*rare q R.final := by
  have hm := (R.terminal_support H ξ).mono fun U hU => hs U (hg U hU)
  have he := P.transfer h hb hf hi hD (hE.union R.measurable_overflow) hp hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hz
  have hc := clipping_tail hr H.box h₂
  have hv := overflow_tail h₁
  have hu := measureReal_union_le (μ := R.joint) E R.overflow
  exact he.trans (by linarith only [hc,hv,hu])

end KS.Tile.Route
