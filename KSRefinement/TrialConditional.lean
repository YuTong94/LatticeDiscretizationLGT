import KSRefinement.AlignedEvent
import KSRefinement.ChartOverlap

/-!
# Identifying the conditional law in the physical backward kernel

The identity holds under the sharp trial pushforward. It survives
every absolutely continuous change of the coarse marginal.
-/
noncomputable section
namespace KS.Trial
open Cube Flat Grid Block MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical NNReal
set_option synthInstance.maxSize 2048

variable {N T i j : ℕ} [NeZero N] [NeZero T]
  {μ ρ b c : ℝ} {v : Jets} {R : Radii (i-j)}

def readFine (N T : ℕ) {i j : ℕ} (hj : j ≤ i) :=
  alignedFree (i-j) (side_factor N hj) (side_factor T hj)

omit [NeZero N] [NeZero T] in
theorem readFine_continuous (N T : ℕ) (hj : j ≤ i) : Continuous (readFine N T hj) :=
  alignedFree_continuous _ _

def backward (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (ρ : ℝ)
    (i j : ℕ) (b : ℝ) (v : Jets) :=
  letI := raw_finite N T hm ρ i b v
  condDistrib id (Binary.endpoint N T i j) (raw N T μ ρ i b v)

instance backward_markov (hm : 0 < μ) :
    IsMarkovKernel (backward N T hm ρ i j b v) := by
  letI := raw_finite N T hm ρ i b v
  unfold backward
  infer_instance

theorem event_density (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (hr : 0 < ρ)
    (hj : j ≤ i) (hb : 2*b ≤ R.σ^2) (hc : 2*c ≤ R.σ^2) (v : Jets) :
    let t := Tile.localCoupling N ρ i
    Transport.EventDensity (raw N T μ ρ i b v) (base N T j)
      (Binary.endpoint N T i j) (readFine N T hj) (support _ _ c)
      (eventValue (i-j) R.r R.d b c t.toNNReal (trialFree _ _ (i-j) μ t v)) := by
  have ht := (toNNReal_pos.mpr (Tile.localCoupling_pos hr N i)).ne'
  have hh := R.valid.aligned_events (side_factor N hj) (side_factor T hj) hb hc ht
    (logDensity_continuous hm ρ i v).rexp (fun _ => (exp_pos _).le)
  rw [aligned_trial N T hj μ ρ v] at hh
  exact hh

theorem backward_law (N T : ℕ) [NeZero N] [NeZero T] (hm : 0 < μ) (hr : 0 < ρ)
    (hj : j ≤ i) (hb : 2*b ≤ R.σ^2) (hc : 2*c ≤ R.σ^2) (v : Jets) :
    let t := Tile.localCoupling N ρ i
    let V := trialFree (N*2^j) (T*2^j) (i-j) μ t v
    ∀ᵐ U ∂Tile.forward N T i j c (raw N T μ ρ i b v), ∀ E : ℝ,
      0 < (R.freeLaw (readB U) V b t E).real univ →
      (backward N T hm ρ i j b v U).map (readFine N T hj) =
        cond (R.freeLaw (readB U) V b t E) univ := by
  letI := raw_finite N T hm ρ i b v
  have hs := support_measurable (N*2^j) (T*2^j) c
  have hh := (event_density (R := R) N T hm hr hj hb hc v).conditional_map
    (Binary.measurable_endpoint _ _ _ _) (readFine_continuous N T hj).measurable hs
  filter_upwards [hh,ae_restrict_mem hs] with U hu hU
  intro E
  exact hu _ _ (fun _ h => R.freeLaw_event hc (readB_mem hU) _ E h.measurableSet)

end KS.Trial
