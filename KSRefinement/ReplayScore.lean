import KSRefinement.RemainingScore
import KSRefinement.ReplayedLaw

/-!
# The physical failure probability along the reverse route

The score at j averages out all finer levels using their actual
conditional kernels. Its mean stays equal to the final event mass.
-/
noncomputable section
namespace KS
open MeasureTheory ProbabilityTheory Trial Block Transport Set
open scoped Classical
set_option synthInstance.maxSize 2048

theorem Transport.Score.integral_reverse {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Y → ℝ} (h : Score f) (μ : Measure X) [IsFiniteMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [IsMarkovKernel κ] :
    (∫ x, ∫ y, f y ∂κ x ∂μ) = ∫ y, f y ∂κ ∘ₘ μ := by
  rw [← Measure.snd_compProd,Measure.snd,integral_map measurable_snd.aemeasurable
    h.meas.aestronglyMeasurable]
  exact (Measure.integral_compProd (Comparison.integrable_unit _ (h.meas.comp measurable_snd)
    (fun _ => h.abs _))).symm

namespace Tile.Route
variable {N T n k j : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
    {ξ : Measure (States N T n)} [IsFiniteMeasure ξ] {d : ℕ → ℝ}
    {μ ρ : ℝ} {v : ℕ → Jets} {E : Set (States N T n)}

def chance (R : Route N T n k) (d : ℕ → ℝ) (hm : 0 < μ) (ρ : ℝ) (v : ℕ → Jets)
    (E : Set (States N T n)) : (j : ℕ) → States N T (R.L j).i → ℝ
  | 0 => (R.home ⁻¹' E).indicator (fun _ => 1)
  | j+1 => fun U => ∫ V, chance R d hm ρ v E j V ∂R.reverse d hm ρ v j U

theorem chance_score (R : Route N T n k) (d : ℕ → ℝ) (hm : 0 < μ) (ρ : ℝ) (v : ℕ → Jets)
    (hE : MeasurableSet E) (j : ℕ) : Score (R.chance d hm ρ v E j) := by
  induction j with
  | zero => exact Score.event (R.home_measurable hE)
  | succ j ih => exact ih.average (R.reverse d hm ρ v j)

theorem chance_integral (hm : 0 < μ) (ρ : ℝ) (v : ℕ → Jets)
    (hp : ξ (R.past d) ≠ 0) (hE : MeasurableSet E) (hj : j ≤ R.J) :
    (∫ U, R.chance d hm ρ v E j U ∂R.replay ξ d hm ρ v j) =
    (R.reverseLaw ξ d hm ρ v).real E := by
  induction j with
  | zero =>
    rw [reverseLaw,measureReal_def,Measure.map_apply R.home_measurable hE]
    exact integral_indicator_one (μ := R.replay ξ d hm ρ v 0) (R.home_measurable hE)
  | succ j ih =>
    letI := replay_probability (ρ := ρ) (v := v) hm hp hj
    rw [chance,(R.chance_score d hm ρ v hE j).integral_reverse,← R.sampling ξ d hm ρ v hj]
    exact ih (by omega)

end Tile.Route
end KS
