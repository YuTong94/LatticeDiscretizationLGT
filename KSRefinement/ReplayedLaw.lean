import KSRefinement.BackwardRoute

/-!
# Reconstruction on the original microscopic configuration space

The coarse input to the backward kernels is the exact conditioned
terminal law. All their intermediate marginals are obtained by the
raw maps from the reconstructed microscopic field.
-/

noncomputable section
namespace KS.Transport
open MeasureTheory

theorem TwoWay.map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    {ε : ℝ} (h : TwoWay ε μ ν) {p : X → Y} (hp : Measurable p) :
    TwoWay ε (μ.map p) (ν.map p) := ⟨h.left.map hp,h.right.map hp⟩

end KS.Transport

namespace KS.Tile.Route
open MeasureTheory ProbabilityTheory Block Trial Transport
set_option synthInstance.maxSize 2048

variable {N T n k j : ℕ} [NeZero N] [NeZero T] {μ A : ℝ}
    (R : Route N T n k) (ξ : Measure (States N T n)) (d : ℕ → ℝ) (hm : 0 < μ)
    (ρ : ℝ) (v : ℕ → Jets)

def home := Binary.endpoint N T (R.L 0).i n

theorem home_measurable : Measurable R.home := Binary.measurable_endpoint _ _ _ _

theorem home_left : R.home ∘ R.projectTo 0 = id := by
  rw [home,projectTo,R.start]
  exact funext fun U => by simp

theorem home_right : R.projectTo 0 ∘ R.home = id := by
  unfold home projectTo
  rw [R.start]
  exact funext fun U => by simp

def replay (j : ℕ) := (ξ (R.past d))⁻¹ • R.rebuilt ξ d hm ρ v j

def reverseLaw := (R.replay ξ d hm ρ v 0).map R.home

theorem original : (R.full ξ d 0).map R.home = ξ.restrict (R.past d) := by
  rw [full,Measure.map_map R.home_measurable (R.project_measurable _),R.home_left,Measure.map_id]

theorem terminal_law :
    R.replay ξ d hm ρ v R.J = (cond ξ (R.past d)).map (R.projectTo R.J) := by
  rw [replay,terminal_rebuilt,full,ProbabilityTheory.cond,Measure.map_smul _ (R.project_measurable _).aemeasurable]

theorem sampling (hj : j+1 ≤ R.J) :
    R.replay ξ d hm ρ v j = R.reverse d hm ρ v j ∘ₘ R.replay ξ d hm ρ v (j+1) := by
  rw [replay,rebuilt_step _ _ _ _ _ _ hj,replay,Measure.comp_smul]

variable {R ξ d ρ v} [IsFiniteMeasure ξ]

theorem replay_probability (hp : ξ (R.past d) ≠ 0) (hj : j ≤ R.J) :
    IsProbabilityMeasure (R.replay ξ d hm ρ v j) := by
  constructor
  rw [replay,_root_.smul_apply,smul_eq_mul,R.rebuilt_mass ξ d hm ρ v hj,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

theorem reverse_probability (hp : ξ (R.past d) ≠ 0) :
    IsProbabilityMeasure (R.reverseLaw ξ d hm ρ v) := by
  let := replay_probability (ρ := ρ) (v := v) hm hp (Nat.zero_le R.J)
  exact (Measure.isProbabilityMeasure_map_iff R.home_measurable.aemeasurable).2 inferInstance

theorem Steps.marginal (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) (hj : j ≤ R.J) :
    (R.reverseLaw ξ d hm ρ v).map (R.projectTo j) = R.replay ξ d hm ρ v j := by
  induction j with
  | zero =>
    rw [reverseLaw,Measure.map_map (R.project_measurable _) R.home_measurable,
      R.home_right,Measure.map_id]
  | succ j ih =>
    rw [← R.project_step hj,← Measure.map_map (R.step_measurable _) (R.project_measurable _),
      ih (by omega),replay,replay,Measure.map_smul _ (R.step_measurable _).aemeasurable,h.rebuilt_map hm ha hj]

theorem Steps.terminal (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) :
    (R.reverseLaw ξ d hm ρ v).map (R.projectTo R.J) =
      (cond ξ (R.past d)).map (R.projectTo R.J) := by
  rw [h.marginal hm ha le_rfl,terminal_law]

theorem Steps.two_sided (h : R.Steps ξ μ ρ v d A) (ha : 0 ≤ A) :
    TwoWay (A * Real.exp (-2*R.final)) (cond ξ (R.past d)) (R.reverseLaw ξ d hm ρ v) := by
  have hu := ((h.backward hm ha (Nat.zero_le R.J)).smul (ξ (R.past d))⁻¹).map R.home_measurable
  rw [Measure.map_smul _ R.home_measurable.aemeasurable,original] at hu
  refine hu.weaken ?_
  have he : A * Real.exp (-2*R.final) = 2 * R.fee A R.J := by rw [fee,final]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (R.fee_nonneg ha _)) zero_le_two

end KS.Tile.Route
