import KSRefinement.TrackingStep

/-!
# Comparing an arbitrary replay event to one joint normal event

The level errors add. Neither the chosen frames nor the quantile
functions are integrated as functions of the coarse input.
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

namespace Tracking

variable (P : R.Tracking H E D)
  (h : R.Steps ξ S.μ ρ A.atRatio (R.heights H) B) (hb : 0 ≤ B)
  (hf : R.FullAfterFirst) (hi : H.first ≤ (R.L R.J).i) (hD : MeasurableSet D)
  (hE : MeasurableSet E)
include h hb hf hi hD hE

theorem dominated (hj : j ≤ R.J) :
    ∀ᵐ U ∂R.replay ξ (R.heights H) S.positive ρ A.atRatio j, Dominated P j U := by
  induction j with
  | zero => exact ae_of_all _ (P.zero hE)
  | succ j ih =>
    have hd := ih (by omega)
    rw [R.sampling ξ _ _ _ _ hj] at hd
    have he := h.exact_endpoint S.positive hb hj
    have hg := Measure.ae_ae_of_ae_comp hd
    have hu := (h.forward_ac S.positive hb hj).ae_le (recovered_forward H hf hi hj)
    filter_upwards [hu,he,hg] with U hU hx hy
    exact P.step hD hE hj hU (hx.and hy)

theorem transfer (hp : ξ (R.past (R.heights H)) ≠ 0)
    (hs : ∀ᵐ U ∂R.replay ξ (R.heights H) S.positive ρ A.atRatio R.J,
      ∀ x, viable E R.J x → P.path R.J U x) :
    (R.reverseLaw ξ (R.heights H) S.positive ρ A.atRatio).real D ≤
      R.joint.real E + R.paid ρ H.z R.J := by
  let ν := R.replay ξ (R.heights H) S.positive ρ A.atRatio R.J
  letI : IsProbabilityMeasure ν := replay_probability S.positive hp le_rfl
  have hm := P.dominated h hb hf hi hD hE le_rfl
  have hs' := R.error_score H hD R.J
  have he : ∀ᵐ U ∂ν, R.errorScore H D R.J U ≤ R.joint.real E + R.paid ρ H.z R.J := by
    filter_upwards [hs,hm] with U hU hd
    have hx (x : R.Inputs) : R.errorScore H D R.J U ≤
        remaining R.normalAt E R.J x + R.paid ρ H.z R.J := by
      by_cases hv : viable E R.J x
      · exact hd x (hU x hv)
      rw [remaining_one R.normalAt le_rfl hv]
      exact (hs'.bound _).trans (le_add_of_nonneg_right (R.paid_nonneg _ _ _))
    have hu := (remaining_score R.normalAt hE R.J).integrable (Measure.pi R.normalAt)
    have hv := integral_mono (integrable_const _) (hu.add (integrable_const _)) hx
    simp only [Pi.add_apply,integral_const,measureReal_univ_eq_one,one_smul] at hv
    rw [integral_add hu (integrable_const _),remaining_integral _ hE,integral_const,
      measureReal_univ_eq_one,one_smul] at hv
    exact hv
  have hv := integral_mono_ae (hs'.integrable ν) (integrable_const _) he
  rw [integral_const,measureReal_univ_eq_one,one_smul] at hv
  exact (chance_integral S.positive ρ A.atRatio hp hD le_rfl).symm.trans_le hv

end Tracking
end KS.Tile.Route
