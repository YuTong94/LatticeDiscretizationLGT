import KSRefinement.TrialRegion
import KSRefinement.TileMoment

/-!
# Partition lower bound and the exponential moment of the trial law
-/

noncomputable section
namespace KS.Trial
open Grid Real Block MeasureTheory

theorem normalize_le {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f g : X → ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, g x * f x ≤ 1) {L : ℝ} (hl : exp (-L) ≤ ∫ x, f x ∂ν) :
    (∫ x, g x ∂normalize ν f) ≤ exp L := by
  have hp := (exp_pos _).trans_le hl
  have hm := (hf.div_const (∫ x, f x ∂ν)).ennreal_ofReal
  rw [normalize,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  by_cases hi : Integrable (fun x => (ENNReal.ofReal (f x / ∫ y, f y ∂ν)).toReal • g x) ν
  · refine (integral_mono hi (integrable_const (exp L)) (fun x => ?_)).trans_eq ?_
    · rw [ENNReal.toReal_ofReal (div_nonneg (hn x) hp.le),smul_eq_mul,div_mul_eq_mul_div,
        div_le_iff₀ hp,mul_comm (f x)]
      rw [exp_neg] at hl
      exact (hb x).trans (by simpa only [mul_inv_cancel₀ (exp_pos L).ne'] using
        mul_le_mul_of_nonneg_left hl (exp_pos L).le)
    simp
  rw [integral_undef hi]
  exact (exp_pos _).le

namespace Control
variable {N T i : ℕ} [NeZero N] [NeZero T] {μ ρ : ℝ} {v : ℕ → Jets}
    (C : Control μ v) {s : Set (States N T i)}

theorem partition (hm : 0 < μ) (hr : 0 < ρ)
    (h : C.threshold ρ ≤ ((N*2^i:ℕ):ℝ)) (hs : Region C.cutoff s) (r : ℕ) :
    exp (-(C.entropy ρ * cells (N*2^i) (T*2^i) * log (2+((N*2^i:ℕ):ℝ)))) ≤
      ∫ U, weight μ ρ i s (v r) U ∂base N T i := by
  have hp : 0 < base N T i s := (tiny_pos _ _).trans_le (measure_mono hs.inside)
  have hf := (prob hm ρ i hs.measurable hp (v r)).2
  have hb (U : States N T i) (hu : U ∈ tiny (N*2^i) (T*2^i)) :
      exp (-(C.ceiling ρ * cells (N*2^i) (T*2^i))) ≤ weight μ ρ i s (v r) U := by
    rw [weight,Set.indicator_of_mem (hs.inside hu),logDensity,mesh]
    exact exp_le_exp.mpr (neg_le_neg (C.upper hr h r hu))
  have h₁ := setIntegral_mono_on (integrable_const _).integrableOn hf.integrable.integrableOn
    (tiny_measurable _ _) hb
  rw [setIntegral_const,smul_eq_mul] at h₁
  refine le_trans ?_ (h₁.trans (setIntegral_le_integral hf.integrable hf.nonneg))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tiny_volume _ _) (exp_pos _).le)
  rw [← exp_add,← neg_add,exp_le_exp,neg_le_neg_iff]
  exact C.pay hr _ _

theorem numerator (hr : 0 < ρ) (h : C.threshold ρ ≤ ((N*2^i:ℕ):ℝ))
    (hs : Region C.cutoff s) (r : ℕ) (U : States N T i) :
    exp (C.slope ρ * ((N*2^i:ℕ):ℝ) * W U) * weight μ ρ i s (v r) U ≤ 1 := by
  by_cases hu : U ∈ s
  · rw [weight,Set.indicator_of_mem hu,logDensity,mesh,← exp_add,exp_le_one_iff,
      ← sub_eq_add_neg,sub_nonpos]
    exact C.lower hr h r (hs.regular U hu)
  simp [weight,hu]

theorem trial_moment (hm : 0 < μ) (hr : 0 < ρ)
    (h : C.threshold ρ ≤ ((N*2^i:ℕ):ℝ)) (hs : Region C.cutoff s) (r : ℕ) :
    (∫ U, exp (C.slope ρ * ((N*2^i:ℕ):ℝ) * W U) ∂law μ ρ i s (v r)) ≤
      exp (C.entropy ρ * cells (N*2^i) (T*2^i) * log (2+((N*2^i:ℕ):ℝ))) := by
  letI : BorelSpace (States N T i) := borel _ _
  refine normalize_le ?_ (fun U => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) U)
    (C.numerator hr h hs r) (C.partition hm hr h hs r)
  exact (logDensity_continuous hm ρ i (v r)).rexp.measurable.indicator hs.measurable

end Control
end KS.Trial
