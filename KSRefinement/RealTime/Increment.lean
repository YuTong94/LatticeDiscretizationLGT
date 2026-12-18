import KSRefinement.RealTime.OffsetCost
import KSRefinement.RealTime.TimeScale

/-!
# Uniform one-loop time increments for the physical spacetime law
-/
noncomputable section
namespace KS.RealTime
open Filter Real MeasureTheory Wilson
set_option synthInstance.maxSize 4096

variable {α : Type} [Finite α] {N T : ℕ} [NeZero N] [NeZero T]
  {p : PhysicalParameters N} (R : p.Trajectory T) (γ : α → Rectangle)

include R in
theorem increment_large :
    ∀ᶠ x : ℝ in atTop, ∀ a, ∀ n s : ℕ, 0 < s*dt p.model T n → x = -log (s*dt p.model T n) →
      (∫ U, increment p.model (γ a) T n s U ∂((p.model.lattice T).laws n).μ) ≤
        2*modulus timeExponent x := by
  refine eventually_all.mpr fun a => ?_
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (R.fine_increments (γ a))
  filter_upwards [time_scale p.model T k₀] with x hx n s hs he
  obtain ⟨k,hk,hn,hm,hstep⟩ := hx n s hs he
  obtain ⟨i,hi,hy,h⟩ := hk₀ k hk
  exact (h n hn s (hstep i hi hy)).trans (mul_le_mul_of_nonneg_left hm zero_le_two)

include R in
/-- Estimate (6) on every level and all sufficiently short positive grid intervals. -/
theorem time_modulus :
    ∃ u₀ : ℝ, 0 < u₀ ∧ u₀ ≤ 1 ∧ TimeModulus p.model γ T 2 timeExponent u₀ := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (increment_large R γ)
  refine ⟨min 1 (exp (-X)),lt_min zero_lt_one (exp_pos _),min_le_left ..,?_⟩
  intro n j hj hu a
  have he := log_le_log hj (hu.trans (min_le_right ..))
  rw [log_exp] at he
  exact hX _ (by linarith : X ≤ -log (j*dt p.model T n)) a n j hj rfl

/-- Normalizing the short interval by β changes only the constant in the exponent. -/
theorem timeExponent_scale {β u : ℝ} (hβ : 0 < β) (hu : 0 < u)
    (h₁ : u ≤ β) (h₂ : u ≤ β⁻¹) :
    modulus timeExponent (-log u) ≤ modulus (timeExponent*timeExponent) (log (β/u)) := by
  have hs := log_nonneg ((one_le_div hu).mpr h₁)
  have he := log_le_log hu h₂
  rw [log_inv] at he
  have hl : (1/2:ℝ)*log (β/u) ≤ -log u := by rw [log_div hβ.ne' hu.ne']; linarith
  have hp := rpow_le_rpow (by positivity) hl kappa_pos.le
  rw [Real.mul_rpow (by norm_num) hs] at hp
  rw [modulus,modulus,exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp timeExponent_pos.le

/-- Equation (6), in the units of the note, at every starting slice. -/
theorem increment_bound (p : PhysicalParameters N) (γ : α → Rectangle) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T], ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧ u₀ ≤ p.β ∧
      ∀ n s : ℕ, let u := s*dt p.model T n
      0 < u → u ≤ u₀ → ∀ a (t : ZMod (T*2^n)),
        (∫ U, |p.model.insertion [γ a] n (U.1 t) -
          p.model.insertion [γ a] n (U.1 (t+s))| ∂((p.model.lattice T).laws n).μ) ≤
            2*exp (-c*(log (p.β/u))^kappa) := by
  filter_upwards [p.short_eventually] with T hT
  intro _
  obtain ⟨R,_⟩ := p.trajectory_exists hT.2 0
  obtain ⟨u₀,hu₀,_,h⟩ := time_modulus R γ
  have hb := p.beta_pos
  refine ⟨timeExponent*timeExponent,min u₀ (min p.β p.β⁻¹),
    mul_pos timeExponent_pos timeExponent_pos,by positivity,(min_le_right ..).trans
      (min_le_left ..),?_⟩
  intro n s u hu hs a t
  obtain ⟨h₀,h'⟩ := le_min_iff.mp hs
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h'
  have hh := (h n s hu h₀ a).trans
    (mul_le_mul_of_nonneg_left (timeExponent_scale hb hu h₁ h₂) zero_le_two)
  rw [← shift_integral _ t (increment_meas p.model (γ a) T n s)] at hh
  simpa only [increment,shift,add_zero,modulus] using hh

end KS.RealTime
