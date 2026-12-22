import KSRefinement.MaximalTime

/-!
# A moment bound with the constant outside the power

Allowing a nonnegative measurable majorant keeps addition and
subtraction available before measurability of a path is used.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}

structure Root (μ : Measure Ω) (k : ℕ) (f : Ω → ℝ) (b : ℝ) : Prop where
  cost : 0 ≤ b
  cover : ∃ g, MeanBound μ g (b^k) ∧ ∀ x, |f x|^k ≤ g x

theorem Root.int (h : Root μ k f b) (hf : Measurable f) :
    MeanBound μ (fun x => |f x|^k) (b^k) := by
  obtain ⟨g,hg,hle⟩ := h.cover
  exact hg.major ((continuous_abs.measurable.comp hf).pow_const _) (fun _ => by positivity) hle

theorem Root.mono (h : Root μ k f b) (hb : b ≤ c) : Root μ k f c := by
  obtain ⟨g,hg,hle⟩ := h.cover
  exact ⟨h.cost.trans hb,g,hg.mono (pow_le_pow_left₀ h.cost hb _),hle⟩

theorem Root.neg (h : Root μ k f b) : Root μ k (fun x => -f x) b := by
  obtain ⟨g,hg,hle⟩ := h.cover
  exact ⟨h.cost,g,hg,fun x => by simpa only [abs_neg] using hle x⟩

theorem Root.scale (h : Root μ k f b) (ha : 0 ≤ a) :
    Root μ k (fun x => a * f x) (a*b) := by
  obtain ⟨g,hg,hle⟩ := h.cover
  refine ⟨mul_nonneg ha h.cost,fun x => a^k * g x,?_,?_⟩
  · rw [mul_pow]
    exact hg.scale (by positivity)
  intro x
  rw [abs_mul,abs_of_nonneg ha,mul_pow]
  exact mul_le_mul_of_nonneg_left (hle x) (by positivity)

theorem Root.add (hf : Root μ k f b) (hg : Root μ k g b) (hk : 0 < k) :
    Root μ k (fun x => f x + g x) (4*b) := by
  obtain ⟨F,hF,hf'⟩ := hf.cover
  obtain ⟨G,hG,hg'⟩ := hg.cover
  refine ⟨mul_nonneg (by norm_num) hf.cost,fun x => 2^k * (F x + G x),
    ((hF.add hG).scale (by positivity)).mono ?_,?_⟩
  · have h₂ : (2:ℝ) ≤ 2^k := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k from hk)
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_assoc]
    rw [← two_mul (b^k)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hf.cost _)) (by positivity)
  intro x
  have hmax : |f x+g x| ≤ 2 * max |f x| |g x| :=
    (abs_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))
  refine (pow_le_pow_left₀ (abs_nonneg _) hmax _).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |f x| |g x| with h|h
  · rw [max_eq_right h]
    exact (hg' x).trans (le_add_of_nonneg_left (hF.nn _))
  rw [max_eq_left h]
  exact (hf' x).trans (le_add_of_nonneg_right (hG.nn _))

end KS.Maximal

namespace KS.Tile.Route
open KS.Maximal
variable {N T n k m : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {f : R.Inputs → ℝ} {C : ℝ}

theorem Moment.root (h : R.Moment f m C) : Root R.joint (2*m) f C :=
  ⟨h.1,_,h.budget.abs_pow,fun _ => le_rfl⟩

end KS.Tile.Route
