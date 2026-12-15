import KSRefinement.MaximalRoot
import KSRefinement.SpatialTime

/-!
# Spatial envelopes from signed difference estimates
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]

def Slice (μ : Measure Ω) (k : ℕ) (r : ℝ) (F : Ω → Field N) (b : ℝ) :=
  ∀ l : List (Vertex N), Steps l → l.length ≤ 2 → ∀ z,
    Root μ k (fun x => word l (F x) z) (b / r^l.length)

variable {F : Ω → Field N}

theorem Slice.base (h : Slice μ k r F b) (z : Vertex N) :
    Root μ k (fun x => F x z) b := by
  have he := h [] Steps.nil (by simp) z
  rw [List.length_nil,pow_zero,div_one] at he
  exact he

theorem Slice.scaled (h : Slice μ k r F b) (hr : 0 < r)
    {l : List (Vertex N)} (hl : Steps l) (hn : l.length ≤ 2) (z : Vertex N) :
    Root μ k (fun x => r^l.length * word l (F x) z) b := by
  have he := (h _ hl hn z).scale (pow_nonneg hr.le l.length)
  rwa [mul_div_cancel₀ _ (pow_pos hr _).ne'] at he

theorem Slice.mono (h : Slice μ k r F b) (hr : 0 < r) (hb : b ≤ c) : Slice μ k r F c :=
  fun l hl hn z => (h l hl hn z).mono (div_le_div_of_nonneg_right hb (by positivity))

theorem Slice.plane [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (h : Slice μ k r F b) (hr : 0 < r) (hr' : r ≤ 2)
    (hk : 0 < k) (hc : Continuous F) :
    MeanBound μ (fun x => ‖F x‖^k) ((rowCost k/r)^2 * b^k) := by
  refine plane_bound hk hr hr' hc.measurable
    (fun z => (h.base z).int ((continuous_apply z).comp hc).measurable) ?_ ?_
  · intro i z
    have h₁ := h.scaled hr (Steps.nil.cons (step_axis i)) (by simp) z
    rw [List.length_cons,List.length_nil,pow_one,word,word,mul_one] at h₁
    exact h₁.int ((continuous_const.mul ((continuous_apply z).comp
      ((diff _).continuous.comp hc))).measurable)
  intro z
  have h₂ := h.scaled hr ((Steps.nil.cons (step_axis 1)).cons (step_axis 0)) (by simp) z
  simp only [List.length_cons,List.length_nil,word,mul_one] at h₂
  apply h₂.int
  exact (continuous_const.mul ((continuous_apply z).comp
    ((diff _).continuous.comp ((diff _).continuous.comp hc)))).measurable

theorem Slice.weighted [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (h : Slice μ k r F b) (hr : 0 < r) (hr' : r ≤ 2)
    (hk : 0 < k) (hc : Continuous F) (ha : 0 ≤ a) :
    MeanBound μ (fun x => (a * ‖F x‖)^k) ((rowCost k/r)^2 * (a*b)^k) := by
  have hw := (h.plane hr hr' hk hc).scale_pow ha
  rw [mul_pow a b,mul_left_comm]
  exact hw

end KS.Maximal
