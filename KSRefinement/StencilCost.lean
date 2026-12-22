import KSRefinement.MatchUniform
import KSRefinement.HeatPhysicalProduct

/-!
# Common cost for the six linear estimates, the quadratic terms and matching
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset Averaging SpatialHeat KS.Maximal
variable {h : Kernels hA k ρ} {m : ℕ} {η α u b : ℝ} {e : R.Readout j}
variable {f : R.Readout j} {a₁ a₂ : List (R.Plane j)}
variable {w : R.Fields} {C D : ℝ}
variable {B F H : ℝ} {I : Type} [Fintype I]

def Kernels.stencilCost (h : Kernels hA k ρ) (D C : ℝ) :=
  1 + h.matchCap D C + heatPrice h.gaussianCost * 302 +
    (heatPrice (h.pairHeatCost (1/50))*302 + 6*retainedCap S D C) + h.bracketPrice*302

structure StencilCost (R : Route N T n k) (h : Kernels hA k ρ) (D C F : ℝ) : Prop where
  one : 1 ≤ F
  match_bound : h.matchCap D C * R.amplitude ≤ F
  normal : h.normalSize R.order ≤ F
  correction : R.correctionSize h R.order D C ≤ F
  positive : 0 ≤ R.correctionSize h R.order D C
  price : h.bracketPrice * R.order ≤ F

theorem Kernels.stencilCost_le (h : Kernels hA k ρ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    1 ≤ h.stencilCost D C ∧ h.matchCap D C ≤ h.stencilCost D C ∧
    heatPrice h.gaussianCost * 302 ≤ h.stencilCost D C ∧
    heatPrice (h.pairHeatCost (1/50))*302 + 6*retainedCap S D C ≤ h.stencilCost D C ∧
    h.bracketPrice * 302 ≤ h.stencilCost D C := by
  have ha := h.matchCap_nn hD hC
  have hb := heatPrice_pos h.gaussianCost
  have hc := heatPrice_pos (h.pairHeatCost (1/50))
  have hd := retainedCap_nn S hD hC
  have he := h.bracketPrice_pos
  unfold stencilCost
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

omit [NeZero T] in
theorem stencilCost_bound (R : Route N T n k) (h : Kernels hA k ρ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    R.StencilCost h D C (h.stencilCost D C * R.amplitude) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.stencilCost_le hD hC
  have ha := R.amplitude_pos
  have hb := heatPrice_pos (h.pairHeatCost (1/50))
  refine ⟨one_le_mul_of_one_le_of_one_le h₁ R.amplitude_one,
    mul_le_mul_of_nonneg_right h₂ ha.le,?_,?_,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ ha.le)
    rw [Kernels.normalSize,mul_assoc]
    exact mul_le_mul_of_nonneg_left R.order_amplitude (heatPrice_pos _).le
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₄ ha.le)
    rw [correctionSize,add_mul,mul_assoc _ 302,mul_assoc 6 _ R.amplitude]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (R.retainedSize_bound S hD hC) (by norm_num : (0:ℝ) ≤ 6))
    refine le_trans (mul_le_of_le_one_right (by positivity)
      (rpow_le_one (R.spacing_pos R.J).le (R.spacing_le_one R.J) (by norm_num : (0:ℝ) ≤ 1/50))) ?_
    exact mul_le_mul_of_nonneg_left R.order_amplitude hb.le
  · have := R.retainedSize_nn S hD hC
    have := R.spacing_pos R.J
    unfold correctionSize
    positivity
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₅ ha.le)
    rw [mul_assoc h.bracketPrice 302]
    exact mul_le_mul_of_nonneg_left R.order_amplitude h.bracketPrice_pos.le


omit [NeZero N] [NeZero T] in
theorem Kernels.normalSize_nn (h : Kernels hA k ρ) (m : ℕ) : 0 ≤ h.normalSize m :=
  mul_nonneg (heatPrice_pos _).le (Nat.cast_nonneg _)

omit [NeZero N] [NeZero T] in
theorem StencilCost.full (he : R.StencilCost h D C F) : R.fullSize h R.order D C ≤ 3*F := by
  unfold fullSize
  linarith only [he.normal,he.correction]

omit [NeZero N] [NeZero T] in
theorem StencilCost.bracket (he : R.StencilCost h D C F) :
    h.bracketBudget R.order ≤ (3*F)^2 := by
  have h₁ := he.one
  have h₂ := mul_le_mul he.normal he.normal (h.normalSize_nn R.order) (zero_le_one.trans h₁)
  change 2*(h.normalSize R.order * h.normalSize R.order) + h.bracketPrice * R.order ≤ _
  nlinarith only [he.price,h₂,le_self_pow₀ h₁ (by decide : 2 ≠ 0),sq_nonneg F]

omit [NeZero N] [NeZero T] in
theorem StencilCost.mixed (he : R.StencilCost h D C F) :
    0 ≤ R.mixedSize h R.order D C ∧ 2*R.mixedSize h R.order D C ≤ (3*F)^2 := by
  have ha := h.normalSize_nn R.order
  have hb := he.positive
  have hc := add_nonneg ha (mul_nonneg zero_le_two hb)
  have hf := zero_le_one.trans he.one
  have h₁ := mul_le_mul he.correction he.full hc hf
  have h₂ := mul_le_mul he.normal he.correction hb hf
  unfold mixedSize
  exact ⟨add_nonneg (mul_nonneg hb hc) (mul_nonneg ha hb),
    by nlinarith only [h₁,h₂,sq_nonneg F]⟩

end KS.Tile.Route
