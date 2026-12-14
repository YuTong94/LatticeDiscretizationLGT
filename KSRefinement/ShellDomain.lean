import KSRefinement.ShellBoxes
import KSRefinement.ShellFreeEnergy

/-!
# Comparing the regular and extended shell integrals

The same integral on the overlap is evaluated in two coordinate systems.
In the original variables the removed factor is an auxiliary Gaussian
probability. In the final variables it is a tilted Gaussian probability.
Product lower bounds on both sides suffice even for large dimension.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

variable {X : Type} [MeasurableSpace X] {J K : Type} [Fintype J] [Fintype K]
    {M : Measure X} {t : ℝ≥0} {V : Row J → ℝ} {s : Set (Row J)} {b : Set (Row K)}
    {g : Row J → X} {D R Q a : ℝ}

theorem Bounded.set_weight {μ : Measure X} [IsProbabilityMeasure μ] {W : X → ℝ}
    (hw : Bounded W) (u : ℝ) {E : Set X} (he : MeasurableSet E) :
    (∫ x in E, weight W u x ∂μ) = Z μ W u * (tilt μ W u).real E := by
  rw [← integral_indicator_one he,hw.tilt_integral,mul_div_cancel₀ _ (hw.Z_pos μ u).ne',
    ← integral_indicator he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases h : x ∈ E <;> simp [h]

/-- The change-of-variables identity for the part of the original
integral retained after restricting the auxiliary Gaussian to b.
The function g recovers the original configuration. -/
structure Overlap (M : Measure X) (t : ℝ≥0) (V : Row J → ℝ)
    (s : Set (Row J)) (b : Set (Row K)) (g : Row J → X) : Prop where
  image : MeasurableSet s
  aux : MeasurableSet b
  read : Measurable g
  change : ∀ E, MeasurableSet E → M.real E * (law K t).real b =
    ∫ x in s ∩ g ⁻¹' E, weight V 1 x ∂law J t

namespace Overlap
variable (h : Overlap M t V s b g)
include h

theorem event (hm : Bounded V) (E : Set X) (he : MeasurableSet E) :
    M.real E * (law K t).real b = Z (law J t) V 1 * (tilt (law J t) V 1).real (s ∩ g ⁻¹' E) :=
  (h.change E he).trans (hm.set_weight 1 (h.image.inter (h.read he)))

theorem total (hm : Bounded V) :
    M.real univ * (law K t).real b = Z (law J t) V 1 * (tilt (law J t) V 1).real s := by
  simpa using h.event hm univ MeasurableSet.univ

theorem masses [DecidableEq J] (hm : Bounded V) (hv : Differentiable ℝ V)
    (hs : Slope V D) (hd : 0 ≤ D) (ht : t ≠ 0) (ha : 0 ≤ a) (he : exit a ≤ 1/2)
    (hr : √(t:ℝ) * a + D*t ≤ R) (hq : √(t:ℝ) * a ≤ Q)
    (hi : box J R ⊆ s) (hj : box K Q ⊆ b) :
    exp (-(2 * exit a * Fintype.card J)) ≤ (tilt (law J t) V 1).real s ∧
    exp (-(2 * exit a * Fintype.card K)) ≤ (law K t).real b ∧ 0 < M.real univ := by
  letI := hm.prob (law J t) 1
  have h₁ := (tilted_box hm hv hs hd (right_mem_Icc.mpr zero_le_one) ha he ht hr).trans
    (measureReal_mono hi)
  have h₂ := (law_box K ha he ht hq).trans (measureReal_mono hj)
  refine ⟨h₁,h₂,pos_of_mul_pos_left (b := (law K t).real b) ?_ measureReal_nonneg⟩
  rw [h.total hm]
  exact mul_pos (hm.Z_pos _ _) ((exp_pos _).trans_le h₁)

theorem log_error [DecidableEq J] (hm : Bounded V) (hv : Differentiable ℝ V)
    (hs : Slope V D) (hd : 0 ≤ D) (ht : t ≠ 0) (ha : 0 ≤ a) (he : exit a ≤ 1/2)
    (hr : √(t:ℝ) * a + D*t ≤ R) (hq : √(t:ℝ) * a ≤ Q)
    (hi : box J R ⊆ s) (hj : box K Q ⊆ b) :
    |(-log (M.real univ)) - (-log (Z (law J t) V 1))| ≤
      2 * exit a * max (Fintype.card J : ℝ) (Fintype.card K : ℝ) := by
  obtain ⟨h₁,h₂,h₀⟩ := h.masses hm hv hs hd ht ha he hr hq hi hj
  letI := hm.prob (law J t) 1
  have h₁' := (exp_pos _).trans_le h₁
  have h₂' := (exp_pos _).trans_le h₂
  have eq := congrArg log (h.total hm)
  rw [log_mul h₀.ne' h₂'.ne', log_mul (hm.Z_pos _ _).ne' h₁'.ne'] at eq
  have hu := (le_log_iff_exp_le h₁').mpr h₁
  have hl := (le_log_iff_exp_le h₂').mpr h₂
  have hh := mul_nonneg zero_le_two (exit_pos a).le
  have hJ := mul_le_mul_of_nonneg_left
    (le_max_left (Fintype.card J:ℝ) (Fintype.card K:ℝ)) hh
  have hK := mul_le_mul_of_nonneg_left
    (le_max_right (Fintype.card J:ℝ) (Fintype.card K:ℝ)) hh
  rw [abs_le]
  constructor
  · linarith only [eq,hl,hK,log_nonpos h₁'.le measureReal_le_one]
  · linarith only [eq,hu,hJ,log_nonpos h₂'.le measureReal_le_one]

end Overlap
end KS.Shell
