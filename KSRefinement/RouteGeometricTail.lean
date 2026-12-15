import KSRefinement.RouteGeometric

/-!
# Summation in both directions and the T3 contribution below a cut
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
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {a b α η U V H : ℝ} {u : R.Fields}

theorem ratio_inverse (ha : 0 < α) (hp : 0 < a) (h : 2*a ≤ b) :
    b^(-α) ≤ (2:ℝ)^(-α) * a^(-α) := by
  rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
  exact rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr ha.le)

omit [NeZero T] in
theorem geometric_negative {s : Finset (Fin R.J)} (ha : 0 < α) (hc : 0 ≤ C)
    (h : ∀ i ∈ s, R.spacing i ^ (-α) ≤ C) :
    ∑ i ∈ s, R.spacing i ^ (-α) ≤ series α * C := by
  rw [series,le_inv_mul_iff₀ (sub_pos.mpr (ratio_lt ha))]
  refine separated_sum (by positivity) hc
    (fun i _ => rpow_nonneg (R.spacing_pos _).le _) h ?_
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hj|hi
  · exact Or.inr (ratio_inverse ha (R.spacing_pos _)
      (spacing_double hj j.isLt.le))
  exact Or.inl (ratio_inverse ha (R.spacing_pos _)
    (spacing_double hi i.isLt.le))

omit [NeZero T] in
theorem band_inverse (R : Route N T n k) (ha : 0 < α) (j l : ℕ) :
    ∑ i ∈ R.band j l, R.spacing i ^ (-α) ≤ series α * R.spacing j ^ (-α) :=
  geometric_negative ha (rpow_nonneg (R.spacing_pos _).le _) fun i hi =>
    rpow_le_rpow_of_nonpos (R.spacing_pos _) (spacing_mono (mem_band.mp hi).1 i.isLt.le)
      (neg_nonpos.mpr ha.le)

omit [NeZero T] in
theorem strength_eq (R : Route N T n k) (i : ℕ) :
    R.strength i = R.spacing i ^ (-(1/2):ℝ) := by
  rw [strength,rpow_neg (R.spacing_pos _).le,Real.sqrt_eq_rpow]

omit [NeZero T] in
theorem strength_sum (R : Route N T n k) (j l : ℕ) :
    ∑ i ∈ R.band j l, R.strength i ≤ series (1/2) * R.strength j := by
  simp only [strength_eq]
  exact R.band_inverse (by norm_num) j l

theorem Controlled.residual_le (h : R.Controlled hA ρ D C u x) (hc : 0 ≤ C)
    (hl : l ≤ R.J) (j : ℕ) :
    ‖R.residualBand hA ρ j l u x‖ ≤
      (interpCost S * series (47/100) * C) * R.spacing R.J ^ (-12/5:ℝ) *
        R.spacing l ^ (47/100:ℝ) := by
  have h₁ := h.residual_sum j l
  have hp := interpCost_nonneg S
  have hs := R.spacing_pos R.J
  exact (h₁.trans (mul_le_mul_of_nonneg_left
    (band_power (by norm_num) hl j) (by positivity))).trans_eq (by ring)

end KS.Tile.Route
