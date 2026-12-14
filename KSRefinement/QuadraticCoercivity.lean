import KSRefinement.PeriodicAssignment

/-!
# Coercivity of the actual rooted Gaussian assignment, equation (D)

The cutoff and the lower coefficient are chosen uniformly over all
blocking factors and all three-dimensional periodic grids.
-/

noncomputable section
namespace KS.SlabTime
open Grid Real

variable {c δ μ : ℝ} {M N T : ℕ} [NeZero M] [NeZero T]

def small (hc : Short c) :=
  min 1 (min (1/(2*Axial.logCost)) (1/(2*(1 + defect hc))))

theorem small_pos (hc : Short c) : 0 < small hc := by
  have := Axial.logCost_pos
  have := defect_nonneg hc
  unfold small
  positivity

theorem small_le (hc : Short c) : small hc ≤ 1 := min_le_left _ _

theorem small_bounds (hc : Short c) (hn : 0 ≤ δ) (hd : δ ≤ small hc) :
    Axial.logCost * δ ≤ 1/2 ∧ defect hc * δ^2 ≤ 1/2 := by
  have h := (le_min_iff.mp hd).2
  have h₁ := (le_div_iff₀ (by have := Axial.logCost_pos; positivity)).mp (le_min_iff.mp h).1
  have h₂ := (le_div_iff₀ (by have := defect_nonneg hc; positivity)).mp (le_min_iff.mp h).2
  refine ⟨by linarith only [h₁],?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one hn (hd.trans (small_le hc)) (by decide :
    (2:ℕ) ≠ 0)) (defect_nonneg hc)).trans (by linarith only [h₂,hn])

theorem coercivity (hc : Short c) (hN : 0 < N) (hn : 0 ≤ δ) (hd : δ ≤ small hc)
    {U : SpaceTime M T} (h : Axial.Regular δ (Grid.lift U)) :
    W U ≤ 2 * directCost c * totalPower N c U := by
  obtain ⟨h₁,h₂⟩ := small_bounds hc hn hd
  linarith only [total_comparison hc hN h hn h₁,mul_le_mul_of_nonneg_right h₂ (W_nonneg U)]

def coerciveRate (c : ℝ) := (2 * directCost c)⁻¹

theorem coerciveRate_pos (hc : 0 < c) : 0 < coerciveRate c :=
  inv_pos.mpr (mul_pos zero_lt_two (directCost_pos hc))

theorem gaussian_coercivity (hc : Short c) (hN : 0 < N) (hm : 0 < μ)
    (hg : μ < exponent c) (hn : 0 ≤ δ) (hd : δ ≤ small hc)
    {U : SpaceTime M T} (h : Axial.Regular δ (Grid.lift U)) :
    coerciveRate c * W U ≤ ∑ z : Point M T,
      Axial.density μ (coefficient hc hN hm hg) (Grid.site z) (Grid.lift U) := by
  simp only [gaussian_value]
  rw [coerciveRate,inv_mul_le_iff₀ (mul_pos zero_lt_two (directCost_pos hc.1))]
  exact coercivity hc hN hn hd h

end KS.SlabTime
