import KSRefinement.GaugePairRadius

/-!
# Absorbing the finite-volume error in the physical variance

A quarter of the temporal refinement factor fits in all periods.
It grows at least as fast as a constant times the inverse incoming
variance for every allowed stride.
-/
noncomputable section
namespace KS.Tile
open Real Trial Filter
open scoped Classical
variable {N T i j k : ℕ} [NeZero N] [NeZero T] {ρ η L z d t : ℝ}

def drawRadius (j : ℕ) := (2:ℝ)^j/4

theorem drawRadius_pos (j : ℕ) : 0 < drawRadius j := by unfold drawRadius; positivity

theorem drawRadius_fits (N T j : ℕ) [NeZero N] [NeZero T] :
    Box.Fits (N*2^j) (T*2^j) (drawRadius j) := by
  have h (M : ℕ) [NeZero M] : 2 * drawRadius j < ((M*2^j:ℕ):ℝ) := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast NeZero.pos M
    have hp := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2:ℝ)^j)
    push_cast
    unfold drawRadius
    linarith [show 0 < (2:ℝ)^j by positivity]
  exact ⟨h N,h T⟩

def drawLoss (N k : ℕ) (ρ η : ℝ) := 4*N*2^k / (η*ρ)

theorem drawLoss_le (hr : 0 < ρ) (he : 0 < η) (hi : i ≤ j+k) :
    exp (-η * drawRadius j) ≤ drawLoss N k ρ η * localCoupling N ρ i := by
  have hn := NeZero.pos N
  have hx := drawRadius_pos j
  have ha : 0 < η * drawRadius j := by positivity
  have hb := add_one_le_exp (η * drawRadius j)
  rw [neg_mul,exp_neg,← one_div]
  refine (one_div_le_one_div_of_le ha (by linarith only [hb] : η * drawRadius j ≤ exp _)).trans ?_
  have ht : localCoupling N ρ (j+k) ≤ localCoupling N ρ i := by
    rw [localCoupling,localCoupling,mesh,mesh]
    exact div_le_div_of_nonneg_left hr.le (by positivity)
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)))
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by unfold drawLoss; positivity))
  rw [drawLoss,drawRadius,localCoupling,mesh]
  push_cast
  rw [pow_add]
  apply le_of_eq
  field_simp
  ring

def drawCost (N k : ℕ) (ρ η L z : ℝ) := L*(1 + drawLoss N k ρ η + z)

theorem drawCost_nonneg (N k : ℕ) (hr : 0 < ρ) (he : 0 < η) (hl : 0 ≤ L) (hz : 0 < z) :
    0 ≤ drawCost N k ρ η L z := by unfold drawCost drawLoss; positivity

theorem drawCost_le (hr : 0 < ρ) (he : 0 < η) (hl : 0 ≤ L) (hz : 0 < z)
    (hi : i ≤ j+k) (hd : 0 ≤ d) (ht : localCoupling N ρ i ≤ 1) :
    let t := localCoupling N ρ i
    L*(d + exp (-η*drawRadius j) + Shell.radius z t)*t ≤
      drawCost N k ρ η L z * (d + t^(49/100:ℝ))*t := by
  let t := localCoupling N ρ i
  have hp : 0 < t := localCoupling_pos hr _ _
  have h₀ : 0 ≤ drawLoss N k ρ η := by unfold drawLoss; positivity
  have h₁ : t ≤ t^(49/100:ℝ) :=
    (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_ge hp ht (by norm_num))
  have h₂ := (drawLoss_le (N := N) hr he hi).trans (mul_le_mul_of_nonneg_left h₁ h₀)
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [drawCost,mul_assoc L,Shell.radius]
  apply mul_le_mul_of_nonneg_left _ hl
  change d + exp _ + z*t^(49/100:ℝ) ≤ (1+drawLoss N k ρ η+z)*(d+t^(49/100:ℝ))
  linarith only [h₂,mul_nonneg h₀ hd,mul_nonneg hz.le hd,
    show 0 ≤ t^(49/100:ℝ) by positivity]

end KS.Tile
