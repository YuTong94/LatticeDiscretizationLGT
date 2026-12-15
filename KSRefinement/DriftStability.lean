import KSRefinement.RouteError

/-!
# Stability of the non-Gaussian part

For U the cutoff at the starting scale and X the current cutoff,
reserve U^161 / X in the induction. Its difference pays the term
proportional to U^160 / X, even on routes of arbitrary length.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {v Z : R.Conn (j+1)} {w z : R.Axes j → ℝ}

def reserve (U X : ℝ) := U^161 / X

theorem initial_reserve {U C B : ℝ} (hu : 0 < U) (hb : C+1 ≤ B) (hp : 0 ≤ B) :
    C*U^160 + reserve U U ≤ B * drift U U := by
  have he : reserve U U = U^160 := by
    rw [reserve, show (161:ℕ) = 160+1 by decide,pow_succ,mul_div_cancel_right₀ _ hu.ne']
  rw [he,drift,mul_add]
  apply le_add_of_le_of_nonneg _ (mul_nonneg hp (pow_nonneg hu.le _))
  exact (show C*U^160 + U^160 = (C+1)*U^160 by ring).trans_le
    (mul_le_mul_of_nonneg_right hb (pow_nonneg hu.le _))

theorem drift_stability {U X Y M B : ℝ} (h : ScalePair U X) (hy : 0 < Y)
    (hs : Y ≤ shrink * X) (hb : 1 ≤ B) (hm : M ≤ (1-shrink)*U) :
    B * drift U Y + M * price U X + reserve U X ≤
      B * drift U X + reserve U Y := by
  have hx := h.pos
  have hu := h.start
  have hd := sub_nonneg.mpr shrink_lt.le
  have h₁ : M * (U^160 / X) + reserve U X ≤ reserve U Y := by
    have he : reserve U X ≤ shrink * reserve U Y := by
      rw [reserve,reserve,← mul_div_assoc,div_le_div_iff₀ hx hy,mul_comm shrink,mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (pow_nonneg hu.le _)
    have hxy : reserve U X ≤ reserve U Y :=
      div_le_div_of_nonneg_left (pow_nonneg hu.le _) hy
        (hs.trans (mul_le_of_le_one_left hx.le shrink_lt.le))
    calc
      _ ≤ (1-shrink)*U * (U^160 / X) + shrink * reserve U Y :=
        add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) he
      _ = (1-shrink) * reserve U X + shrink * reserve U Y := by
        unfold reserve
        rw [show (161:ℕ) = 160+1 by decide,pow_succ]; ring
      _ ≤ (1-shrink) * reserve U Y + shrink * reserve U Y :=
        add_le_add (mul_le_mul_of_nonneg_left hxy hd) le_rfl
      _ = _ := by ring
  have h₂ : B*Y^3 + M*X^2 ≤ B*X^3 := by
    have h₀ := mul_le_mul_of_nonneg_left (geometric_slack 3 (by decide) hy.le hx.le hs)
      (zero_le_one.trans hb)
    have h₃ := mul_le_mul_of_nonneg_right
      (hm.trans (mul_le_mul_of_nonneg_left h.le hd)) (sq_nonneg X)
    calc
      _ ≤ B * (shrink * X^3) + (1-shrink)*X * X^2 := add_le_add h₀ h₃
      _ ≤ B * (shrink * X^3) + B*((1-shrink)*X * X^2) :=
        add_le_add le_rfl (le_mul_of_one_le_left (by positivity) hb)
      _ = _ := by ring
  unfold drift ScalePair.price
  linarith only [h₁,h₂]

end KS.Tile.Route
