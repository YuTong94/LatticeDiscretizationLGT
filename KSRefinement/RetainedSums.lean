import KSRefinement.RetainedDraws

/-!
# Absolute summation of the shell contributions on bounded draws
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
variable {u : R.Fields} {α : ℝ}

omit [NeZero T] in
theorem draw_scale (R : Route N T n k) (j : ℕ) :
    R.strength j * R.limit j = R.spacing j ^ (-(101/200):ℝ) := by
  rw [strength_eq,limit,← Real.rpow_add (R.spacing_pos _)]
  norm_num

def Kernels.drawLinear (h : Kernels hA k ρ) := h.linear * series (101/200)
def Kernels.drawSecond (h : Kernels hA k ρ) := h.second * series (101/200)^2
def Kernels.drawPair (h : Kernels hA k ρ) := h.drawSecond * series (1/100)

theorem Kernels.drawLinear_nn (h : Kernels hA k ρ) : 0 ≤ h.drawLinear :=
  mul_nonneg h.linear_nonneg (series_pos (by norm_num)).le

theorem Kernels.drawSecond_nn (h : Kernels hA k ρ) : 0 ≤ h.drawSecond :=
  mul_nonneg h.second_nonneg (sq_nonneg _)

theorem Kernels.drawPair_nn (h : Kernels hA k ρ) : 0 ≤ h.drawPair :=
  mul_nonneg h.drawSecond_nn (series_pos (by norm_num)).le

theorem linearBand_size (h : Kernels hA k ρ) (hx : x ∉ R.overflow) (j l : ℕ) :
    ‖R.linearBand hA ρ j l x‖ ≤ h.drawLinear * R.spacing j ^ (-(101/200):ℝ) := by
  rw [linearBand,Kernels.drawLinear,mul_assoc]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.band_inverse (by norm_num) j l)
    h.linear_nonneg)
  rw [mul_sum]
  refine sum_le_sum fun p _ => (part_size h hx j p).trans_eq ?_
  rw [mul_assoc,draw_scale]

theorem pair_outer_size (h : Kernels hA k ρ) (hx : x ∉ R.overflow) (hj : j ≤ r.val) :
    ‖∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J, R.pairPart hA ρ j r p q x x‖ ≤
      h.drawSecond * R.spacing r ^ (-(1/100):ℝ) := by
  let g := fun p : Fin R.J => R.strength p * R.limit p
  have he : (∑ p ∈ R.band r R.J, g p) ≤ series (101/200) * R.spacing r ^ (-(101/200):ℝ) := by
    simp only [g,draw_scale]
    exact R.band_inverse (by norm_num) _ _
  have hs := R.spacing_pos r
  have hn : 0 ≤ ∑ p ∈ R.band r R.J, g p :=
    sum_nonneg fun p _ => mul_nonneg (R.strength_pos _).le (R.limit_pos _).le
  refine le_trans (b := h.second * R.spacing r * (∑ p ∈ R.band r R.J, g p)^2) ?_ ?_
  · rw [sq,sum_mul_sum,mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun p _ => ?_)
    rw [mul_sum]
    refine (norm_sum_le ..).trans (sum_le_sum fun q _ => ?_)
    exact (pair_size h hx hj p q).trans_eq (by unfold g; ring)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he 2)
    (mul_nonneg h.second_nonneg hs.le)).trans_eq ?_
  have hw : R.spacing r * (R.spacing r ^ (-(101/200):ℝ))^2 =
      R.spacing r ^ (-(1/100):ℝ) := by
    rw [← Real.rpow_mul_natCast hs.le,mul_comm,← Real.rpow_add_one hs.ne']
    norm_num
  rw [mul_pow,← hw,Kernels.drawSecond]
  ring

theorem pairBand_size (h : Kernels hA k ρ) (hx : x ∉ R.overflow) (j l : ℕ) :
    ‖R.pairBand hA ρ j l x x‖ ≤ h.drawPair * R.spacing j ^ (-(1/100):ℝ) := by
  rw [pairBand,Kernels.drawPair,mul_assoc]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.band_inverse (by norm_num) j l)
    h.drawSecond_nn)
  rw [mul_sum]
  exact sum_le_sum fun r hr => pair_outer_size h hx (mem_band.mp hr).1

end KS.Tile.Route
