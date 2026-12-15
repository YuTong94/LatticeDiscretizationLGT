import KSRefinement.RetainedSums
import KSRefinement.LevelRestriction

/-!
# Size of a retained physical field and the interpolated comparison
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

def historySize (R : Route N T n k) (h : Kernels hA k ρ) (D C : ℝ) :=
  R.retainedSize S D C + h.drawLinear + h.drawPair

theorem Controlled.size (hw : R.Controlled hA ρ D C u x) (h : Kernels hA k ρ)
    (hx : x ∉ R.overflow) (hC : 0 ≤ C) (hj : j ≤ R.J) :
    ‖u j‖ ≤ R.historySize h D C * R.spacing j ^ (-(101/200):ℝ) := by
  have he : u j = (R.propagate S j R.J (u R.J) + R.residualBand hA ρ j R.J u x) +
      R.linearBand hA ρ j R.J x + R.pairBand hA ρ j R.J x x := by
    rw [split_field hA ρ hj le_rfl u x]
    abel
  have hp := R.spacing_pos j
  have h₁ := R.spacing_le_one j
  have hr := hw.retained hC j
  have ha : 1 ≤ R.spacing j ^ (-(101/200):ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hp h₁ (by norm_num)
  have hb : R.spacing j ^ (-(1/100):ℝ) ≤ R.spacing j ^ (-(101/200):ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hp h₁ (by norm_num)
  rw [he,historySize,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hr.trans (le_mul_of_one_le_right ((norm_nonneg _).trans hr) ha))
      (linearBand_size h hx _ _)))
    ((pairBand_size h hx _ _).trans (mul_le_mul_of_nonneg_left hb h.drawPair_nn)))

def meshRatio (R : Route N T n k) (i j : ℕ) := 2^((R.L i).i - (R.L j).i)

omit [NeZero N] [NeZero T] in
theorem width_factor (hi : i ≤ j) (hj : j ≤ R.J) :
    R.width i = R.width j * R.meshRatio i j := (Cube.side_factor N (R.span hi hj).1).symm

def retainedError (R : Route N T n k) (h : Kernels hA k ρ) (D C : ℝ) (j l : ℕ) :=
  retainedCost S * R.historySize h D C * R.spacing j * R.spacing l ^ (-(301/200):ℝ)

open SpatialHeat (heat restrict)

theorem Controlled.compare_retained (hw : R.Controlled hA ρ D C u x) (h : Kernels hA k ρ)
    (hx : x ∉ R.overflow) (hC : 0 ≤ C) (hi : i ≤ j) (hj : j ≤ l) (hl : l ≤ R.J)
    (a : Fin 2) (d : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖restrict (R.width j) (R.width i) (R.meshRatio i j)
        (heat (R.width i) t ((R.component i a d).pick (R.propagate S i l (u l)))) -
      heat (R.width j) t ((R.component j a d).pick (R.propagate S j l (u l)))‖ ≤
      R.retainedError h D C j l := by
  have hg := retained_compare S (R.span hj hl).1 (R.span hi (hj.trans hl)).1
    (R.upper (hi.trans (hj.trans hl))) (u l) a d ht
  refine hg.trans ?_
  change retainedCost S * ‖u l‖ * R.side l * R.spacing j ≤ _
  have hp := R.spacing_pos l
  have hq := R.spacing_pos j
  have hc := retainedCost_nonneg S
  have hr := R.side_pos l
  have hs := hw.size h hx hC hl
  refine le_trans (b := retainedCost S * (R.historySize h D C *
    R.spacing l ^ (-(101/200):ℝ)) * R.side l * R.spacing j) (by gcongr) ?_
  apply le_of_eq
  have he : R.spacing l ^ (-(301/200):ℝ) =
      R.spacing l ^ (-(101/200):ℝ) * R.side l := by
    rw [show -(301/200:ℝ) = -(101/200)-1 by norm_num,Real.rpow_sub_one hp.ne',
      div_eq_mul_inv,spacing,inv_inv]
  rw [retainedError,he]
  ring

end KS.Tile.Route
