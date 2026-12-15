import KSRefinement.AveragingGain

/-!
# Scale sums for the linear and quadratic parts of a band

Taking the exponent η near zero gives a bound on the full quadratic
field. Taking η = 1/2 retains the additional decay below a cut.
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
def atten (R : Route N T n k) (U : ℝ) (j : ℕ) :=
  R.strength j * gain (R.spacing j) U

omit [NeZero T] in
theorem atten_nonneg (R : Route N T n k) (hu : 0 < U) (i : ℕ) : 0 ≤ R.atten U i :=
  mul_nonneg (R.strength_pos _).le (gain_nonneg (R.spacing_pos _).le hu)

omit [NeZero T] in
theorem atten_full (R : Route N T n k) (hu : 0 < U) (j l : ℕ) :
    ∑ p ∈ R.band j l, R.atten U p ≤ gainCost (1/2) * U ^ (-(1/2):ℝ) := by
  simp only [atten,strength_eq]
  exact R.gain_sum _ (by norm_num) (by norm_num) hu

omit [NeZero T] in
theorem atten_fine (hu : 0 < U) (hl : l ≤ R.J) (j : ℕ) :
    ∑ p ∈ R.band j l, R.atten U p ≤ series (1/2) * R.spacing l ^ (1/2:ℝ) / U := by
  simp only [atten,strength_eq]
  apply (sum_le_sum (s := R.band j l) fun p _ => gain_cancel (R.spacing_pos p) U (1/2)).trans
  rw [← sum_div,show (1:ℝ)-1/2 = 1/2 by norm_num]
  exact div_le_div_of_nonneg_right (band_power (by norm_num) hl j) hu.le

omit [NeZero T] in
theorem atten_raw (R : Route N T n k) (U : ℝ) (j l : ℕ) :
    ∑ p ∈ R.band j l, R.atten U p ≤ gainCost (1/2) * R.strength j := by
  apply (sum_le_sum (s := R.band j l) fun p _ => mul_le_of_le_one_right
    (R.strength_pos p).le (gain_le (R.spacing p) U)).trans
  exact (R.strength_sum j l).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (series_pos (by norm_num)).le) (R.strength_pos _).le)

def pairCost := gainCost (1/2) * series (1/2)
theorem pairCost_pos : 0 < pairCost :=
  mul_pos (gainCost_pos (by norm_num) (by norm_num)) (series_pos (by norm_num))

omit [NeZero T] in
theorem pair_strength (R : Route N T n k) (i : ℕ) :
    R.spacing i * R.strength i = R.spacing i ^ (1/2:ℝ) := by
  rw [strength_eq,mul_comm,← rpow_add_one (R.spacing_pos i).ne',show -(1/2:ℝ)+1=1/2 by norm_num]

omit [NeZero T] in
theorem pair_at (r : Fin R.J) (hu : 0 < U) (hη : 0 < η) (he : η ≤ 1/2) :
    (∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J,
      R.spacing r * R.atten U p * R.strength q) ≤
      pairCost * (R.spacing r ^ η / U ^ η) := by
  have ht := R.spacing_pos r
  have hg := R.strength_pos r
  have hs := R.strength_sum r R.J
  have hh := R.atten_nonneg hu
  simp only [← mul_sum,← sum_mul]
  apply (mul_le_mul_of_nonneg_left hs (by
    exact mul_nonneg ht.le (sum_nonneg fun i _ => hh i))).trans
  have h₁ := series_pos (show (0:ℝ) < 1/2 by norm_num)
  rcases le_total U (R.spacing r) with h|h
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (R.atten_raw U r R.J) ht.le) (mul_nonneg h₁.le hg.le)).trans
    apply le_trans _ (le_mul_of_one_le_right pairCost_pos.le
      ((one_le_div (rpow_pos_of_pos hu η)).mpr (rpow_le_rpow hu.le h hη.le)))
    apply le_of_eq
    calc
      _ = pairCost * (R.spacing r * R.strength r ^ 2) := by unfold pairCost; ring
      _ = pairCost := by rw [strength_sq,mul_inv_cancel₀ ht.ne',mul_one]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (R.atten_full hu r R.J) ht.le) (mul_nonneg h₁.le hg.le)).trans
  have h₂ := rpow_le_rpow_of_exponent_ge (div_pos ht hu) ((div_le_one hu).mpr h) he
  rw [div_rpow ht.le hu.le,div_rpow ht.le hu.le] at h₂
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ pairCost_pos.le)
  rw [← pair_strength,rpow_neg hu.le,pairCost]
  exact le_of_eq (by ring)

omit [NeZero T] in
theorem pair_series (hu : 0 < U) (hη : 0 < η) (he : η ≤ 1/2) (hl : l ≤ R.J) (j : ℕ) :
    (∑ r ∈ R.band j l, ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J,
      R.spacing r * R.atten U p * R.strength q) ≤
      pairCost * series η * (R.spacing l ^ η / U ^ η) := by
  apply (sum_le_sum (s := R.band j l) fun r _ => pair_at r hu hη he).trans
  rw [← mul_sum,← sum_div]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (band_power hη hl j)
    (rpow_pos_of_pos hu η).le) pairCost_pos.le).trans_eq (by ring)

end KS.Tile.Route
