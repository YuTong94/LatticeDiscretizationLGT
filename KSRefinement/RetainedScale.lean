import KSRefinement.RetainedHistory

/-!
# A retained level within one group of the desired mesh

The comparison time and the choice of retained mesh both depend
only on the coarser observation spacing.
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

structure CutLevel (R : Route N T n k) (j l : ℕ) : Prop where
  lower : j ≤ l
  upper : l ≤ R.J
  fine : R.spacing j^(2/5:ℝ) ≤ R.spacing l
  coarse : R.spacing l ≤ 2^k * R.spacing j^(2/5:ℝ)

omit [NeZero T] in
theorem find_cut (hj : j ≤ R.J) (hh : R.spacing j^(2/5:ℝ) ≤ R.spacing R.J) :
    ∃ l, R.CutLevel j l := by
  let P := fun l => j ≤ l ∧ R.spacing j^(2/5:ℝ) ≤ R.spacing l
  have hp : P R.J := ⟨hj,hh⟩
  have hex : ∃ l, P l := ⟨_,hp⟩
  obtain ⟨hl,hr⟩ := Nat.find_spec hex
  have he := Nat.find_min' hex hp
  refine ⟨Nat.find hex,hl,he,hr,?_⟩
  rcases hl.eq_or_lt with heq|hlt
  · rw [← heq]
    refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_nonneg (R.spacing_pos j).le (2/5))
       (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (R.spacing_pos _) (R.spacing_le_one _) (by norm_num))
  have hp' : Nat.find hex - 1 < R.J := by omega
  have hn : ¬ P (Nat.find hex - 1) := Nat.find_min hex (by omega)
  have ht : R.spacing (Nat.find hex - 1) < R.spacing j^(2/5:ℝ) :=
    lt_of_not_ge fun h => hn ⟨by omega,h⟩
  have hh' := parent_spacing (R := R) ⟨_,hp'⟩
  dsimp only at hh'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_left ht.le (by positivity))

omit [NeZero T] in
theorem cut_of_level (hj : j ≤ R.J) (hy : 3*R.final ≤ level N (R.L j).i) :
    ∃ l, R.CutLevel j l := by
  apply find_cut hj
  rw [spacing,spacing,R.exponential,R.exponential,← Real.exp_neg,← Real.exp_neg,
    ← Real.exp_mul,Real.exp_le_exp]
  change -(level N (R.L j).i) * (2/5) ≤ -R.final
  have hn : 0 ≤ R.final := Trial.nonneg _ _
  linarith

def matchTime (R : Route N T n k) (j : ℕ) := R.spacing j^(1/10:ℝ)

omit [NeZero T] in
theorem matchTime_mem (R : Route N T n k) (j : ℕ) :
    R.matchTime j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg (R.spacing_pos _).le _,
    Real.rpow_le_one (R.spacing_pos _).le (R.spacing_le_one _) (by norm_num)⟩

omit [NeZero T] in
theorem match_length (R : Route N T n k) (i j : ℕ) :
    R.spacing j^(1/20:ℝ) ≤ SpatialHeat.length (R.width i) (R.matchTime j) := by
  have hp := R.spacing_pos j
  have hu := (R.matchTime_mem j).1
  apply (sq_le_sq₀ (by positivity) (SpatialHeat.length_pos _ hu).le).mp
  rw [SpatialHeat.length_sq _ hu,← Real.rpow_mul_natCast hp.le,
    show (1/20:ℝ)*((2:ℕ):ℝ) = 1/10 by norm_num]
  exact le_add_of_nonneg_right (sq_nonneg _)

end KS.Tile.Route
