import KSRefinement.RouteQuadraticFamily

/-!
# Cutting the exact reconstruction at a retained level

A band consists of output indices starting at j and strictly below
l. For a quadratic source in that band either input can still be
drawn from a scale at or above l.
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

def band (R : Route N T n k) (j l : ℕ) := univ.filter fun i : Fin R.J => j ≤ i.val ∧ i.val < l

omit [NeZero N] [NeZero T] in
theorem mem_band {i : Fin R.J} : i ∈ R.band j l ↔ j ≤ i.val ∧ i.val < l := by simp [band]

omit [NeZero N] [NeZero T] in
theorem mem_rest {i : Fin R.J} : i ∈ R.band j R.J ↔ j ≤ i.val := by
  rw [mem_band,and_iff_left i.isLt]

theorem accumulate_split (S : Block.Schedule) (hj : j ≤ l) (_hl : l ≤ R.J) (v : R.Increments) :
    R.accumulate S j v = R.propagate S j l (R.accumulate S l v) +
      ∑ i ∈ R.band j l, R.propagate S j i (v i) := by
  rw [accumulate_apply,accumulate_apply,map_sum,band,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : l ≤ i.val
  · rw [ite_eq_left (hj.trans h),ite_eq_left h,ite_eq_right (by omega : ¬ (j ≤ i.val ∧ i.val < l)),
      add_zero,propagate_comp S hj h i.isLt.le]
  rw [ite_eq_right h,map_zero,zero_add]
  simp only [and_iff_left (lt_of_not_ge h)]

theorem input_sum (hA : A.Regular) (ρ : ℝ) (r : Fin R.J) (x : R.Inputs) :
    R.gaussianInput hA ρ r x =
      ∑ p ∈ R.band r R.J, R.gaussianInput hA ρ r (R.projectShell p x) := by
  conv_lhs => rw [← sum_projectShell x,map_sum]
  rw [band,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · rfl
  rename_i hh
  exact input_vanish _ _ (lt_of_not_ge fun h => hh ⟨h,p.isLt⟩) _

theorem pair_part_sum (hA : A.Regular) (ρ : ℝ) (j : ℕ) (r : Fin R.J) (x y : R.Inputs) :
    R.propagate S j r (R.quadraticSource hA ρ r x y) =
      ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J, R.pairPart hA ρ j r p q x y := by
  change R.propagate S j r (R.response hA r (R.gaussianInput hA ρ r x)
    (R.gaussianInput hA ρ r y)) = _
  rw [input_sum hA ρ r x,map_sum,_root_.sum_apply,map_sum,input_sum hA ρ r y]
  apply sum_congr rfl
  intro p _
  rw [map_sum,map_sum]
  rfl

def linearBand (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ) (x : R.Inputs) :=
  ∑ p ∈ R.band j l, R.linearPart hA ρ j p x

def pairBand (R : Route N T n k) (hA : A.Regular) (ρ : ℝ) (j l : ℕ) (x y : R.Inputs) :=
  ∑ r ∈ R.band j l, ∑ p ∈ R.band r R.J, ∑ q ∈ R.band r R.J, R.pairPart hA ρ j r p q x y

theorem gaussian_split (hA : A.Regular) (ρ : ℝ) (hj : j ≤ l) (hl : l ≤ R.J) (x : R.Inputs) :
    R.gaussianField hA ρ j x = R.propagate S j l (R.gaussianField hA ρ l x) +
      R.linearBand hA ρ j l x := by
  apply (accumulate_split S hj hl (R.shells hA ρ x)).trans
  congr 1
  exact sum_congr rfl fun p hp =>
    (show R.linearPart hA ρ j p x = _ from
      (gaussian_single hA ρ j p x).trans (ite_eq_left (mem_band.mp hp).1)).symm

theorem quadratic_split (hA : A.Regular) (ρ : ℝ) (hj : j ≤ l) (hl : l ≤ R.J)
    (x y : R.Inputs) :
    R.quadraticField hA ρ j x y = R.propagate S j l (R.quadraticField hA ρ l x y) +
      R.pairBand hA ρ j l x y := by
  rw [quadratic_sum,quadratic_sum,accumulate_split S hj hl]
  exact congrArg (_ + ·) (sum_congr rfl fun r _ => pair_part_sum hA ρ j r x y)

end KS.Tile.Route
