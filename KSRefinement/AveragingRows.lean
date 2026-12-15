import KSRefinement.QuadraticMoments

/-!
# Absolute sums for spatial averaging

Rows are indexed by outputs and columns by input coordinates.
For a heat average of a shell, the minimum of two entry estimates
recovers both the unsmoothed bound and the averaging gain.
-/
noncomputable section
namespace KS.Reconstruction.Averaging
open Finset Real
open scoped Classical
variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
  {F : X → Y → ℝ} {G : Y → Z → ℝ} {r s c d a b : ℝ}

def Rows (F : X → Y → ℝ) (r : ℝ) := ∀ x, ∑ y, |F x y| ≤ r
def Cols (F : X → Y → ℝ) (c : ℝ) := ∀ y, ∑ x, |F x y| ≤ c
def MaxEntry (F : X → Y → ℝ) (a : ℝ) := ∀ x y, |F x y| ≤ a

def compose (F : X → Y → ℝ) (G : Y → Z → ℝ) (x : X) (z : Z) := ∑ y, F x y * G y z

omit [Fintype X] [Fintype Z] in
theorem compose_le (F : X → Y → ℝ) (G : Y → Z → ℝ) (x : X) (z : Z) :
    |compose F G x z| ≤ ∑ y, |F x y| * |G y z| := by
  simpa only [compose,abs_mul] using abs_sum_le_sum_abs (fun y => F x y * G y z) univ

omit [Fintype X] in
theorem Rows.compose (h : Rows F r) (g : Rows G s) (hs : 0 ≤ s) :
    Rows (compose F G) (r*s) := by
  intro x
  apply (sum_le_sum (fun z _ => compose_le F G x z)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h x) hs)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (g y) (abs_nonneg _)

omit [Fintype Z] in
theorem Cols.compose (h : Cols F c) (g : Cols G d) (hc : 0 ≤ c) :
    Cols (compose F G) (c*d) := by
  intro z
  apply (sum_le_sum (fun x _ => compose_le F G x z)).trans
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g z) hc)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h y) (abs_nonneg _)

omit [Fintype X] in
theorem Rows.maxEntry (h : Rows F r) : MaxEntry F r :=
  fun x y => (single_le_sum (f := fun j => |F x j|) (fun _ _ => abs_nonneg _) (mem_univ y)).trans (h x)

omit [Fintype X] [Fintype Z] in
theorem MaxEntry.left (h : MaxEntry F a) (g : Cols G d) (ha : 0 ≤ a) :
    MaxEntry (compose F G) (a*d) := by
  intro x z
  apply (compose_le F G x z).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (g z) ha)
  rw [mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h x y) (abs_nonneg _)

omit [Fintype X] [Fintype Z] in
theorem MaxEntry.right (h : Rows F r) (g : MaxEntry G b) (hb : 0 ≤ b) :
    MaxEntry (compose F G) (r*b) := by
  intro x z
  apply (compose_le F G x z).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h x) hb)
  rw [sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (g y z) (abs_nonneg _)

omit [Fintype X] in
theorem Rows.squares (h : Rows F r) (he : MaxEntry F a) (ha : 0 ≤ a) (x : X) :
    Shell.squares (F x) ≤ r*a := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (h x) ha)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (he x y) (abs_nonneg _)

omit [Fintype X] in
theorem averaged_squares (h : Rows F r) (he : MaxEntry F a) (g : Rows G s) (gc : Cols G d)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hs : 0 ≤ s) (hd : 0 ≤ d) (x : X) :
    Shell.squares (compose F G x) ≤ (r*s)*min (r*s) (a*d) := by
  apply (h.compose g hs).squares _ (by positivity)
  exact fun y z => le_min ((h.compose g hs).maxEntry y z) (he.left gc ha y z)

end KS.Reconstruction.Averaging
