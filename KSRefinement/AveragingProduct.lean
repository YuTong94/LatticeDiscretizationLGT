import KSRefinement.AveragingRows

/-!
# A second average after a product of two linear forms

The indices of the two arrays can overlap. The ordered coefficient
array has a column bound from the absolute column of either factor
and the largest entry of the other. This retains the averaging
gain from both inner kernels.
-/
noncomputable section
namespace KS.Reconstruction.Averaging
open Finset Real
open scoped Classical
variable {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
  {F : X → Y → ℝ} {G : Y → Z → ℝ} {r s c d a b : ℝ}

variable {P : Y → I → ℝ} {Q : Y → J → ℝ}

def tensor (P : Y → I → ℝ) (Q : Y → J → ℝ) (y : Y) (e : I × J) :=
  P y e.1 * Q y e.2

omit [Fintype Y] in
theorem Rows.tensor (h : Rows P r) (g : Rows Q s) (hr : 0 ≤ r) :
    Rows (tensor P Q) (r*s) := by
  intro y
  rw [Fintype.sum_prod_type]
  simp only [Averaging.tensor,abs_mul,← mul_sum,← sum_mul]
  exact mul_le_mul (h y) (g y) (sum_nonneg fun _ _ => abs_nonneg _) hr

omit [Fintype I] [Fintype J] [Fintype Y] in
theorem MaxEntry.tensor (h : MaxEntry P a) (g : MaxEntry Q b) (ha : 0 ≤ a) :
    MaxEntry (tensor P Q) (a*b) := by
  intro y e
  rw [Averaging.tensor,abs_mul]
  exact mul_le_mul (h _ _) (g _ _) (abs_nonneg _) ha

omit [Fintype I] [Fintype J] in
theorem Cols.tensor (h : Cols P c) (g : MaxEntry Q b) (hb : 0 ≤ b) :
    Cols (tensor P Q) (c*b) := by
  intro e
  apply le_trans _ (mul_le_mul_of_nonneg_right (h e.1) hb)
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [Averaging.tensor,abs_mul]
  exact mul_le_mul_of_nonneg_left (g _ _) (abs_nonneg _)

omit [Fintype X] in
theorem averaged_product {v w : ℝ}
    (hf : Rows F v) (hf' : MaxEntry F w)
    (hp : Rows P r) (hp' : MaxEntry P a) (hc : Cols P c)
    (hq : Rows Q s) (hq' : MaxEntry Q b)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 ≤ c) (x : X) :
    Shell.squares (compose F (tensor P Q) x) ≤
      (v*(r*s))*min (v*(a*b)) (w*(c*b)) := by
  have ht := hp.tensor hq hr
  have he := hp'.tensor hq' ha
  have hd := hc.tensor hq' hb
  apply (hf.compose ht (mul_nonneg hr hs)).squares _ (by positivity)
  exact fun y z => le_min (he.right hf (mul_nonneg ha hb) y z) (hf'.left hd hw y z)

end KS.Reconstruction.Averaging
