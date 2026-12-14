import KSRefinement.AxialControl

/-!
# Restoring the tails of the actual tree tensors

The distance of each index is measured on the covering lattice.
Truncation affects all tuples with at least one distant leg.
-/
noncomputable section
namespace KS.Axial
open Real Rooted Cover Finset
variable {μ R : ℝ} {k : ℕ}

def near (μ R : ℝ) (v : Coeff Component k) (z : Site) (U : Links) :=
  ∑' x : Tuple k, if (rangeOf x:ℝ) ≤ R then summand μ v z [] U x else 0

theorem monomial_le (z : Site) (x : Tuple k) (U : Links) :
    |monomial z x U| ≤ amplitude^k := by
  rw [monomial,Finset.abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _)
    (fun i _ => show |color z (x i) U| ≤ amplitude by
      simpa only [Real.norm_eq_abs] using color_le U z (x i))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin]

theorem summand_far (hm : 0 < μ) (v : Coeff Component k) (z : Site) (U : Links)
    (x : Tuple k) (h : R ≤ (rangeOf x:ℝ)) :
    ‖summand μ v z [] U x‖ ≤ |v x| * (exp (-μ*R) * amplitude^k) := by
  rw [summand,Real.norm_eq_abs,abs_mul,abs_mul,mul_assoc,
    abs_of_pos (inv_pos.mpr (weight_pos _ _ _)),weight,← exp_neg]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left h hm.le)))
    (monomial_le z x U) (abs_nonneg _) (exp_pos _).le) (abs_nonneg _)

theorem restore (hm : 0 < μ) (R : ℝ) (v : Coeff Component k) (z : Site) (U : Links) :
    |density μ v z U - near μ R v z U| ≤ ‖v‖ * (exp (-μ*R) * amplitude^k) := by
  let f := summand μ v z [] U
  let g := fun x : Tuple k => if (rangeOf x:ℝ) ≤ R then f x else 0
  have hf : Summable f := summable hm v z [] U
  have hg : Summable g := by
    apply Summable.of_norm_bounded _ hf.norm
    intro x
    unfold g
    split
    · exact le_rfl
    simp
  change |(∑' x, f x) - ∑' x, g x| ≤ _
  rw [← hf.tsum_sub hg,← Real.norm_eq_abs,norm_array,← tsum_mul_right]
  have ha := amplitude_pos
  refine (norm_tsum_le_tsum_norm (hf.sub hg).norm).trans
    ((hf.sub hg).norm.tsum_le_tsum (fun x => ?_) ((summable_array v).mul_right _))
  unfold g
  split
  · rw [sub_self,norm_zero]
    positivity
  next h =>
    rw [sub_zero]
    exact summand_far hm v z U x (le_of_not_ge h)

end KS.Axial
