import KSRefinement.TreeRemainder
import KSRefinement.EnergyOverlap

/-!
# One exponential sum of local curvature costs

An offset of five allows both neighbors of a root in (E) and the
endpoint of a tree edge. Multiplicities of unwrapped sites are counted
even when the radius is larger than a torus period.
-/

noncomputable section
namespace KS.Grid
open Cover Axial Real Finset

def countWeight (μ : ℝ) (d : ℕ) :=
  exp (-μ*d) * (2 * Fintype.card (Box (d+5)))

def chargeCost (μ : ℝ) := ∑' d, countWeight μ d

def portion (μ : ℝ) (U : Links) (x : Site) (d : ℕ) :=
  exp (-μ*d) * (2 * localCost (d+5) U x)

def charge (μ : ℝ) (U : Links) (x : Site) := ∑' d, portion μ U x d

variable {μ : ℝ} {U : Links} {N T : ℕ}

theorem countWeight_nonneg (μ : ℝ) (d : ℕ) : 0 ≤ countWeight μ d := by
  unfold countWeight
  positivity

theorem chargeCost_nonneg (μ : ℝ) : 0 ≤ chargeCost μ := tsum_nonneg (countWeight_nonneg _)

theorem countWeight_sum (hm : 0 < μ) : Summable (countWeight μ) := by
  have hs := hasSum_geometric_of_lt_one (r := exp (-(μ/2))) (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (countWeight_nonneg _) (fun d => ?_) (hs.summable.mul_left
    (2 * 11^3 * Rooted.allowance (half_pos hm) 3))
  have hc : (Fintype.card (Box (d+5)):ℝ) ≤ (11*(1+(d:ℝ)))^3 := by
    simp only [Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) d]) _
  rw [countWeight,← exp_natCast_mul]
  rw [mul_pow] at hc
  have h := hc.trans (mul_le_mul_of_nonneg_left (Rooted.allowance_bound (half_pos hm) 3 d)
    (by positivity))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h zero_le_two)
    (exp_pos _).le).trans_eq ?_
  rw [show (d:ℝ)*-(μ/2) = -μ*d + μ/2*d by ring,exp_add]
  ring

theorem portion_nonneg (μ : ℝ) (U : Links) (x : Site) (d : ℕ) : 0 ≤ portion μ U x d :=
  mul_nonneg (exp_pos _).le (mul_nonneg zero_le_two (local_nonneg _ _ _))

theorem charge_nonneg (μ : ℝ) (U : Links) (x : Site) : 0 ≤ charge μ U x :=
  tsum_nonneg (portion_nonneg _ _ _)

theorem charge_sum (hm : 0 < μ) (U : Links) (x : Site) : Summable (portion μ U x) := by
  have h (a : Site) : siteCost U a ≤ 6 := by
    unfold siteCost
    linarith only [cost_le (face U a 0 1),cost_le (face U a 0 2),cost_le (face U a 1 2)]
  refine Summable.of_nonneg_of_le (portion_nonneg _ _ _) (fun d => ?_)
    ((countWeight_sum hm).mul_right 6)
  have hl : localCost (d+5) U x ≤ ∑ _ : Box (d+5), (6:ℝ) := sum_le_sum fun _ _ => h _
  rw [sum_const,card_univ,nsmul_eq_mul] at hl
  rw [portion,countWeight,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl zero_le_two) (exp_pos _).le

theorem charge_le (hm : 0 < μ) (U : Links) (x : Site) (d : ℕ) :
    2 * localCost (d+5) U x ≤ exp (μ*d) * charge μ U x := by
  have h := (charge_sum hm U x).le_tsum d (fun k _ => portion_nonneg _ _ _ k)
  rw [portion,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
  exact h

theorem local_sqrt (hm : 0 < μ) (U : Links) (x : Site) (d : ℕ) :
    √(2 * localCost (d+5) U x) ≤ exp (μ*d) * √(charge μ U x) := by
  refine (sqrt_le_sqrt (charge_le hm U x d)).trans ?_
  rw [Real.sqrt_mul (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨(exp_pos _).le,
    le_self_pow₀ (one_le_exp (by positivity)) (by decide)⟩) (sqrt_nonneg _)

variable [NeZero N] [NeZero T]

theorem charge_total (hm : 0 < μ) (hu : Repeats N T U) :
    (∑ z : Point N T, charge μ U (site z)) ≤ chargeCost μ * totalCost N T U := by
  have hs := hasSum_sum (s := univ) (fun z : Point N T => fun _ =>
    (charge_sum hm U (site z)).hasSum)
  refine hasSum_le (fun d => ?_) hs ((countWeight_sum hm).hasSum.mul_right (totalCost N T U))
  have hw : (∑ z : Point N T, localCost (d+5) U (site z)) ≤
      (Fintype.card (Box (d+5)):ℝ) * totalCost N T U := by
    have hh := overlap (N := N) (T := T) (s := 1) (U := U)
      (by simpa only [Nat.mul_one] using hu) (d+5)
    simpa only [Nat.mul_one,one_smul] using hh
  simp only [portion,countWeight,← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw zero_le_two) (exp_pos _).le

end KS.Grid
