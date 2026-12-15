import KSRefinement.FreeRows

/-!
# Quadratic smallness of the trial density at every root

There are at least two loop factors, including at positive powers of
the coupling. The powers coming from the tree area are absorbed by
the exponential coefficient weight.
-/
noncomputable section
namespace KS.Trial
open Iteration Finset Axial Rooted Cover Real
open Block (Jets)
open scoped Classical
local instance : Fintype (Degree 5) := Fintype.ofFinite _

variable {μ δ t D : ℝ} {k : ℕ} {U : Links} {v : Jets}

def rootPrice (hm : 0 < μ) (k : ℕ) := (10*coordCost)^k * allowance hm k

theorem rootPrice_nonneg (hm : 0 < μ) (k : ℕ) : 0 ≤ rootPrice hm k :=
  mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) coordCost_nonneg) _) (allowance_pos _ _).le

theorem density_curvature (hm : 0 < μ) (w : Coeff Component k) (hd : 0 ≤ δ)
    (h : Axial.Regular δ U) (z : Site) :
    |density μ w z U| ≤ ‖w‖ * (rootPrice hm k * δ^k) := by
  have hs := (Axial.summable hm w z [] U).norm
  rw [density,series,← Real.norm_eq_abs,norm_array]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_
    ((summable_array w).mul_right _)).trans_eq tsum_mul_right)
  intro x
  rw [Real.norm_eq_abs,summand,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr
    (weight_pos _ _ _)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [inv_mul_le_iff₀ (weight_pos _ _ _)]
  have hc := coordCost_nonneg
  refine (monomial_box x hd (fun y _ i j => h (z+y) i j)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (allowance_bound hm k (rangeOf x)) (by positivity : 0 ≤ (10*coordCost)^k))
    (pow_nonneg hd _)).trans_eq ?_
  rw [rootPrice,weight]
  ring

def rootBudget (hm : 0 < μ) := ∑ d : Degree 5, rootPrice hm d.k

theorem rootBudget_nonneg (hm : 0 < μ) : 0 ≤ rootBudget hm :=
  sum_nonneg fun _ _ => rootPrice_nonneg _ _

theorem scaled_curvature (hm : 0 < μ) (hv : ∀ d, ‖v d‖ ≤ D) (ht : |t| ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (h : Axial.Regular δ U) (z : Site) :
    |scaledRoot μ t v z U| ≤ D * rootBudget hm * δ^2 := by
  rw [scaledRoot,rootBudget,mul_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul,abs_pow,mul_assoc]
  have he := pow_le_one₀ (abs_nonneg t) ht (n := d.ell)
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans
    ((density_curvature hm (v d) hd h z).trans ?_)
  exact mul_le_mul (hv d) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hd hd' d.minDeg) (rootPrice_nonneg _ _))
    (mul_nonneg (rootPrice_nonneg _ _) (pow_nonneg hd _)) ((norm_nonneg _).trans (hv d))

end KS.Trial
