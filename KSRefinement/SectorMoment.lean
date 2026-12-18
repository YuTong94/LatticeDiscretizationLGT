import KSRefinement.QuadraticCoercivity
import KSRefinement.TrialAction

/-!
# Energy bounds for every rooted tensor of degree at least two

Reserve half of the exponential weight for the growth of the tree.
The other half accounts for all translates of the local energy, with
multiplicities also on short tori.
-/

noncomputable section
namespace KS.Trial
open Real Finset Axial Rooted
open Cover (Component Site)
open scoped Classical

variable {k : ℕ} {μ δ : ℝ} {z : Site} {U : Links}

theorem monomial_box (x : Tuple k) (hn : 0 ≤ δ)
    (h : FlatBox z (rangeOf x+5) δ U) :
    |Axial.monomial z x U| ≤
      (10*coordCost)^k * (1+(rangeOf x:ℝ))^k * δ^k := by
  rw [Axial.monomial,abs_prod,← mul_pow,← mul_pow]
  have he (b : ℝ) : b^k = ∏ _ : Fin k, b := by simp
  rw [he]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have hi : Cover.size (x i).1.1 ≤ rangeOf x+5 :=
    (Rooted.le_radius Cover.radius x i).trans (Nat.le_add_right _ _)
  refine (component_le _ _).trans
    ((mul_le_mul_of_nonneg_left (h.tree hn hi (x i).1.2) coordCost_nonneg).trans ?_)
  push_cast
  have hc := coordCost_nonneg
  have hd : 0 ≤ (rangeOf x:ℝ) := Nat.cast_nonneg _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hn
  nlinarith only [hc,mul_nonneg hc hd]

theorem monomial_local (x : Tuple k) (hk : 2 ≤ k) (hn : 0 ≤ δ)
    (h : Axial.Regular δ U) (z : Site) :
    |Axial.monomial z x U| ≤ (10*coordCost)^k * (1+(rangeOf x:ℝ))^k *
      (δ^(k-2) * (2 * Grid.localCost (rangeOf x+5) U z)) := by
  let D := rangeOf x
  let m := √(2 * Grid.localCost (D+5) U z)
  have hm : 0 ≤ m := sqrt_nonneg _
  have hf : FlatBox z (D+5) (min δ m) U := fun a ha i j =>
    le_min (h _ _ _) (Grid.local_flat _ _ _ a ha i j)
  refine (monomial_box x (le_min hn hm) hf).trans ?_
  have hc := coordCost_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (min δ m)^(k-2) * (min δ m)^2 := by rw [← pow_add,Nat.sub_add_cancel hk]
    _ ≤ δ^(k-2) * m^2 := mul_le_mul
      (pow_le_pow_left₀ (le_min hn hm) (min_le_left _ _) _)
      (pow_le_pow_left₀ (le_min hn hm) (min_le_right _ _) _) (sq_nonneg _) (by positivity)
    _ = _ := by rw [show m^2 = _ from sq_sqrt
      (mul_nonneg zero_le_two (Grid.local_nonneg (D+5) U z))]

def treeCost (hm : 0 < μ) (k : ℕ) :=
  (10*coordCost)^k * allowance (half_pos hm) k

theorem treeCost_nonneg (hm : 0 < μ) (k : ℕ) : 0 ≤ treeCost hm k :=
  mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) coordCost_nonneg) _) (allowance_pos _ _).le

theorem monomial_charge (hm : 0 < μ) (x : Tuple k) (hk : 2 ≤ k) (hn : 0 ≤ δ)
    (h : Axial.Regular δ U) (z : Site) :
    (Rooted.weight μ rangeOf x)⁻¹ * |Axial.monomial z x U| ≤
      treeCost hm k * δ^(k-2) * Grid.charge (μ/2) U z := by
  rw [inv_mul_le_iff₀ (weight_pos _ _ _)]
  have hc := coordCost_nonneg
  refine (monomial_local x hk hn h z).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (allowance_bound (half_pos hm) k (rangeOf x))
      (by positivity : 0 ≤ (10*coordCost)^k))
    (mul_le_mul_of_nonneg_left (Grid.charge_le (half_pos hm) U z (rangeOf x))
      (by positivity : 0 ≤ δ^(k-2)))
    (mul_nonneg (by positivity) (mul_nonneg zero_le_two (Grid.local_nonneg _ _ _)))
    (by have := allowance_pos (half_pos hm) k; positivity)).trans_eq ?_)
  rw [treeCost,Rooted.weight,show μ * (rangeOf x:ℝ) =
    μ/2 * (rangeOf x:ℝ) + μ/2 * (rangeOf x:ℝ) by ring,exp_add]
  ring

theorem density_charge (hm : 0 < μ) (v : Coeff Component k) (hk : 2 ≤ k) (hn : 0 ≤ δ)
    (h : Axial.Regular δ U) (z : Site) :
    |density μ v z U| ≤ ‖v‖ * (treeCost hm k * δ^(k-2) * Grid.charge (μ/2) U z) := by
  have hs := (Axial.summable hm v z [] U).norm
  rw [density,series,← Real.norm_eq_abs, norm_array]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum ?_
    ((summable_array v).mul_right _)).trans_eq tsum_mul_right)
  intro x
  rw [Real.norm_eq_abs,summand,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr
    (weight_pos _ _ _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (monomial_charge hm x hk hn h z) (abs_nonneg _)

variable {N T : ℕ} [NeZero N] [NeZero T]

def sector (μ : ℝ) (v : Coeff Component k) (U : SpaceTime N T) :=
  ∑ z : Grid.Point N T, density μ v (Grid.site z) (Grid.lift U)

def sectorCost (hm : 0 < μ) (k : ℕ) :=
  treeCost hm k * Grid.chargeCost (μ/2)

theorem sectorCost_nonneg (hm : 0 < μ) (k : ℕ) : 0 ≤ sectorCost hm k :=
  mul_nonneg (treeCost_nonneg _ _) (Grid.chargeCost_nonneg _)

theorem sector_bound (hm : 0 < μ) (v : Coeff Component k) (hk : 2 ≤ k) (hn : 0 ≤ δ)
    {V : SpaceTime N T} (h : Axial.Regular δ (Grid.lift V)) :
    |sector μ v V| ≤ sectorCost hm k * ‖v‖ * δ^(k-2) * Grid.W V := by
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun z _ => density_charge hm v hk hn h (Grid.site z)).trans ?_)
  rw [← mul_sum,← mul_sum]
  have hb := treeCost_nonneg hm k
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Grid.charge_total (half_pos hm) (Grid.repeats V)) (by positivity :
      0 ≤ treeCost hm k * δ^(k-2))) (norm_nonneg _)).trans_eq ?_
  rw [sectorCost,Grid.totalCost,Grid.W]
  ring

end KS.Trial
