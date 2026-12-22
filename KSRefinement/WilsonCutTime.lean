import KSRefinement.WilsonRegularityCost

/-!
# A common restart time for the two physical trajectories
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube Set
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
variable {K A B C E r t : ℝ} {n m : ℕ}

def cutTime (K : ℝ) := (K^60)⁻¹

namespace Scale
variable (k : Scale K)
include k

theorem cut_pos : 0 < cutTime K := inv_pos.mpr (pow_pos k.pos _)

theorem cut_short : Short K (cutTime K) := by
  have hp := k.pos
  refine ⟨k.cut_pos.le,inv_le_one_of_one_le₀ (one_le_pow₀ k.one),?_⟩
  rw [cutTime,Real.inv_rpow (by positivity),← Real.rpow_natCast K 60,
    ← Real.rpow_mul hp.le,show (↑(60:ℕ):ℝ)*(1/5) = (↑(12:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ k.one (by decide)

theorem cut_below : cutTime K < K⁻¹ := by
  exact (inv_lt_inv₀ (pow_pos k.pos _) k.pos).mpr
    ((pow_one K).symm.trans_lt (pow_lt_pow_right₀ (by linarith only [k.large]) (by decide)))

theorem waiting : cutTime K / 2 + 2*smoothing K ≤ cutTime K := by
  have hp := k.pos
  have he : 4*smoothing K ≤ cutTime K := by
    rw [smoothing,← div_eq_mul_inv,cutTime,← one_div,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (((k.constant 4).mul (k.power 60)).raise (m := 300) (by decide)).le
  linarith only [he]

theorem cut_interval (ht : t ∈ Icc (cutTime K/2) (cutTime K)) : t ∈ Ioc 0 (cutTime K) :=
  ⟨(half_pos k.cut_pos).trans_le ht.1,ht.2⟩

theorem cut_power (ht : t ∈ Icc (cutTime K/2) (cutTime K))
    (hr : (-1:ℝ) ≤ r) : Power K 61 (t^r) := by
  have hh := (k.cut_interval ht).1
  refine ⟨k,Real.rpow_nonneg hh.le _,(Real.rpow_le_rpow_of_exponent_ge hh
    (ht.2.trans k.cut_short.unit) hr).trans ?_⟩
  rw [Real.rpow_neg_one]
  refine (inv_anti₀ (half_pos k.cut_pos) ht.1).trans ?_
  rw [cutTime,inv_div,div_inv_eq_mul]
  exact ((k.constant 2).mul (k.power 60)).le

end Scale
end KS.SpatialFlow.Local
