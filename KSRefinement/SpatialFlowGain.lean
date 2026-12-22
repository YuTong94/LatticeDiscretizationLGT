import KSRefinement.SpatialFlowData
import KSRefinement.DoubleSlack

/-!
# Comparing the mesh-regularized weights with the flow exponents
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Real KS.Maximal
variable {U V s w : ℝ}

theorem gain_nn (hu : 0 < u) (hv : 0 < v) : 0 ≤ Flow.gain u v := by
  unfold Flow.gain
  positivity

theorem gain_min (hu : 0 < u) (hv : 0 < v) :
    Flow.gain u v = min (u ^ (-103/100:ℝ))
      (u ^ (-83/100:ℝ) * v ^ (-1/5:ℝ)) + u ^ (-82/100:ℝ) := by
  rw [Flow.gain,mul_min_of_nonneg _ _ (by positivity),mul_one,
    Real.div_rpow hu.le hv.le,div_eq_mul_inv (u^(1/5:ℝ)),← mul_assoc,← Real.rpow_add hu,
    ← Real.rpow_neg hv.le]
  norm_num

theorem gain_mono (hu : 0 < u) (hv : 0 < v) (hs : u ≤ s) (hw : v ≤ w) :
    Flow.gain s w ≤ Flow.gain u v := by
  have hs' := hu.trans_le hs
  have hw' := hv.trans_le hw
  rw [gain_min hs' hw',gain_min hu hv]
  exact add_le_add (min_le_min (Real.rpow_le_rpow_of_nonpos hu hs (by norm_num))
    (mul_le_mul (Real.rpow_le_rpow_of_nonpos hu hs (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hv hw (by norm_num)) (by positivity) (by positivity)))
    (Real.rpow_le_rpow_of_nonpos hu hs (by norm_num))

theorem square_weight (hU : 0 < U) (a : ℝ) :
    (U^2)^a = U^(2*a) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hU.le,Nat.cast_ofNat]

theorem gain_length (hU : 0 < U) (hV : 0 < V) :
    Flow.gain (U^2) (V^2) =
      attenuation U V / U^(103/50:ℝ) + 1 / U^(41/25:ℝ) := by
  rw [Flow.gain,Real.div_rpow (sq_nonneg _) (sq_nonneg _),square_weight hU,
    square_weight hU,square_weight hV,square_weight hU,attenuation]
  rw [div_eq_mul_inv (min _ _),one_div (U^(41/25:ℝ)),
    show (2:ℝ)*(-103/100) = -(103/50) by norm_num,
    show (2:ℝ)*(-82/100) = -(41/25) by norm_num,Real.rpow_neg hU.le,Real.rpow_neg hU.le,
    show (2:ℝ)*(1/5) = 2/5 by norm_num,mul_comm]

theorem gain_at_mesh (N : ℕ) [NeZero N] (hu : 0 < u) (hv : 0 < v) :
    Flow.gain (length N u ^ 2) (length N v ^ 2) ≤ Flow.gain u v := by
  apply gain_mono hu hv
  · rw [length_sq N hu.le]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [length_sq N hv.le]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem remainder_weight (N : ℕ) [NeZero N] (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 / length N u^(77/50:ℝ) ≤ 2 / length N u^(41/25:ℝ) := by
  have hp := length_pos N hu
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (41/25:ℝ) = 1/10+77/50 by norm_num,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_right (small_weight (by norm_num) (by norm_num) ⟨hu,hu'⟩ N)
    (by positivity)

end KS.SpatialFlow
