import KSRefinement.SpatialFlowGain

/-!
# The two deterministic majorants from the heat tests
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Real KS.Maximal
variable {U V s w : ℝ}

theorem combine_gain (N : ℕ) [NeZero N] (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (hB : B ≤ A^2) (hE : 0 ≤ E) (he : 2*E ≤ A^2) :
    let U := length N u
    let V := length N v
    B * attenuation U V / U^(103/50:ℝ) + E / U^(77/50:ℝ) ≤
      A^2 * Flow.gain (U^2) (V^2) := by
  dsimp only
  have hp := length_pos N hu
  have hq := length_pos N hv
  rw [gain_length hp hq,mul_add,mul_div_assoc B]
  refine add_le_add (mul_le_mul_of_nonneg_right hB
    (div_nonneg (attenuation_pos hp hq).le (by positivity))) ?_
  have ht := mul_le_mul_of_nonneg_left (remainder_weight N hu hu') hE
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,mul_comm E] at ht
  rw [← mul_div_assoc,mul_one]
  exact ht.trans (div_le_div_of_nonneg_right he (by positivity))

theorem regular_value {f : SpatialHeat.Field N} (hf : Control f (51/100) B)
    (hB : 2*B ≤ A) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ‖heat N u f‖ ≤ A * (length N u ^ 2)^(-53/200:ℝ) := by
  have hp := length_pos N hu
  have he := hf.raise (β := 53/100) (by norm_num) (by norm_num)
  rw [square_weight hp,show (2:ℝ)*(-53/200) = -(53/100) by norm_num,Real.rpow_neg hp.le,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (he.value ⟨hu,hu'⟩).trans hB

theorem regular_gradient {f : SpatialHeat.Field N} (hf : Control f (51/100) B)
    (hB : 2*B ≤ A) (hu : 0 ≤ u) (hu' : u ≤ 1) {a : Wilson.Vertex N} (ha : step a) :
    ‖diff a (heat N u f)‖ ≤ A * (length N u ^ 2)^(-153/200:ℝ) := by
  have hp := length_pos N hu
  have he := hf.raise (β := 53/100) (by norm_num) (by norm_num)
  rw [square_weight hp,show (2:ℝ)*(-153/200) = -(53/100+1) by norm_num,Real.rpow_neg hp.le,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact (he.gradient ha ⟨hu,hu'⟩).trans hB

theorem inverse_at_mesh (N : ℕ) [NeZero N] (hu : 0 < u) {p : ℝ} (hp : p ≤ 0) :
    (length N u ^ 2)^p ≤ u^p := by
  rw [length_sq N hu.le]
  exact Real.rpow_le_rpow_of_nonpos hu (le_add_of_nonneg_right (sq_nonneg _)) hp

end KS.SpatialFlow
