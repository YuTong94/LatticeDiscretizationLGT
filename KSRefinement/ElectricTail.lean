import KSRefinement.ElectricDisplacement
import KSRefinement.TileEvent

/-!
# An exponential moment at the inverse time scale

The factorial in the displacement bound cancels against that
from the exponential series. The constant is two per bond.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Function Real MeasureTheory Set

variable {G t r : ℝ} {hG : 0 < G} (Q : Family 1 hG 0)

theorem single_tail_one (ht : 0 < t) (hr : 0 ≤ r) (hc : r * (G*t) ≤ 1/2) :
    (∫ v, Q.single t 1 v * exp (r * Axial.cost v) ∂linkHaar) ≤ 2 := by
  let F := fun n : ℕ => fun v => r^n / n.factorial * (Q.single t 1 v * Axial.cost v ^ n)
  have hi (n : ℕ) : Integrable (F n) linkHaar :=
    (continuous_const.mul (((Q.continuous_single t).comp
      (continuous_const.prodMk continuous_id)).mul
      (Tile.cost_continuous.pow n))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hz (n : ℕ) (v : SU2) : 0 ≤ F n v := by
    have := Q.single_pos ht 1 v
    have := Axial.cost_nonneg v
    unfold F
    positivity
  have hh (n : ℕ) : (∫ v, F n v ∂linkHaar) ≤ ((1:ℝ)/2)^n := by
    unfold F
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Q.single_moment n ht) (by positivity)).trans ?_
    have hf := Nat.factorial_pos n
    rw [show r^n / (n.factorial:ℝ) * (n.factorial * (G*t)^n) = (r*(G*t))^n by
      simp only [mul_pow]; field_simp; ring]
    exact pow_le_pow_left₀ (by positivity) hc _
  have hs : HasSum (fun n : ℕ => ((1:ℝ)/2)^n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have hn : Summable (fun n => ∫ v, ‖F n v‖ ∂linkHaar) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (hz _ _)]
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg (hz n)) hh hs.summable
  have hsum (v : SU2) : (∑' n, F n v) = Q.single t 1 v * exp (r * Axial.cost v) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div,← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    rw [mul_pow]
    ring
  have h := hasSum_integral_of_summable_integral_norm hi hn
  simp_rw [hsum] at h
  exact hasSum_le hh h hs

theorem single_tail (ht : 0 < t) (hr : 0 ≤ r) (hc : r * (G*t) ≤ 1/2) (u : SU2) :
    (∫ v, Q.single t u v * exp (r * Axial.cost (u⁻¹*v)) ∂linkHaar) ≤ 2 := by
  rw [← integral_mul_left_eq_self _ u]
  have he (v : SU2) : Q.single t u (u*v) = Q.single t 1 v := by
    simpa only [mul_one] using Q.single_rotate ht u 1 1 v
  simp only [he,inv_mul_cancel_left]
  exact Q.single_tail_one ht hr hc

end KS.Hamiltonian.Poly.Family
