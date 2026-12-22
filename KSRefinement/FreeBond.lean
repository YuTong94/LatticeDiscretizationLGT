import KSRefinement.HeatExchange
import KSRefinement.ElectricTail

/-!
# Free mass near the terminal endpoint of one link

The linear test below is allowed to be negative outside the ball.
It minorizes its indicator and has expectation at least one half.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}
namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

open Single

theorem single_unit (Q : Family 1 hG 0) (ht : 0 < t) (u : SU2) :
    (∫ v, Q.single t u v ∂linkHaar) = 1 := by
  have h := Q.single_action ht u 1
  rw [show unitWave 1 = 1 from rfl,Q.free_one ht.le] at h
  simp only [_root_.one_apply,mul_one,integral_complex_ofReal] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using h.symm)

theorem free_unit (ht : 0 < t) (U : Config N) :
    (∫ V, P.k t U V ∂spatialHaar N) = 1 := by
  have h := P.action_real ht 1 U
  rw [P.free_one ht.le] at h
  simpa using h.symm

theorem free_test (Q : Family 1 hG 0) (ht : 0 < t) (U : Config N)
    (e : Link N) (f : SU2 → ℝ) :
    (∫ V, P.k t U V * f (V e.1 e.2) ∂spatialHaar N) =
      ∫ v, Q.single t (U e.1 e.2) v * f v ∂linkHaar := by
  let L (b : Link N) (v : SU2) := Q.single t (U b.1 b.2) v * if b = e then f v else 1
  have hp (V : Config N) : P.k t U V * f (V e.1 e.2) = ∏ b, L b (V b.1 b.2) := by
    simp only [L,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,Q.free_product P ht]
  simp_rw [hp]
  rw [link_product_integral L,prod_eq_single_of_mem e (mem_univ _)]
  · simp [L]
  intro b _ hb
  simp only [L,ite_eq_right hb,mul_one,Q.single_unit ht]

theorem free_displacement (ht : 0 < t) (U : Config N) (e : Link N) :
    (∫ V, P.k t U V * Axial.cost ((U e.1 e.2)⁻¹ * V e.1 e.2) ∂spatialHaar N) ≤ G*t := by
  let Q := (family 1 hG 0).some
  let u := U e.1 e.2
  rw [P.free_test Q ht U e (fun v => Axial.cost (u⁻¹*v)),← integral_mul_left_eq_self _ u]
  have he (v : SU2) : Q.single t (U e.1 e.2) (u*v) = Q.single t 1 v := by
    simpa only [one_mul,mul_one] using Q.single_rotate ht u 1 1 v
  simp only [he,inv_mul_cancel_left]
  simpa using Q.single_moment 1 ht

def witness (U : Config N) (e : Link N) (r : ℝ) (V : Config N) :=
  1 - Axial.cost ((U e.1 e.2)⁻¹ * V e.1 e.2)/r

omit [NeZero N] in
theorem witness_cont (U : Config N) (e : Link N) (r : ℝ) :
    Continuous (witness U e r) := by
  unfold witness
  have h : Continuous (fun V : Config N => (U e.1 e.2)⁻¹ * V e.1 e.2) := by fun_prop
  exact continuous_const.sub ((Tile.cost_continuous.comp h).div_const r)

theorem witness_lower (ht : 0 < t) (U : Config N) (e : Link N) (hr : 2*(G*t) ≤ r) :
    1/2 ≤ ∫ V, P.k t U V * witness U e r V ∂spatialHaar N := by
  have hp : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hk : Continuous (P.k t U) := (P.continuous_k t).comp (continuous_const.prodMk continuous_id)
  have hq : Continuous (fun V : Config N => Axial.cost ((U e.1 e.2)⁻¹ * V e.1 e.2)) :=
    Tile.cost_continuous.comp (show Continuous (fun V : Config N =>
      (U e.1 e.2)⁻¹ * V e.1 e.2) by fun_prop)
  simp only [witness,mul_sub,mul_one,← mul_div_assoc]
  rw [integral_sub (hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hk.fun_mul hq).div_const r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    P.free_unit ht,integral_div]
  have h := (div_le_iff₀ hp).mpr ((P.free_displacement ht U e).trans
    (show G*t ≤ 1/2*r by linarith only [hr]))
  linarith only [h]

end Family
end KS.Hamiltonian.Poly
