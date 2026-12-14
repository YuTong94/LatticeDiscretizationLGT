import KSRefinement.BondCost
import KSRefinement.ElectricTail

/-!
# Exponential displacement bound for a whole spatial slice
-/

noncomputable section
namespace KS.Micro
open Wilson Energy Real MeasureTheory Function Hamiltonian.Poly

variable {N : ℕ} [NeZero N]

abbrev edges (N : ℕ) [NeZero N] := Fintype.card (Link N)

theorem edges_card (N : ℕ) [NeZero N] : edges N = N^2 * 2 := by
  simp [edges,Link,Vertex,ZMod.card,sq]

theorem shift_self (U : Config N) : shiftCost U U = 0 := by
  simp [shiftCost,localCost,q]

theorem shift_cont (U : Config N) : Continuous (shiftCost U) :=
  continuous_finset_sum _ fun e _ => Tile.cost_continuous.comp
    (continuous_const.mul ((continuous_apply e.2).comp (continuous_apply e.1)))

theorem expShift (U : Config N) (r : ℝ) :
    Continuous (fun V => exp (r*shiftCost U V)) :=
  (continuous_const.mul (shift_cont U)).rexp

end KS.Micro
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real MeasureTheory Function Micro

variable {N : ℕ} [NeZero N] {G t r : ℝ} {hG : 0 < G} (P : Family N hG 0)

theorem shift_tail (ht : 0 < t) (hr : 0 ≤ r) (hc : r * (G*t) ≤ 1/2) (U : Config N) :
    (∫ V, P.k t U V * exp (r * shiftCost U V) ∂spatialHaar N) ≤ 2^edges N := by
  obtain ⟨B⟩ := family 1 hG 0
  let f := fun (e : Link N) (v : SU2) => B.single t (U e.1 e.2) v * exp (r * q (U e.1 e.2) v)
  have he (V : Config N) : P.k t U V * exp (r * shiftCost U V) =
      ∏ e : Link N, f e (V e.1 e.2) := by
    rw [B.free_product P ht,shiftCost,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  rw [link_product_integral f]
  apply le_trans (b := ∏ _e : Link N, (2:ℝ))
  · exact Finset.prod_le_prod (fun e _ => integral_nonneg fun v =>
      mul_nonneg (B.single_pos ht _ _).le (exp_pos _).le)
      (fun e _ => B.single_tail ht hr hc (U e.1 e.2))
  simp [edges]

theorem half_tail (ht : 0 < t) (hr : 0 ≤ r) (hc : r * (G*t) ≤ 1/2) (U : Config N) :
    (∫ V, P.k (t/2) U V * exp (2*r * shiftCost U V) ∂spatialHaar N) ≤ 2^edges N :=
  P.shift_tail (half_pos ht) (by positivity) (by linarith only [hc]) _

theorem real_action_one (ht : 0 < t) (U : Config N) :
    (∫ V, P.k t U V ∂spatialHaar N) = 1 := by
  have hh := P.action_real ht 1 U
  simpa only [P.free_one ht.le,ContinuousMap.one_apply,Complex.one_re,mul_one] using hh.symm

end KS.Hamiltonian.Poly.Family
