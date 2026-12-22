import KSRefinement.Block
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# First variation of the normalized quaternion average

At the identity, each of the unit quaternion paths is tangent to
the unit sphere. Their weighted sum therefore has zero radial
derivative. The singular fallback is absent on a neighborhood.
-/
noncomputable section
namespace KS.Block
open Wilson Real Finset Filter Topology
open scoped InnerProductSpace

structure Tangent (v : ℝ → SU2) (a : Quaternion ℝ) : Prop where
  flat : v 0 = 1
  rate : HasDerivAt (fun t => (v t : Quaternion ℝ)) a 0

namespace Tangent
variable {u v : ℝ → SU2} {a b : Quaternion ℝ}

theorem one : Tangent (fun _ => 1) 0 := ⟨rfl,hasDerivAt_const ..⟩

theorem orthogonal (h : Tangent u a) : ⟪(1 : Quaternion ℝ),a⟫_ℝ = 0 := by
  have hn : HasDerivAt (fun t => ‖(u t : Quaternion ℝ)‖^2) 0 0 := by
    simp only [norm_unit,one_pow]
    exact hasDerivAt_const ..
  have he := h.rate.norm_sq.unique hn
  rw [h.flat,show ((1 : SU2) : Quaternion ℝ) = 1 from rfl] at he
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

theorem mul (h : Tangent u a) (k : Tangent v b) :
    Tangent (fun t => u t * v t) (a+b) := by
  refine ⟨by simp [h.flat,k.flat],?_⟩
  have hh := h.rate.mul k.rate
  rw [h.flat,k.flat,show ((1 : SU2) : Quaternion ℝ) = 1 from rfl,mul_one,one_mul] at hh
  exact hh

theorem inv (h : Tangent u a) : Tangent (fun t => (u t)⁻¹) (-a) := by
  have he : (u 0 : Quaternion ℝ) = 1 := by rw [h.flat]; rfl
  have hp : (u 0 : Quaternion ℝ) ≠ 0 := he ▸ one_ne_zero
  have hh := (hasFDerivAt_inv' (𝕜 := ℝ) hp).comp_hasDerivAt 0 h.rate
  refine ⟨by simp [h.flat],?_⟩
  simp only [Unitary.coe_inv]
  simpa [he,Function.comp_def] using hh

end Tangent

def average (a : Offset → Quaternion ℝ) := ∑ i, weight i • a i

theorem average_constant (a : Quaternion ℝ) : average (fun _ => a) = a := by
  rw [average,← sum_smul,weight_sum,one_smul]

theorem raw_tangent {v : ℝ → Words} {a : Offset → Quaternion ℝ}
    (h : ∀ i, Tangent (fun t => v t i) (a i)) :
    Tangent (fun t => raw (v t)) (average a) := by
  have hv : v 0 = fun _ => 1 := funext fun i => (h i).flat
  have ht : total (v 0) = 1 := by rw [hv]; exact average_constant _
  have hd : HasDerivAt (fun t => total (v t)) (average a) 0 :=
    HasDerivAt.fun_sum (A := fun i t => weight i • (v t i : Quaternion ℝ)) (fun i _ => (h i).rate.const_smul (weight i))
  have he : ⟪total (v 0),average a⟫_ℝ = 0 := by
    rw [ht,average,inner_sum]
    exact sum_eq_zero fun i _ => by rw [real_inner_smul_right,(h i).orthogonal,mul_zero]
  have hn : HasDerivAt (fun t => ‖total (v t)‖) 0 0 := by
    have hs := hd.norm_sq.sqrt (by rw [ht,norm_one,one_pow]; exact one_ne_zero)
    simpa only [he,mul_zero,zero_div,sqrt_sq (norm_nonneg _)] using hs
  have hs : HasDerivAt (fun t => ‖total (v t)‖⁻¹ • total (v t)) (average a) 0 := by
    simpa [ht] using! (hn.inv (by simp [ht])).smul hd
  refine ⟨by rw [hv,raw_constant],hs.congr_of_eventuallyEq ?_⟩
  filter_upwards [hd.continuousAt.eventually_ne (show total (v 0) ≠ 0 by simp [ht])] with t hne
  exact normalize_val _ hne

end KS.Block
