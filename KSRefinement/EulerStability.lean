import KSRefinement.EulerRows

/-!
# Interior stability for the linear Euler system
-/
noncomputable section
namespace KS
open Axial Block Decay Real Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

theorem Decay.ExpRows.at_center {I J Z : Type} [Fintype J] [PseudoMetricSpace Z]
    {f : I → Z} {c : J → Z} {η M E D R : ℝ} {A : Matrix I J ℝ}
    (h : ExpRows f c η M A) (hη : 0 ≤ η) (he : 0 ≤ E) (hd : 0 ≤ D)
    (v : J → ℝ) (hv : ‖v‖ ≤ D) (i : I)
    (hi : ∀ j, dist (c j) (f i) < R → |v j| ≤ E) :
    |(A *ᵥ v) i| ≤ M*(E+exp (-η*R)*D) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (h i) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  let d := dist (f i) (c j)
  have hh : exp (-(η*d))*|v j| ≤ E+exp (-η*R)*D := by
    rcases lt_or_ge d R with h'|h'
    · have hm := hi j (by rw [dist_comm]; exact h')
      exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hη dist_nonneg)))).trans
          (hm.trans (le_add_of_nonneg_right (by positivity)))
    have hn : |v j| ≤ D := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm v _).trans hv
    refine le_add_of_nonneg_of_le he (mul_le_mul (exp_le_exp.mpr ?_) hn (abs_nonneg _) (by positivity))
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left h' hη)
  rw [abs_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ exp (η*d)*|A i j| by positivity))
  rw [mul_comm (exp _),mul_assoc,← mul_assoc (exp _),← exp_add,add_neg_cancel,exp_zero,one_mul]

namespace Flat

def forceDefect {I J : Type} [Fintype I] [Fintype J] (H : Matrix I I ℝ)
    (L : Matrix J I ℝ) (x : I → ℝ) (p : J → ℝ) := H *ᵥ x - Lᵀ *ᵥ p

theorem EulerRows.stability {I J Z : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [PseudoMetricSpace Z] {f : I → Z} {c : J → Z} {η M E d D R : ℝ}
    {L : Matrix J I ℝ} {H : Matrix I I ℝ} (h : EulerRows f c η M L H)
    (hη : 0 ≤ η) (hm : 0 ≤ M) (he : 0 ≤ E) (hd : 0 ≤ d) (hD : 0 ≤ D)
    {x y : I → ℝ} {a p t : J → ℝ} (hy : L *ᵥ y = a) (ht : H *ᵥ y = Lᵀ *ᵥ t)
    (hx : ‖x‖ ≤ D*d) (hp : ‖p‖ ≤ d) (ha : ‖a‖ ≤ D*d) (i : I)
    (hf : ∀ j, dist (f j) (f i) < R → |forceDefect H L x p j| ≤ E*d)
    (hb : ∀ j, dist (c j) (f i) < R → |(L *ᵥ x - a) j| ≤ E*d) :
    |(x-y) i| ≤ (2*M)*(E + exp (-η*R)*(M*D+M+D))*d := by
  have hu (F : Matrix I I ℝ) (hF : ExpRows f f η M F) :
      ‖F *ᵥ x‖ ≤ M*(D*d) := (hF.norm hη hm _).trans (mul_le_mul_of_nonneg_left hx hm)
  have hr : ‖forceDefect H L x p‖ ≤ (M*D+M+D)*d := by
    have hq := (h.adjoint.norm hη hm p).trans (mul_le_mul_of_nonneg_left hp hm)
    exact (norm_sub_le _ _).trans ((add_le_add (hu H h.energy) hq).trans
      (by nlinarith only [mul_nonneg hD hd]))
  have hs : ‖L *ᵥ x-a‖ ≤ (M*D+M+D)*d := by
    have hq := (h.block.norm hη hm x).trans (mul_le_mul_of_nonneg_left hx hm)
    exact (norm_sub_le _ _).trans ((add_le_add hq ha).trans (by nlinarith only [mul_nonneg hm hd]))
  rw [euler_error h.right h.inverse hy ht x p,Pi.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add
    (h.force.at_center hη (by positivity) (by positivity) _ hr i hf)
    (h.lift.at_center hη (by positivity) (by positivity) _ hs i hb)).trans_eq (by ring))

end Flat
end KS
