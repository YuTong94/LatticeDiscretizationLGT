import KSRefinement.MorseInverse

/-!
# The positive forward Jacobian in (8)

The bracket uses the inverse of the moving positive root. Its deviation
from identity has small rows and columns at the same reduced rate.
-/
noncomputable section
namespace KS.Flat
open Decay Metric Real
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
  {x v : I → ℝ} {f : (I → ℝ) → ℝ} {a η U D ρ G W V r : ℝ}

def morseRemainder (f : (I → ℝ) → ℝ) (x v : I → ℝ) :=
  (morseRoot f x v)⁻¹ * morseCorrection f x v

def morseDet (f : (I → ℝ) → ℝ) (x v : I → ℝ) := (jacobian (morseMap f x) v).det

variable [PseudoMetricSpace I]
namespace MorseData
variable (h : MorseData f x a η U D ρ G W V)
  (hw : MorseWindow a D (morseCost G W V) r)
include h

theorem factor (hv : ‖v‖ < a) :
    jacobian (morseMap f x) v = morseRoot f x v * (1 + morseRemainder f x v) := by
  rw [h.jacobian_eq hv,morseRemainder,Matrix.mul_add,Matrix.mul_one,
    ← Matrix.mul_assoc,(posDef_inverse (h.roots v hv.le).pos).1,Matrix.one_mul]

theorem det_smooth (hv : ‖v‖ < a) (n : ℕ) :
    ContDiffAt ℝ n (morseDet f x) v := by
  have hd := (h.forward_smooth hv (n+1)).fderiv_right (m := n) (by simp)
  exact Decay.det_smooth (A := jacobian (morseMap f x))
    (fun i j => contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := unit j))) i)

include hw

theorem bracket (hv : ‖v‖ ≤ r) :
    Rows ρ (1/2) (morseRemainder f x v) ∧ Rows ρ (1/2) (morseRemainder f x v)ᵀ := by
  have hc := h.correction_bound (hv.trans_lt hw.inside)
  exact h.normalized (hv.trans hw.inside.le) hw hv hc.1 hc.2

theorem bracket_pos (hv : ‖v‖ ≤ r) : 0 < (1+morseRemainder f x v).det := by
  have hr : ExpRows (id : I → I) id ρ (1/2) (morseRemainder f x v) := (h.bracket hw hv).1
  exact hr.det_pos h.control.rate.le

theorem det_pos (hv : ‖v‖ ≤ r) : 0 < morseDet f x v := by
  have ht := hv.trans_lt hw.inside
  rw [morseDet,h.factor ht,Matrix.det_mul]
  exact mul_pos (h.roots v ht.le).pos.det_pos (h.bracket_pos hw hv)

theorem log_smooth (hv : ‖v‖ ≤ r) (n : ℕ) :
    ContDiffAt ℝ n (fun z => log (morseDet f x z)) v :=
  (h.det_smooth (hv.trans_lt hw.inside) n).log (h.det_pos hw hv).ne'

theorem log_factor (hv : ‖v‖ ≤ r) :
    log (morseDet f x v) = log (morseMatrix f x v).det / 2 +
      log (1 + morseRemainder f x v).det := by
  have ht := hv.trans_lt hw.inside
  have hp := (h.roots v ht.le).pos.det_pos.ne'
  rw [morseDet,h.factor ht,Matrix.det_mul,log_mul hp (h.bracket_pos hw hv).ne',
    ← h.square v ht.le,Matrix.det_mul,log_mul hp hp]
  ring

end MorseData
end KS.Flat
