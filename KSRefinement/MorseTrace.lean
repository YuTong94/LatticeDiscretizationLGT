import KSRefinement.ClassicalCoordinates
import KSRefinement.LogLocal

/-!
# The two trace logarithms of the forward Jacobian

The scalar density at a coordinate is the sum of the two diagonal
contributions. Each is bounded independently of the volume.
-/
noncomputable section
namespace KS.Flat
open Decay Axial Real Finset
open scoped Matrix Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def morseLogEntry (f : (I → ℝ) → ℝ) (x v : I → ℝ) (i : I) :=
  matrixLog (morseMatrix f x v) i i / 2 + matrixLog (1 + morseRemainder f x v) i i

namespace MorseParameters

def logCost (d : MorseParameters) := (d.U+1)*pencilCost d.W d.b/2 + 1

variable {d : MorseParameters} {N T k : ℕ} [NeZero N] [NeZero T] {B : Links}
  {δ : ℝ} {f : (Source N T k → ℝ) → ℝ} {x v : Source N T k → ℝ}

namespace Valid
variable (h : d.Valid N T k B δ f x)
include h

theorem logarithms (hv : ‖v‖ ≤ d.domain) :
    letI := fineMetric N T k
    LogBounds d.η (d.U+1) (pencilCost d.W d.b) (morseMatrix f x v) ∧
    LogBounds d.ρ (1/2) 2 (1 + morseRemainder f x v) := by
  letI := fineMetric N T k
  have hf : Functions d.η d.W d.b d.U (morseMatrix f x v) :=
    h.1.average v (hv.trans d.window.inside.le)
  have hc := h.2.bracket d.window hv
  exact ⟨hf.log_bounds d.rate.le d.gap d.numerator d.forward.le,
    small_log d.decay.le hc.1 hc.2⟩

theorem trace_log (hv : ‖v‖ ≤ d.domain) :
    log (morseDet f x v) = ∑ i, morseLogEntry f x v i := by
  letI := fineMetric N T k
  obtain ⟨ha,hb⟩ := h.logarithms hv
  rw [h.2.log_factor d.window hv,← ha.log.1,← hb.log.1]
  simp only [Matrix.trace,Matrix.diag_apply,morseLogEntry,Finset.sum_add_distrib,Finset.sum_div]

theorem entry_bound (hv : ‖v‖ ≤ d.domain) (i : Source N T k) :
    |morseLogEntry f x v i| ≤ d.logCost := by
  letI := fineMetric N T k
  obtain ⟨ha,hb⟩ := h.logarithms hv
  have hu := ha.log.2.1.entry i i
  have ht := hb.log.2.1.entry i i
  simp only [dist_self,mul_zero,exp_zero,one_mul] at hu ht
  unfold morseLogEntry logCost
  refine (abs_add_le _ _).trans (add_le_add ?_ (ht.trans (by norm_num)))
  rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right hu zero_le_two

end Valid
end MorseParameters
end KS.Flat
