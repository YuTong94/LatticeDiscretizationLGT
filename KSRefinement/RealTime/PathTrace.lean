import KSRefinement.RealTime.PathColumns
import KSRefinement.RealTime.ColumnTrace

/-!
# The diagonal of a weighted path kernel is the trace of its operator

Split its final heat edge into two positive halves. The trailing
multipliers at the closing vertex act on the second half in reverse
order after taking the adjoint. This includes a closing gap of zero.
-/
noncomputable section
namespace KS.RealTime
open MeasureTheory Wilson Hamiltonian Real Function
open scoped InnerProductSpace

variable {α : Type} {N : ℕ} [NeZero N] (M : Model N) (γ : α → Rectangle) (n : ℕ)

namespace Arc
variable {t : ℝ} {K L : SlabKernel (N*2^n)}

theorem closed_trace (hk : StepKernel (M.spectrum n) K t)
    (hl : StepKernel (M.spectrum n) L (t/2)) (ht : 0 < t) (p : Code α) (r : List α) :
    Gibbs.HasTrace ((ensemble M γ n).path t (p ++ none :: r.map some))
      ((∫ U, kernel (spatialHaar _) K (loop M γ n) p U U * finalMarks (loop M γ n) r U
        ∂spatialHaar (N*2^n) : ℝ):ℂ) := by
  let : IsProbabilityMeasure (spatialHaar (N*2^n)) := Projection.config_probability _
  let P := ensemble M γ n
  let F := P.path t p * P.heat (t/2)
  let H := P.heat (t/2) * P.path t (r.map some)
  have hu := half_pos ht
  have hF := path_columns M γ n hk hl ht hu p
  have hG := path_columns M γ n hk hl ht hu (r.reverse.map some)
  have h := kernel_trace F H hF hG fun i x =>
    (P.path_adjoint t r _ _).trans (P.heat_inner _ _ hu.le)
  have he : P.path t (p ++ none :: r.map some) = F * H := by
    rw [P.path_append,Ensemble.path]
    unfold F H
    rw [mul_assoc,← mul_assoc (P.heat _),P.heat_add hu.le hu.le,add_halves]
  rw [show ensemble M γ n = P from rfl,he]
  refine Eq.mpr (congrArg (Gibbs.HasTrace (F*H)) ?_) h
  congr 1
  rw [split_terminal hk.cont hl.cont (loop_cont M γ n) (hk.half hl)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [Kernel.comp,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [extend_labels,finalMarks_reverse,hl.symm V U]
  ring

end Arc
end KS.RealTime
