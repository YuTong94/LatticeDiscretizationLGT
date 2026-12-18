import KSRefinement.SliceCount
import KSRefinement.MorseTrace

/-!
# Diagonal bounds for the two logarithms in the hard coarea weight
-/
noncomputable section
namespace KS
open Axial Decay Real Matrix Finset
open scoped Classical Matrix

namespace Decay
variable {I : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {H : Matrix I I ℝ} {η C D : ℝ}

theorem LogBounds.diagonal (h : LogBounds η C D H) (i : I) :
    |matrixLog H i i| ≤ C*D := by
  simpa only [dist_self,mul_zero,exp_zero,one_mul] using h.log.2.1.entry i i

theorem LogBounds.total (h : LogBounds η C D H) :
    |Real.log H.det| ≤ Fintype.card I * (C*D) := by
  rw [← h.log.1,Matrix.trace]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.diagonal i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end Decay

namespace Flat
variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r g η C : ℝ}

@[instance_reducible] def targetMetric (N T : ℕ) [NeZero N] [NeZero T] : PseudoMetricSpace (Target N T) :=
  PseudoMetricSpace.induced (coarsePos N T) inferInstance

theorem gram_log_bounds (k : ℕ) (hg : 0 < g) :
    ∃ s θ A D : ℝ, 0 < s ∧ 0 < θ ∧ 0 < A ∧ 0 < D ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular s B →
        ∀ {r η C : ℝ}, HardChart N T k B r g η C →
        letI := targetMetric N T
        let L := baseMatrix N T k B
        LogBounds θ A D (L*Lᵀ) := by
  obtain ⟨s,M,hs,hm,h⟩ := jacobian_rows k
  obtain ⟨q,hq,hq',hu⟩ := choose_fraction hg (M*M)
  have ht : 0 < q*1/2 := by positivity
  obtain ⟨V,hv,hG⟩ := coarse_growth ht
  have hp : 0 < pencilCost V g := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨s,q*1/2,M*M+1,pencilCost V g,hs,ht,by positivity,hp,?_⟩
  intro N T _ _ B hb r η C hh
  let := targetMetric N T
  let L := baseMatrix N T k B
  obtain ⟨_,hr,hc⟩ := h N T B hb 0 (by simpa using hs.le)
  have he : Rows 1 (M*M) (L*Lᵀ) := hr.mul hc zero_le_one hm.le
  have hy (i j) : (L*Lᵀ) i j = (L*Lᵀ) j i := by
    rw [← transpose_apply (L*Lᵀ) j i,transpose_mul,transpose_transpose]
  have hd : Gap g (L*Lᵀ) := hh.bound.gap
  have hi : Controlled (q*1/2) V g (L*Lᵀ) := by
    intro u hu'
    exact ⟨(hd.shifted u).mul_inv (by linarith),(hd.shifted u).inv_mul (by linarith),
      resolvent_rows hd hg hy he zero_le_one hq.le hq' hu
        (fun i => hG N T (coarsePos N T i)) hu'⟩
  have hM : 0 ≤ M*M := by positivity
  exact (hi.functions hg hv ht.le hM (he.restrict (by linarith)) hd hy).log_bounds
    ht.le hg hv hM

theorem HardChart.rect_log (h : HardChart N T k B r g η C)
    {z : Source N T k → ℝ} (hz : ‖z‖ ≤ r) :
    letI := fineMetric N T k
    LogBounds η (1/2) 2 (1+liftMatrix (baseMatrix N T k B)
      (hardSection N T k B) (hard N T k B) z) := by
  let := fineMetric N T k
  exact small_log h.chart.decay.le (h.chart.rows _ hz) (h.chart.columns _ hz)

end Flat
end KS
