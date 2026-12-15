import KSRefinement.GramLog

/-!
# Absolute bounds on the coarea and Morse logarithms
-/
noncomputable section
namespace KS.Flat
open Axial Decay Real Finset
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {r g η C : ℝ}

theorem HardChart.log_weight (h : HardChart N T k B r g η C)
    {z : Source N T k → ℝ} (hz : ‖z‖ ≤ r) :
    let L := baseMatrix N T k B
    log (hardWeight N T k B z) =
      -(log (L*Lᵀ).det/2) - log (rectDet L (hardSection N T k B) (hard N T k B) z) := by
  dsimp only
  have hg : 0 < (baseMatrix N T k B * (baseMatrix N T k B)ᵀ).det :=
    gram_det_pos h.bound.gap h.gap
  have hr := h.chart.rect_pos hz
  rw [hardWeight,levelWeight,gramWeight,
    log_mul (inv_pos.mpr (sqrt_pos.mpr hg)).ne' (inv_pos.mpr hr).ne',
    log_inv,log_sqrt hg.le,log_inv,sub_eq_add_neg]

theorem HardChart.log_weight_bound (h : HardChart N T k B r g η C)
    {z : Source N T k → ℝ} (hz : ‖z‖ ≤ r) {θ A D : ℝ}
    (hh : letI := targetMetric N T
          let L := baseMatrix N T k B
          LogBounds θ A D (L*Lᵀ)) :
    |log (hardWeight N T k B z)| ≤ Fintype.card (Source N T k) * (A*D/2+1) := by
  letI := targetMetric N T
  letI := fineMetric N T k
  have ha := hh.total.trans (mul_le_mul_of_nonneg_right h.target_card (mul_nonneg hh.size hh.cost))
  have hb := (h.rect_log hz).total
  rw [h.log_weight hz]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact (add_le_add (div_le_div_of_nonneg_right ha zero_le_two) hb).trans_eq (by ring)

theorem hard_weight_bound (k : ℕ) (g : ℝ) :
    ∃ s D : ℝ, 0 < s ∧ 0 ≤ D ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular s B →
        ∀ {r η C : ℝ}, HardChart N T k B r g η C → ∀ z : Source N T k → ℝ, ‖z‖ ≤ r →
        |log (hardWeight N T k B z)| ≤ Fintype.card (Source N T k) * D := by
  by_cases hg : 0 < g
  · obtain ⟨s,θ,A,D,hs,_,ha,hd,h⟩ := gram_log_bounds k hg
    refine ⟨s,A*D/2+1,hs,by positivity,?_⟩
    intro N T _ _ B hb r η C hh z hz
    exact hh.log_weight_bound hz (h N T B hb hh)
  refine ⟨1,0,one_pos,le_rfl,?_⟩
  intro N T _ _ B hb r η C hh
  exact (hg hh.gap).elim

theorem MorseParameters.Valid.log_total {d : MorseParameters} {δ : ℝ}
    {f : (Source N T k → ℝ) → ℝ} {x v : Source N T k → ℝ}
    (h : d.Valid N T k B δ f x) (hv : ‖v‖ ≤ d.domain) :
    |log (morseDet f x v)| ≤ Fintype.card (Source N T k) * d.logCost := by
  rw [h.trace_log hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h.entry_bound hv i).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

end KS.Flat
