import KSRefinement.SmallPlaquetteGram

/-!
# Exponentially weighted rows of the constraint matrices

The difference of Jacobians can be made arbitrarily small in the
same norm in which the nonlinear chart will be solved.
-/
noncomputable section
namespace KS
open Decay Real Finset
open scoped Matrix Classical

theorem Decay.ExpRows.restrict {I J Z : Type} [Fintype J] [PseudoMetricSpace Z]
    {p : I → Z} {q : J → Z} {A : Matrix I J ℝ} {M η ν : ℝ}
    (h : ExpRows p q η M A) (hle : ν ≤ η) : ExpRows p q ν M A := by
  intro i
  refine (sum_le_sum fun j _ => ?_).trans (h i)
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle dist_nonneg)) (abs_nonneg _)

namespace Flat
open Axial

theorem jacobian_rows (k : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        let L := hardMatrix N T k B x
        DifferentiableAt ℝ (hard N T k B) x ∧
          ExpRows (coarsePos N T) (finePos N T k) 1 M L ∧
          ExpRows (finePos N T k) (coarsePos N T) 1 M Lᵀ := by
  obtain ⟨C,hc,h⟩ := coarse_growth zero_lt_one
  obtain ⟨F,hf,h'⟩ := fine_growth k zero_lt_one
  obtain ⟨r,M,hr,hm,he⟩ := jacobian_size k
  refine ⟨r,exp ((1+1)*4) * max F C * M,hr,by positivity,?_⟩
  intro N T _ _ B hb x hx
  obtain ⟨hd,hb'⟩ := he N T B hb x hx
  have hh := hard_band hd
  exact ⟨hd,hh.rows (fun z => (h' N T z).trans (le_max_left _ C)) hm.le hb' zero_le_one,
    hh.transpose.rows (fun z => (h N T z).trans (le_max_right F _)) hm.le
      (fun i j => hb' j i) zero_le_one⟩

theorem difference_rows (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        let E := hardMatrix N T k B x - hardMatrix N T k B 0
        ExpRows (coarsePos N T) (finePos N T k) 1 ε E ∧
          ExpRows (finePos N T k) (coarsePos N T) 1 ε Eᵀ := by
  obtain ⟨C,hc,h⟩ := coarse_growth zero_lt_one
  obtain ⟨F,hf,h'⟩ := fine_growth k zero_lt_one
  let W := exp ((1+1)*4) * max F C
  have hw : 0 < W := by unfold W; positivity
  have hp := div_pos hε hw
  obtain ⟨r,hr,he⟩ := jacobian_change k hp
  obtain ⟨s,hs,hd⟩ := box_diff k
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro N T _ _ B hb x hx
  have hl := hd N T B (hb.weaken (min_le_right ..))
  have hh := (hard_band (hl x (hx.trans (min_le_right ..)))).sub
    (hard_band (hl 0 (by rw [norm_zero]; exact hs.le)))
  have hu : W * (ε / W) ≤ ε := (mul_div_cancel₀ _ hw.ne').le
  have hb' := he N T B (hb.weaken (min_le_left ..)) x (hx.trans (min_le_left ..))
  exact ⟨(hh.rows (fun z => (h' N T z).trans (le_max_left _ C)) hp.le hb' zero_le_one).mono hu,
    (hh.transpose.rows (fun z => (h N T z).trans (le_max_right F _)) hp.le
      (fun i j => hb' j i) zero_le_one).mono hu⟩

end Flat
end KS
