import KSRefinement.SectionRange
import KSRefinement.ApproximateGram

/-!
# A uniform Gram gap at small plaquette curvature

The spectral bound applies throughout a small product box of free
variables. The background can have nontrivial holonomy and both
periods can be arbitrarily short or long.
-/
noncomputable section
namespace KS.Flat
open Cover Cube Axial Decay Real
open Grid (Repeats)
open scoped Classical Matrix

theorem push_rows (k : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ U,
      ExpRows (finePos N T k) (coarsePos N T) 1 A (pushMatrix N T k U) ∧
      ExpRows (coarsePos N T) (finePos N T k) 1 B (pushMatrix N T k U)ᵀ := by
  obtain ⟨C,hc,h⟩ := coarse_growth zero_lt_one
  obtain ⟨F,hf,h'⟩ := fine_growth k zero_lt_one
  obtain ⟨M,hm,he⟩ := push_size k
  obtain ⟨D,_,hd⟩ := push_band k
  refine ⟨exp ((1+1)*D) * C * M,exp ((1+1)*D) * F * M,by positivity,by positivity,?_⟩
  intro N T _ _ U
  exact ⟨(hd N T U).rows (h N T) hm.le (he N T U) zero_le_one,
    (hd N T U).transpose.rows (h' N T) hm.le (fun i j => he N T U j i) zero_le_one⟩

theorem small_defect (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Repeats N T B → Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        let E := hardMatrix N T k B x * pushMatrix N T k B - (1 : Matrix (Target N T) (Target N T) ℝ)
        ExpRows (coarsePos N T) (coarsePos N T) 1 (1/2) E ∧
          ExpRows (coarsePos N T) (coarsePos N T) 1 (1/2) Eᵀ := by
  obtain ⟨D,hd,hr⟩ := push_band k
  obtain ⟨C,hc,hg⟩ := coarse_growth zero_lt_one
  let W := exp ((1+1)*(4+D)) * C
  have hw : 0 < W := by unfold W; positivity
  let ε := (1/2) / W
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨r,h₁,h⟩ := jacobian_defect k hε
  obtain ⟨s,h₂,h'⟩ := box_diff k
  refine ⟨min r s,lt_min h₁ h₂,?_⟩
  intro N T _ _ B hp hb x hx
  have he := h N T B hp (hb.weaken (min_le_left ..)) x (hx.trans (min_le_left ..))
  have hh := h' N T B (hb.weaken (min_le_right ..)) x (hx.trans (min_le_right ..))
  have hf := ((hard_band hh).mul (hr N T B)).sub (Band.one _ (by positivity))
  have hu : W * ε ≤ 1/2 := (mul_div_cancel₀ _ hw.ne').le
  exact ⟨(hf.rows (hg N T) hε.le he zero_le_one).mono hu,
    (hf.transpose.rows (hg N T) hε.le (fun i j => he j i) zero_le_one).mono hu⟩

theorem small_gram (k : ℕ) :
    ∃ r g : ℝ, 0 < r ∧ 0 < g ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Repeats N T B → Axial.Regular r B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ r →
        let L := hardMatrix N T k B x
        Gap g (L*Lᵀ) := by
  obtain ⟨A,B,ha,hb,h⟩ := push_rows k
  obtain ⟨r,hr,he⟩ := small_defect k
  refine ⟨r,1/(4*A*B),hr,by positivity,?_⟩
  intro N T _ _ U hp hu x hx
  obtain ⟨hl,ht⟩ := h N T U
  obtain ⟨hf,hf'⟩ := he N T U hp hu x hx
  exact approximate_gram ha hb zero_le_one hl ht hf hf'

end KS.Flat
