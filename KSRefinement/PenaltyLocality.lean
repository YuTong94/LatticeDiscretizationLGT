import KSRefinement.SlopeLocality
import KSRefinement.FreeLocality
import KSRefinement.PenaltyControl

/-!
# Uniform comparison of rows of the penalized matrix in a local patch
-/
noncomputable section
namespace KS
open Decay Axial Block Finset
open scoped Matrix Classical

theorem Decay.band_gram_change {I J Z : Type} [Fintype J] [PseudoMetricSpace Z]
    {p : I → Z} {q : J → Z} {L K : Matrix J I ℝ} {M D ε : ℝ} (hε : 0 ≤ ε)
    (hL : Band q p D L) (hK : Band q p D K)
    (h : ∀ i, ∑ a, |L a i| ≤ M) (h' : ∀ i, ∑ a, |K a i| ≤ M)
    (i j : I) (hc : ∀ a, dist (q a) (p i) ≤ D → ∀ l, |L a l - K a l| ≤ ε) :
    |(Lᵀ*L) i j - (Kᵀ*K) i j| ≤ ε*(M+M) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (add_le_add (h i) (h' j)) hε))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases ha : dist (q a) (p i) ≤ D
  · rw [show L a i * L a j - K a i * K a j =
        (L a j - K a j)*L a i + (L a i - K a i)*K a j by ring,mul_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hc a ha j) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hc a ha i) (abs_nonneg _))
  have hl := not_not.mp (mt (hL a i) ha)
  have hk := not_not.mp (mt (hK a i) ha)
  rw [hl,hk,zero_mul,zero_mul,sub_self,abs_zero]
  positivity

namespace Flat
variable {S : Schedule} {w ε : ℝ}

theorem normal_penalty_locality (k : ℕ) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B B' : Links, Axial.Regular u B → Axial.Regular u B' →
      ∀ i, NearAt (finePos N T k i) R u B B' → ∀ j,
        let L := baseMatrix N T k B
        let K := baseMatrix N T k B'
        |(Lᵀ*L) i j - (Kᵀ*K) i j| ≤ ε := by
  obtain ⟨r,M,hr,hm,h⟩ := jacobian_rows k
  have hd : 0 < ε/(M+M) := by positivity
  obtain ⟨R,u,hR,hu,hl⟩ := base_locality k hd
  refine ⟨R+4,min u r,by positivity,lt_min hu hr,?_⟩
  intro N T _ _ B B' hb hb' i hi j
  obtain ⟨hg,_,ht⟩ := h N T B (hb.weaken (min_le_right ..)) 0 (by simpa using hr.le)
  obtain ⟨hg',_,ht'⟩ := h N T B' (hb'.weaken (min_le_right ..)) 0 (by simpa using hr.le)
  refine (band_gram_change hd.le (hard_band hg) (hard_band hg') (ht.plain zero_le_one)
    (ht'.plain zero_le_one) i j ?_).trans_eq (div_mul_cancel₀ _ (by positivity))
  intro a ha
  exact hl N T B B' (hb.weaken (min_le_left ..)) (hb'.weaken (min_le_left ..))
    a (hi.recenter (add_le_add_right ha R) (min_le_left ..))

theorem penalty_locality (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hw : 0 < w) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B B' : Links, Axial.Regular u B → Axial.Regular u B' →
      ∀ i, NearAt (finePos N T k i) R u B B' → ∀ m j,
        |penalty N T k A m B w i j - penalty N T k A m B' w i j| ≤ ε := by
  obtain ⟨R,u,hR,hu,hf⟩ := free_entry_locality A hA k (half_pos he)
  obtain ⟨R',u',hR',hu',hl⟩ := normal_penalty_locality k (by positivity : 0 < ε/2/w)
  refine ⟨max R R',min u u',lt_max_of_lt_left hR,lt_min hu hu',?_⟩
  intro N T _ _ B B' hb hb' i hi m j
  have hg := hf N T B B' i (hi.recenter (by rw [dist_self,add_zero]; exact le_max_left ..)
    (min_le_left ..)) m (t := 0) (by simp) j
  have hh := hl N T B B' (hb.weaken (min_le_right ..)) (hb'.weaken (min_le_right ..)) i
    (hi.recenter (by rw [dist_self,add_zero]; exact le_max_right ..) (min_le_right ..)) j
  simp only [penalty,penalized,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hw]
  exact (add_le_add hg (mul_le_mul_of_nonneg_left hh hw.le)).trans_eq
    (by rw [mul_div_cancel₀ _ hw.ne',add_halves])

end Flat
end KS
