import KSRefinement.PenaltyLocality
import KSRefinement.Windows

/-!
# From a local entry estimate to a comparison on each window
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block Real Finset
open scoped Matrix Classical

variable {S : Schedule} {w M ε : ℝ}

theorem penalty_patch (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hw : 0 < w) (hM : 0 < M) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B B' : Links, Axial.Regular u B → Axial.Regular u B' →
      ∀ z : Center N T, NearAt z R u B B' → ∀ m i,
        ∑ j, (if dist (finePos N T k i) z < M ∧ dist (finePos N T k j) z < M
          then |penalty N T k A m B w i j - penalty N T k A m B' w i j| else 0) ≤ ε := by
  obtain ⟨G,hG,hg⟩ := fine_growth k zero_lt_one
  obtain ⟨R,u,hR,hu,h⟩ := penalty_locality A hA k hw
    (by positivity : 0 < ε/G*exp (-M))
  refine ⟨R+M,u,add_pos hR hM,hu,?_⟩
  intro N T _ _ B B' hb hb' z hz m i
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hg N T z)
    (show 0 ≤ ε/G by positivity)).trans_eq (div_mul_cancel₀ _ hG.ne'))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i hi
    have hr := hz.recenter (add_le_add_right hi.1.le R) le_rfl
    apply (h N T B B' hb hb' i hr m j).trans
    rw [dist_comm z]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hi.2])) (by positivity)
  positivity

end KS.Flat
