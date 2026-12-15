import KSRefinement.LargePenalty
import KSRefinement.RepeatEnergy

/-!
# The classical reference gap for all periods and small plaquettes

The threshold in the local comparison is removed by repetition. This
does not require a single periodic frame trivializing the background.
-/
noncomputable section
namespace KS.Flat
open Axial Grid Decay Block
open scoped Matrix Classical

variable {S : Schedule} {N T k L m : ℕ} [NeZero N] [NeZero T] [NeZero L]
    {A : Interaction S} {B : Links} {w e : ℝ}

theorem descend_penalty (hA : A.Regular) (hp : Repeats N T B)
    (hd : DifferentiableAt ℝ (hard N T k B) 0)
    (he : DifferentiableAt ℝ (hard (N*L) (T*L) k B) 0)
    (hg : Gap e (penalty (N*L) (T*L) k A m B w)) :
    Gap e (penalty N T k A m B w) := by
  intro x
  have h := hg (repeatFine N T k L x)
  rw [fine_mass_repeat,penalty_repeat hp hd he A hA,mul_left_comm e] at h
  exact le_of_mul_le_mul_left h (pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _)

theorem uniform_penalty (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ w e d : ℝ, 0 < w ∧ 0 < e ∧ 0 < d ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B → Axial.Regular d B → ∀ m,
        Gap e (penalty N T k A m B w) := by
  obtain ⟨w,e,d,K,hw,he,hd,h⟩ := large_penalty A hA k
  obtain ⟨r,hr,hf⟩ := box_diff k
  refine ⟨w,e,min d r,hw,he,lt_min hd hr,?_⟩
  intro N T _ _ B hp hb m
  have hn : K < N*(K+1) :=
    (Nat.lt_succ_self K).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos N))
  have ht : K < T*(K+1) :=
    (Nat.lt_succ_self K).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos T))
  have hg := h _ _ hn ht B (hp.enlarge (dvd_mul_right ..) (dvd_mul_right ..))
    (hb.weaken (min_le_left ..)) m
  have hu := hb.weaken (min_le_right d r)
  exact descend_penalty hA hp (hf N T B hu 0 (by simpa using hr.le))
    (hf _ _ B hu 0 (by simpa using hr.le)) hg

theorem classical_reference_gap (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ e d : ℝ, 0 < e ∧ 0 < d ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B → Axial.Regular d B → ∀ m,
        Gap e (referenceHessian N T k B (freeEnergy A m 0 B)) := by
  obtain ⟨_,e,d,_,he,hd,h⟩ := uniform_penalty A hA k
  obtain ⟨r,_,_,_,hr,_,_,_,_,hc⟩ := hard_chart k
  refine ⟨min e 1,min d r,lt_min he one_pos,lt_min hd hr,?_⟩
  intro N T _ _ B hp hb m
  exact (hc N T B hp (hb.weaken (min_le_right ..))).reference_gap
    (h N T B hp (hb.weaken (min_le_left ..)) m)

/-- For the classical action, the uniform spectral estimates, interior
minimum in Gaussian coordinates, and energy identity (8) now require
no additional spectral or minimizer input. -/
theorem uniform_classical_minimum (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ r C a c b L η W H : ℝ, 0 < r ∧ 0 < C ∧ 0 < a ∧ 0 < c ∧ 0 < b ∧ 0 ≤ L ∧
      0 < η ∧ 0 < W ∧ 0 < H ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Repeats N T B → ∀ {δ : ℝ},
      0 ≤ δ → δ ≤ c → Axial.Regular δ B → ∀ m,
      ∃ x, EnergyWell N T k B (constrainedEnergy A m 0 B r) r C δ a b L η W H x := by
  obtain ⟨e,d,he,hd,h⟩ := classical_reference_gap A hA k
  obtain ⟨r,C,a,c,L,η,W,H,hr,hC,ha,hc,hL,hη,hW,hH,hm⟩ := uniform_minimum A hA k he
  refine ⟨r,C,a,min c d,e/4,L,η,W,H,hr,hC,ha,lt_min hc hd,by positivity,hL,hη,hW,hH,?_⟩
  intro N T _ _ B hp δ hδ hu hb m
  exact hm N T B hp hδ (hu.trans (min_le_left ..)) hb m (by simp)
    (h N T B hp (hb.weaken (hu.trans (min_le_right ..))) m)

end KS.Flat
