import KSRefinement.PenalizedGap
import KSRefinement.UniformMinimum

/-!
# A uniform penalty at identity and spatial bounds on its perturbations
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block
open scoped Matrix Classical

variable {S : Schedule} {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {m : ℕ}
    {r g η C w b : ℝ} {A : Interaction S}

def penalty (N T k : ℕ) [NeZero N] [NeZero T] (A : Interaction S) (m : ℕ) (B : Links) (w : ℝ) :=
  penalized w (baseMatrix N T k B) (hessian (freeEnergy A m 0 B) 0)

theorem penalty_symm (N T k : ℕ) [NeZero N] [NeZero T] (A : Interaction S) (hA : A.Regular)
    (m : ℕ) (B : Links) (w : ℝ) : (penalty N T k A m B w)ᵀ = penalty N T k A m B w :=
  penalized_symm (hessian_symm (freeEnergy_smooth A hA m 2 (by simp) B (by norm_num)))

theorem penalty_rows (A : Interaction S) (hA : A.Regular) (k : ℕ) (hw : 0 ≤ w) :
    ∃ r θ U : ℝ, 0 < r ∧ 0 < θ ∧ 0 ≤ U ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular r B → ∀ m,
        ExpRows (finePos N T k) (finePos N T k) θ U (penalty N T k A m B w) := by
  obtain ⟨U,_,hu,_,hf⟩ := free_rows A hA k
  obtain ⟨r,C,hr,hc,h⟩ := jacobian_rows k
  have hm := S.positive
  have ht : 0 < min (S.μ/12) 1 := by positivity
  refine ⟨r,_,U+w*(C*C),hr,ht,by positivity,?_⟩
  intro N T _ _ B hB m
  obtain ⟨_,hl,ht'⟩ := h N T B hB 0 (by simpa using hr.le)
  exact penalized_rows ((hf N T B m (t := 0) (by simp) 0 0 (by norm_num) (by norm_num)).1.restrict
    (min_le_left ..)) (hl.restrict (min_le_right ..)) (ht'.restrict (min_le_right ..))
      hc.le ht.le hw

theorem penalty_gap (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ w e : ℝ, 0 < w ∧ 0 < e ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      Gap e (penalty N T k A m 1 w) := by
  obtain ⟨U,_,hu,_,hf⟩ := free_rows A hA k
  obtain ⟨r,g,η,C,hr,_,hη,_,hc,h⟩ := hard_chart k
  obtain ⟨b,hb,hg⟩ := classical_gap S k
  have hm := S.positive
  have ht : 0 < min (S.μ/12) η := by positivity
  refine ⟨(U+1/2)*(C*C),b/2,by positivity,half_pos hb,?_⟩
  intro N T _ _ m
  have hi := h N T 1 (fun _ _ _ _ => rfl) (identity_flat.weaken hr.le)
  have hg' := hg N T m
  rw [← identity_reference A hA] at hg'
  have hs := hessian_symm (freeEnergy_smooth A hA m 2 (t := 0) (by simp) 1
    (z := (0 : Source N T k → ℝ)) (by norm_num))
  refine penalized_gap hg' ?_
    ((hf N T 1 m (t := 0) (by simp) 0 0 (by norm_num) (by norm_num)).1.restrict (min_le_left ..))
    hs ht.le hu (hi.bound.sectionRows.restrict (min_le_right ..))
      (hi.bound.sectionColumns.restrict (min_le_right ..)) hc.le
  intro x
  rw [freeEnergy_one,(classical_hessian A hA N T k m).2.2]
  exact (mul_nonneg (mul_nonneg zero_le_two (SlabTime.coerciveRate_pos S.short.1).le)
    (mass_nonneg _)).trans (gaussian_lower S.short (by positivity) x)

theorem HardChart.reference_gap (h : HardChart N T k B r g η C)
    (hg : Gap b (penalty N T k A m B w)) :
    Gap (min b 1) (referenceHessian N T k B (freeEnergy A m 0 B)) :=
  projected_gap hg h.bound.right

end KS.Flat
