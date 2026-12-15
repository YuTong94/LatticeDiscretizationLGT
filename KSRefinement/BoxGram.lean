import KSRefinement.BoxPair

/-!
# Cross-period comparison of the coarea Gram logarithm

The rectangular constraint matrix and its transpose both have matching
interior entries. Resolvent comparison only uses the gap on each torus
separately. No periodic embedding of either lattice into the other is needed.
-/
noncomputable section
namespace KS.Tile
open Flat Cover Grid Cube Axial ShellChart Decay Real Finset Block
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R η C D : ℝ} {B V : Links}

namespace Box

def BaseRows (N T k : ℕ) [NeZero N] [NeZero T] (C : ℝ) (B : Links) :=
  let L := baseMatrix N T k B
  DifferentiableAt ℝ (Flat.hard N T k B) 0 ∧
    ExpRows (coarsePos N T) (finePos N T k) 1 C L ∧
    ExpRows (finePos N T k) (coarsePos N T) 1 C Lᵀ

theorem base_rows (k : ℕ) :
    ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular s B → BaseRows N T k C B := by
  obtain ⟨s,C,hs,hC,h⟩ := jacobian_rows k
  exact ⟨s,C,hs,hC,fun N T _ _ B hb => h N T B hb 0 (by simpa using hs.le)⟩

def gramCostBound (η C : ℝ) := C * edgeCost η C + edgeCost η C * C

theorem gramCostBound_pos (η : ℝ) (hc : 0 < C) : 0 < gramCostBound η C := by
  unfold gramCostBound edgeCost
  positivity

theorem Agrees.base (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : BaseRows N T k C B) (hw : BaseRows M P k C V)
    (hη : 0 ≤ η) (hc : 0 ≤ C) :
    let E := coarseMap z y hz hy
    let F := fineMap k z y hz hy
    let A := baseMatrix N T k B
    let D := baseMatrix M P k V
    Transfers (coarsePos N T) (Flat.position z) R η (edgeCost η C) E.mat F.mat A D ∧
    Transfers (finePos N T k) (Flat.position z) R η (edgeCost η C) F.mat E.mat Aᵀ Dᵀ :=
  h.transfer hz hy (fun _ _ => rfl) hb hv hx.1 hw.1 hx.2.1 hx.2.2 hw.2.1 hw.2.2 hη hc

theorem Agrees.gram (h : Agrees z y R B V) (hz : Fits N T R) (hy : Fits M P R)
    (hb : Repeats N T B) (hv : Repeats M P V)
    (hx : BaseRows N T k C B) (hw : BaseRows M P k C V)
    (hη : 0 ≤ η) (ht : η ≤ 1) (hc : 0 ≤ C) :
    let E := coarseMap z y hz hy
    let A := baseMatrix N T k B
    let D := baseMatrix M P k V
    Transfers (coarsePos N T) (Flat.position z) R η (gramCostBound η C)
      E.mat E.mat (A*Aᵀ) (D*Dᵀ) := by
  obtain ⟨ha,ha'⟩ := h.base hz hy hb hv hx hw hη hc
  exact ha.mul ha' hx.2.1 (hw.2.2.plain zero_le_one) hη ht (by unfold edgeCost; positivity) hc

end Box

namespace ShellChart
open Box

theorem gramRoot_sum (k : ℕ) (U : SpaceTime N T) (z : Point N T) :
    gramRoot k U z =
      ∑ c : Fin 3, ∑ i : Fin 3, matrixLog (gramMatrix k U) ((z,i),c) ((z,i),c) / 2 := by
  rw [gramRoot,collectAt,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type_right]
  simp

theorem gramRoot_bound {U : SpaceTime N T} {W : SpaceTime M P}
    (hz : Box.Fits N T R) (hy : Box.Fits M P R) (hr : 0 ≤ R)
    (h : Transfers (coarsePos N T) (Flat.position z) R η D
      (coarseMap z y hz hy).mat (coarseMap z y hz hy).mat
      (matrixLog (gramMatrix k U)) (matrixLog (gramMatrix k W))) :
    |gramRoot k U z - gramRoot k W y| ≤ 9*(D/2) * exp (-η*R) := by
  let E := coarseMap z y hz hy
  have he (c i : Fin 3) :
      |matrixLog (gramMatrix k U) ((z,i),c) ((z,i),c) / 2 -
        matrixLog (gramMatrix k W) ((y,i),c) ((y,i),c) / 2| ≤ D / 2 * exp (-η*R) := by
    have hi : dist (Flat.position z) (coarsePos N T ((z,i),c)) ≤ R := by
      simpa [coarsePos] using hr
    have ht := E.transfer_entry E h hi hi
    have hs : E.send ((z,i),c) = ((y,i),c) := by simp [E,coarseMap,copyTarget,copy_center]
    rw [hs,coarsePos,dist_self,sub_zero] at ht
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  rw [gramRoot_sum,gramRoot_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun c _ => ?_).trans (b := ∑ _c : Fin 3, ∑ _i : Fin 3, D/2 * exp (-η*R)) ?_)
  · rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => he c i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)


theorem chart_lift {S : Schedule} {A : Interaction S} (Q : ShellChart A k)
    {U : SpaceTime N T} (hu : Q.near U) :
    HardChart N T k (lift U) Q.R.r Q.R.g Q.R.η Q.R.C := by
  have hh := Q.R.valid.chart N T _ (Q.field_regular hu)
  rwa [readB,coarseField,(Torus.chart _ _).pack_read] at hh

theorem gramMatrix_lift (k : ℕ) (U : SpaceTime N T) :
    gramMatrix k U = baseMatrix N T k (lift U) * (baseMatrix N T k (lift U))ᵀ := by
  rw [gramMatrix,readB,coarseField,(Torus.chart _ _).pack_read]

theorem gram_comparison {S : Schedule} {A : Interaction S} (Q : ShellChart A k) :
    ∃ s η C : ℝ, 0 < s ∧ 0 < η ∧ 0 < C ∧
      ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
      ∀ (U : SpaceTime N T) (W : SpaceTime M P),
      Axial.Regular s (lift U) → Axial.Regular s (lift W) →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R →
      Box.Fits N T R → Box.Fits M P R → Agrees z y R (lift U) (lift W) →
      |gramRoot k U z - gramRoot k W y| ≤ C * exp (-η*R) := by
  obtain ⟨a,C,ha,hC,h₁⟩ := base_rows k
  obtain ⟨b,θ,L,D,hb,hθ,_,hD,h₂⟩ := gram_log_bounds k Q.R.positive.2.2
  let η := min 1 θ
  have hη : 0 < η := lt_min zero_lt_one hθ
  have hp := gramCostBound_pos η hC
  refine ⟨min a (min b (Q.P.σ/2)),η,9*(D * gramCostBound η C * D / 2),
    lt_min ha (lt_min hb (half_pos Q.P.small)),hη,by positivity,?_⟩
  intro N T M P _ _ _ _ U W hu hw z y R hr hz hy he
  have hm := he.gram hz hy (repeats U) (repeats W)
    (h₁ N T _ (hu.weaken (min_le_left ..))) (h₁ M P _ (hw.weaken (min_le_left ..)))
    hη.le (min_le_left ..) hC.le
  letI := targetMetric N T
  letI := targetMetric M P
  have h₃ := h₂ N T (lift U) (hu.weaken ((min_le_right ..).trans (min_le_left ..)))
    (Q.chart_lift (hu.weaken ((min_le_right ..).trans (min_le_right ..))))
  have h₄ := h₂ M P (lift W) (hw.weaken ((min_le_right ..).trans (min_le_left ..)))
    (Q.chart_lift (hw.weaken ((min_le_right ..).trans (min_le_right ..))))
  apply gramRoot_bound (z := z) (y := y) hz hy hr
  rw [gramMatrix_lift,gramMatrix_lift]
  exact hm.log h₄ h₃.regular (θ := θ) (fun t ht => h₃.inverse _ ht) hη.le (min_le_right ..) hp.le

end ShellChart
end KS.Tile
