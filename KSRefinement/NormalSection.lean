import KSRefinement.HardRows
import KSRefinement.InverseDecay

/-!
# The orthogonal right inverse in the cell distance

The metric on the row indices is pulled back from their locations.
The inverse Gram matrix is estimated by the existing conjugation
argument at zero shift. Rectangular products then give the same
exponent for the right inverse and both projections.
-/
noncomputable section
namespace KS.Decay
open Real Finset
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [PseudoMetricSpace Z]
  {p : X → Z} {q : Y → Z} {L : Matrix Y X ℝ} {g M η V θ : ℝ}

omit [Fintype X] in
theorem ExpRows.sub {A B : Matrix X Y ℝ} {D : ℝ}
    (h : ExpRows p q η M A) (h' : ExpRows p q η D B) :
    ExpRows p q η (M+D) (A-B) := by
  intro i
  refine le_trans ?_ (add_le_add (h i) (h' i))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (exp_pos _).le

theorem ExpRows.one [DecidableEq X] (p : X → Z) (η : ℝ) : ExpRows p p η 1 1 := by
  intro i
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),abs_zero,mul_zero]
  · simp

variable [DecidableEq Y]

def normal (L : Matrix Y X ℝ) : Matrix X Y ℝ := Lᵀ * (L * Lᵀ)⁻¹

theorem normal_right (h : Gap g (L*Lᵀ)) (hg : 0 < g) : L * normal L = 1 := by
  rw [normal,← Matrix.mul_assoc,h.mul_inv hg]

theorem normal_projection (L : Matrix Y X ℝ) : normal L * L = flatProjection L := by
  rw [normal,Matrix.mul_assoc,flatProjection]

theorem gram_inv_symm (L : Matrix Y X ℝ) : ((L*Lᵀ)⁻¹)ᵀ = (L*Lᵀ)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,Matrix.transpose_mul,Matrix.transpose_transpose]

theorem projection_symm (L : Matrix Y X ℝ) : (flatProjection L)ᵀ = flatProjection L := by
  rw [flatProjection,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
    gram_inv_symm,Matrix.mul_assoc]

theorem gram_inv_rows (h : Gap g (L*Lᵀ)) (hg : 0 < g)
    (hr : ExpRows q p 1 M L) (hc : ExpRows p q 1 M Lᵀ) (hm : 0 ≤ M)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1) (hs : θ * (M*M) ≤ g/2)
    (hv : GrowthAt q (θ/2) V) :
    ExpRows q q (θ/2) (V / (g/2)) (L*Lᵀ)⁻¹ := by
  letI : PseudoMetricSpace Y := PseudoMetricSpace.induced q inferInstance
  have he : Rows 1 (M*M) (L*Lᵀ) := hr.mul hc zero_le_one hm
  have hy (i j) : (L*Lᵀ) i j = (L*Lᵀ) j i := by
    rw [← Matrix.transpose_apply (L*Lᵀ) j i, Matrix.transpose_mul,Matrix.transpose_transpose]
  have hd : ∀ i : Y, ∑ j, exp (-(θ*1/2)*dist i j) ≤ V := by
    rw [mul_one]
    exact fun i => hv (q i)
  have hi := resolvent_rows h hg hy he zero_le_one ht ht' hs hd (u := 0) le_rfl
  rw [mul_one,add_zero,shift,zero_smul,add_zero] at hi
  exact hi

theorem normal_rows (hr : ExpRows q p η M L) (hc : ExpRows p q η M Lᵀ)
    (hi : ExpRows q q η V (L*Lᵀ)⁻¹) (hm : 0 ≤ M) (hv : 0 ≤ V) (hη : 0 ≤ η) :
    ExpRows p q η (M*V) (normal L) ∧ ExpRows q p η (M*V) (normal L)ᵀ := by
  refine ⟨hc.mul hi hη hv,?_⟩
  rw [normal,Matrix.transpose_mul,gram_inv_symm,Matrix.transpose_transpose,mul_comm M]
  exact hi.mul hr hη hm

theorem projection_rows [DecidableEq X] (hr : ExpRows q p η M L)
    (hn : ExpRows p q η V (normal L)) (hm : 0 ≤ M) (hη : 0 ≤ η) :
    ExpRows p p η (V*M) (flatProjection L) ∧
      ExpRows p p η (1+V*M) (1-flatProjection L) := by
  have hp := hn.mul hr hη hm
  rw [normal_projection] at hp
  exact ⟨hp,(ExpRows.one p η).sub hp⟩

end KS.Decay
