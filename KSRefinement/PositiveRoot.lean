import KSRefinement.PenalizedGap
import KSRefinement.Sylvester

/-!
# The positive root and a lower bound on its Sylvester operator

We use the unique positive semidefinite square root. Its spectral gap
follows directly from the row bound on its inverse, by completing a square.
-/
noncomputable section
namespace KS.Decay
open Matrix Real
variable {X : Type} [Fintype X] [DecidableEq X] {S T H : Matrix X X ℝ}
  {η A D b U W : ℝ}

open scoped Classical in
def positiveRoot (H : Matrix X X ℝ) :=
  if h : H.PosSemidef then h.sqrt else 0

theorem positiveRoot_of_square (hs : S.PosDef) (h : S*S = H) :
    positiveRoot H = S := by
  have hp : H.PosSemidef := by
    rw [← h]
    refine ⟨by rw [IsHermitian,conjTranspose_mul,hs.isHermitian.eq],fun v => ?_⟩
    rw [star_trivial,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      ← conjTranspose_eq_transpose_of_trivial,hs.isHermitian.eq,mass_dot]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [positiveRoot,dif_pos hp]
  exact (hs.posSemidef.eq_sqrt_of_sq_eq hp ((pow_two S).trans h)).symm

omit [DecidableEq X] in
theorem transpose_posDef (hs : S.PosDef) : Sᵀ = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hs.isHermitian.eq

theorem posDef_inverse (hs : S.PosDef) : S*S⁻¹ = 1 ∧ S⁻¹*S = 1 :=
  ⟨mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne'),
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs.det_pos.ne')⟩

theorem gap_of_inverse_form (hs : S.PosDef) (hd : 0 < D)
    (h : ∀ v, quad S⁻¹ v ≤ D * mass v) : Gap D⁻¹ S := by
  intro v
  have hi : S *ᵥ S⁻¹ *ᵥ v = v := by
    rw [mulVec_mulVec,(posDef_inverse hs).1,one_mulVec]
  have hc : (S⁻¹ *ᵥ v) ⬝ᵥ S *ᵥ v = mass v := by
    rw [dotProduct_mulVec,← mulVec_transpose,transpose_posDef hs,hi,mass_dot]
  have hp := hs.posSemidef.2 (D • v - S⁻¹ *ᵥ v)
  simp only [star_trivial,mulVec_sub,mulVec_smul,hi,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hc,mass_dot] at hp
  rw [dotProduct_comm (S⁻¹ *ᵥ v) v] at hp
  have hu := h v
  rw [quad_as_mulVec] at hu ⊢
  change v ⬝ᵥ S⁻¹ *ᵥ v ≤ _ at hu
  change _ ≤ v ⬝ᵥ S *ᵥ v
  rw [inv_mul_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ hd
  linarith

variable [PseudoMetricSpace X]

structure RootBound (η A D : ℝ) (S : Matrix X X ℝ) : Prop where
  pos : S.PosDef
  rows : Rows η A S
  inverse : Rows η D S⁻¹

theorem Functions.root (h : Functions η W b U H) :
    RootBound η (U*(W/sqrt (b/2))) (W/sqrt (b/2)) (positiveRoot H) ∧
    positiveRoot H * positiveRoot H = H := by
  obtain ⟨S,T,_,_,hs,he,_,ht,hi,hr,_⟩ := h.2.2.2
  rw [positiveRoot_of_square hs he]
  exact ⟨⟨hs,hr,by rw [inv_eq_left_inv ht]; exact hi⟩,he⟩

theorem RootBound.gap (h : RootBound η A D S) (he : 0 ≤ η) (hd : 0 < D) :
    Gap D⁻¹ S := by
  have hr : ExpRows (id : X → X) id η D S⁻¹ := h.inverse
  exact gap_of_inverse_form h.pos hd (hr.quad_le he (transpose_posDef h.pos.inv))

theorem RootBound.pair (hs : RootBound η A D S) (ht : RootBound η A D T)
    (he : 0 ≤ η) (hd : 0 < D) :
    Gap (D⁻¹+D⁻¹) (sylvester S T) ∧ Rows η (A+A) (sylvester S T) ∧
      ∀ i j, sylvester S T i j = sylvester S T j i :=
  ⟨sylvester_gap (hs.gap he hd) (ht.gap he hd),sylvester_rows hs.rows ht.rows,
    sylvester_symm (transpose_posDef hs.pos) (transpose_posDef ht.pos)⟩

end KS.Decay
