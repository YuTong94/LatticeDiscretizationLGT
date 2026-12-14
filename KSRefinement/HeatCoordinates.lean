import KSRefinement.RealKernel

/-!
# Heat evolution in spectral coordinates

The diagonal action holds for the entire resolvent eigenspace, including
all possible degeneracies. Comparing coefficients of continuous rows gives
pointwise composition of the heat kernels.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Set Real ComplexConjugate MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] {G a s t : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem eq_of_coeff {f g : CF N}
    (h : ∀ i, ⟪B.b i,liftC N f⟫_ℂ = ⟪B.b i,liftC N g⟫_ℂ) : f = g := by
  apply lift_inj N
  have hf := B.b.hasSum_repr (liftC N f)
  simp only [HilbertBasis.repr_apply_apply,h] at hf
  have hg := B.b.hasSum_repr (liftC N g)
  simp only [HilbertBasis.repr_apply_apply] at hg
  exact hf.unique hg

theorem coeff (ht : 0 ≤ t) (f : CF N) (i : ℕ) :
    ⟪B.b i,liftC N (B.S t f)⟫_ℂ = (exp (-t*B.energy i) : ℂ) * ⟪B.b i,liftC N f⟫_ℂ := by
  let L := (innerSL ℂ (B.b i)).comp (liftC N)
  let R := (exp (-t*B.energy i) : ℂ) • L
  change (L.comp (B.S t)) f = R f
  refine B.induction_on f (isClosed_eq (L.comp (B.S t)).continuous R.continuous) fun g hg => ?_
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    change ⟪B.b i,liftC N (B.S t (B.φ j))⟫_ℂ = _ * ⟪B.b i,liftC N (B.φ j)⟫_ℂ
    rw [B.diagonal_action ht,map_smul,inner_smul_right,B.lift]
    by_cases hij : i = j
    · rw [hij]
    rw [B.b.orthonormal.inner_eq_zero hij,mul_zero,mul_zero]
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ _ a => rw [map_smul,map_smul,a]

theorem eigenspace (ht : 0 ≤ t) {E : ℝ} {f : CF N}
    (hf : (model N hG a).R (((1+E:ℝ) : ℂ) • liftC N f) = liftC N f) :
    B.S t f = (exp (-t*E) : ℂ) • f := by
  apply B.eq_of_coeff
  intro i
  rw [B.coeff ht,map_smul,inner_smul_right]
  have he := (model N hG a).R_symmetric.apply_clm (((1+B.energy i:ℝ):ℂ) • B.b i)
    (((1+E:ℝ):ℂ) • liftC N f)
  rw [(B.state i).solve,hf,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at he
  rcases mul_eq_mul_right_iff.mp he with he|hz
  · have h : E = B.energy i := add_left_cancel (Complex.ofReal_injective he)
    rw [h]
  rw [hz,mul_zero,mul_zero]

theorem row_coeff (ht : 0 < t) (U : Config N) (i : ℕ) :
    ⟪B.b i,liftC N ((B.K t).curry U)⟫_ℂ =
      (exp (-t*B.energy i) : ℂ) * conj (B.φ i U) := by
  have hr : star ((B.K t).curry U) = (B.K t).curry U := by
    ext V : 1
    change conj (B.K t (U,V)) = B.K t (U,V)
    rw [← B.real_k ht,Complex.conj_ofReal]
  rw [← inner_conj_symm,← B.lift i,← avg_inner,hr,← Kernel.apply,← B.at_pos ht,
    B.diagonal_action ht.le,ContinuousMap.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]

theorem row_evolution (hs : 0 < s) (ht : 0 < t) (U : Config N) :
    B.S t ((B.K s).curry U) = (B.K (s+t)).curry U := by
  apply B.eq_of_coeff
  intro i
  rw [B.coeff ht.le,B.row_coeff hs,B.row_coeff (add_pos hs ht),
    ← mul_assoc,← Complex.ofReal_mul,← exp_add,
    show -t*B.energy i + -s*B.energy i = -(s+t)*B.energy i by ring]

theorem compose (hs : 0 < s) (ht : 0 < t) (U V : Config N) :
    B.k (s+t) U V = ∫ W, B.k s U W * B.k t W V ∂spatialHaar N := by
  apply Complex.ofReal_injective
  rw [B.real_k (add_pos hs ht),← integral_complex_ofReal]
  change (B.K (s+t)).curry U V = _
  rw [← B.row_evolution hs ht,B.action ht]
  apply integral_congr_ae
  refine ae_of_all _ fun W => ?_
  dsimp only [ContinuousMap.curry_apply]
  rw [Complex.ofReal_mul,B.symmetric ht W V,B.real_k hs,B.real_k ht,mul_comm]

end KS.Hamiltonian.Poly.Family
