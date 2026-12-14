import KSRefinement.Parseval
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Gibbs operator and the trace in any countable Hilbert basis

A summable sequence of nonnegative weights defines a norm-convergent
series of weighted rank-one projections. For any bounded insertion, the
diagonal of the product sums to the same number in every Hilbert basis.
The exchange of the two infinite sums follows from Parseval.
-/

noncomputable section
namespace KS.Gibbs
open scoped InnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (e : HilbertBasis ℕ ℂ E) (w : ℕ → ℝ)

def term (i : ℕ) : E →L[ℂ] E := (w i : ℂ) • (innerSL ℂ (e i)).smulRight (e i)

def operator : E →L[ℂ] E := ∑' i, term e w i

variable {w} (hw : ∀ i, 0 ≤ w i) (hs : Summable w)

include hw hs in
theorem expansion : HasSum (term e w) (operator e w) := by
  letI : CompleteSpace E := e.repr.toIsometryEquiv.completeSpace
  apply Summable.hasSum
  apply Summable.of_norm_bounded w hs
  intro i
  apply ContinuousLinearMap.opNorm_le_bound _ (hw i)
  intro x
  change ‖(w i : ℂ) • (⟪e i, x⟫_ℂ • e i)‖ ≤ w i * ‖x‖
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i),
    e.orthonormal.norm_eq_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  simpa only [e.orthonormal.norm_eq_one, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (e i) x

include hw hs in
theorem eigen (i : ℕ) : operator e w (e i) = (w i : ℂ) • e i := by
  have h := (expansion e hw hs).mapL (ContinuousLinearMap.apply ℂ E (e i))
  refine h.tsum_eq.symm.trans ?_
  rw [tsum_eq_single i]
  · simp [term, innerSL_apply, orthonormal_iff_ite.mp e.orthonormal]
  · intro j hji
    simp [term, innerSL_apply, e.orthonormal.inner_eq_zero hji]

/-- The trace is characterized by convergence of every diagonal to one value. -/
def HasTrace (A : E →L[ℂ] E) (z : ℂ) : Prop :=
  ∀ b : HilbertBasis ℕ ℂ E, HasSum (fun j => ⟪b j, A (b j)⟫_ℂ) z

variable (b : HilbertBasis ℕ ℂ E)

include hw hs in
private theorem double_sum (v : ℕ → E) {C : ℝ} (hv : ∀ i, ‖v i‖ ≤ C) :
    Summable (fun p : ℕ × ℕ => (w p.1 : ℂ) *
      (⟪v p.1, b p.2⟫_ℂ * ⟪b p.2, e p.1⟫_ℂ)) := by
  let g := fun p : ℕ × ℕ => w p.1 *
    (‖⟪v p.1, b p.2⟫_ℂ‖^2 + ‖⟪e p.1, b p.2⟫_ℂ‖^2)
  have hg (i : ℕ) : HasSum (fun j => g (i,j)) (w i * (‖v i‖^2 + 1)) := by
    simpa only [g, e.orthonormal.norm_eq_one, one_pow] using
      ((Parseval.squares b (v i)).add (Parseval.squares b (e i))).mul_left (w i)
  have h : Summable g := by
    refine (summable_prod_of_nonneg (f := g) (fun p => mul_nonneg (hw p.1)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mpr ⟨fun i => (hg i).summable, ?_⟩
    change Summable (fun i => ∑' j, g (i,j))
    simp_rw [fun i => (hg i).tsum_eq]
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (by positivity)) _
      (hs.mul_right (C^2 + 1))
    exact fun i => mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hv i) 2) _) (hw i)
  apply Summable.of_norm_bounded g h
  rintro ⟨i,j⟩
  simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i),
    norm_inner_symm (b j) (e i)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  nlinarith [sq_nonneg (‖⟪v i, b j⟫_ℂ‖ - ‖⟪e i, b j⟫_ℂ‖)]

include hw hs in
theorem trace_mul (A : E →L[ℂ] E) :
    HasTrace ((operator e w).comp A) (∑' i, (w i : ℂ) * ⟪e i, A (e i)⟫_ℂ) := by
  letI : CompleteSpace E := e.repr.toIsometryEquiv.completeSpace
  intro b
  let v := fun i => adjoint A (e i)
  let f := fun p : ℕ × ℕ => (w p.1 : ℂ) * (⟪v p.1, b p.2⟫_ℂ * ⟪b p.2, e p.1⟫_ℂ)
  have h : Summable f := double_sum e hw hs b v (C := ‖adjoint A‖)
    (fun i => by simpa only [e.orthonormal.norm_eq_one, mul_one] using
      (adjoint A).le_opNorm (e i))
  have hr (i : ℕ) : HasSum (fun j => f (i,j)) ((w i : ℂ) * ⟪e i, A (e i)⟫_ℂ) := by
    rw [← adjoint_inner_left]
    exact (b.hasSum_inner_mul_inner (v i) (e i)).mul_left (w i : ℂ)
  have hc (j : ℕ) : HasSum (fun i => f (i,j)) ⟪b j, (operator e w).comp A (b j)⟫_ℂ := by
    have h₁ := ((expansion e hw hs).mapL
      (ContinuousLinearMap.apply ℂ E (A (b j)))).mapL (innerSL ℂ (b j))
    refine h₁.congr_fun ?_
    intro i
    change (w i : ℂ) * (⟪adjoint A (e i), b j⟫_ℂ * ⟪b j, e i⟫_ℂ) =
      ⟪b j, (w i : ℂ) • (⟪e i, A (b j)⟫_ℂ • e i)⟫_ℂ
    rw [adjoint_inner_left, inner_smul_right, inner_smul_right]
  rw [(h.hasSum.prod_fiberwise hr).tsum_eq]
  have h' : HasSum (fun p : ℕ × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h.hasSum
  exact h'.prod_fiberwise hc

include hw hs in
theorem trace : HasTrace (operator e w) (↑(∑' i, w i) : ℂ) := by
  simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply,
    orthonormal_iff_ite.mp e.orthonormal, if_true, mul_one, Complex.ofReal_tsum]
    using trace_mul e hw hs (ContinuousLinearMap.id ℂ E)

end KS.Gibbs
