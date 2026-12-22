import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Quadratic form bounds on an invariant finite-dimensional subspace
-/
noncomputable section
namespace KS
open Module ComplexConjugate
open scoped InnerProductSpace

theorem finite_rayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hs : T.IsSymmetric) (P : Submodule ℂ E) [FiniteDimensional ℂ P]
    (hi : ∀ x ∈ P, T x ∈ P) {a b : ℝ}
    (he : ∀ x ∈ P, x ≠ 0 → ∀ r : ℝ, T x = (r : ℂ) • x → a ≤ r ∧ r ≤ b)
    {x : E} (hx : x ∈ P) :
    a * ‖x‖^2 ≤ (⟪x,T x⟫_ℂ).re ∧ (⟪x,T x⟫_ℂ).re ≤ b * ‖x‖^2 := by
  let A := T.restrict hi
  have hA : A.IsSymmetric := hs.restrict_invariant hi
  let v := hA.eigenvectorBasis rfl
  let r := hA.eigenvalues rfl
  let y : P := ⟨x,hx⟩
  have vb (i : Fin (finrank ℂ P)) : a ≤ r i ∧ r i ≤ b := by
    have hn : (v i).val ≠ 0 := fun h => v.orthonormal.ne_zero i (Subtype.ext h)
    exact he _ (v i).property hn (r i) (congrArg Subtype.val (hA.apply_eigenvectorBasis rfl i))
  have hp' : (⟪y,A y⟫_ℂ).re = ∑ i, r i * ‖⟪v i,y⟫_ℂ‖^2 := by
    rw [← v.sum_inner_mul_inner y (A y), Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hv : A (v i) = (r i : ℂ) • v i := hA.apply_eigenvectorBasis rfl i
    rw [← hA, hv, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm (v i) y,
      mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
      Complex.ofReal_re,Complex.norm_conj]
  change a * ‖y‖ ^ 2 ≤ (⟪y,A y⟫_ℂ).re ∧ (⟪y,A y⟫_ℂ).re ≤ b * ‖y‖ ^ 2
  rw [hp',← v.sum_sq_norm_inner_right y,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (vb i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (vb i).2 (sq_nonneg _)⟩

end KS
