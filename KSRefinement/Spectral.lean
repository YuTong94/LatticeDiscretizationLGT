import KSRefinement.InverseDecay
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A common eigenbasis for the inverse square root and the resolvent

Coercivity makes a real symmetric matrix positive definite. We diagonalize
it once and use the same orthogonal change of basis for every real shift
of the form t². The entries can then be integrated term by term.
-/

noncomputable section
namespace KS.Decay

open Matrix

variable {X : Type} [Fintype X] {g : ℝ} {H : Matrix X X ℝ}

/-- A positive lower bound on the quadratic form gives strict positivity. -/
theorem Gap.posDef (gap : Gap g H) (hg : 0 < g) (symm : ∀ i j, H i j = H j i) :
    H.PosDef := by
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, ?_⟩
  · simpa using symm j i
  · intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hm : 0 < mass v :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    have h := (mul_pos hg hm).trans_le (gap v)
    rw [quad_as_mulVec] at h
    simpa [dotProduct] using h

variable [DecidableEq X]

/-- The positive square root, its inverse and all the shifted inverses
are functions of one diagonal matrix in a common orthonormal basis. -/
theorem spectral_resolvent (hg : 0 < g) (gap : Gap g H) (symm : ∀ i j, H i j = H j i) :
    ∃ (S T U : Matrix X X ℝ) (d : X → ℝ),
      S.PosDef ∧ S * S = H ∧ S * T = 1 ∧ T * S = 1 ∧
      (∀ k, 0 < d k) ∧ U * Uᵀ = 1 ∧ H = U * Matrix.diagonal d * Uᵀ ∧
      (∀ i j, T i j = ∑ k, (U i k * U j k) * (Real.sqrt (d k))⁻¹) ∧
      (∀ (t : ℝ) (i j : X), (shift H (t^2))⁻¹ i j =
        ∑ k, (U i k * U j k) * (d k + t^2)⁻¹) := by
  have hP := gap.posDef hg symm
  let U : Matrix X X ℝ := hP.1.eigenvectorUnitary.1
  let d := hP.1.eigenvalues
  let rep (f : X → ℝ) := U * Matrix.diagonal f * star U
  have hU : star U * U = 1 := hP.1.eigenvectorUnitary.property.1
  have hU' : U * star U = 1 := hP.1.eigenvectorUnitary.property.2
  have heig : H = rep d := hP.1.spectral_theorem
  have hd : ∀ k, 0 < d k := hP.eigenvalues_pos
  have hmul (f b : X → ℝ) : rep f * rep b = rep (fun k => f k * b k) := by
    unfold rep
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U * diagonal f),
      hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f), Matrix.diagonal_mul_diagonal]
  have hone : rep (fun _ => 1) = 1 := by
    unfold rep
    rw [Matrix.diagonal_one, Matrix.mul_one, hU']
  have hinv (f : X → ℝ) (hf : ∀ k, 0 < f k) :
      rep f * rep (fun k => (f k)⁻¹) = 1 := by
    rw [hmul, show (fun k => f k * (f k)⁻¹) = (fun _ => (1 : ℝ)) from
      funext fun k => mul_inv_cancel₀ (hf k).ne', hone]
  have hentry (f : X → ℝ) (i j : X) : rep f i j =
      ∑ k, (U i k * U j k) * f k := by
    unfold rep
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
    ring
  let r : X → ℝ := fun k => Real.sqrt (d k)
  have hr : ∀ k, 0 < r k := fun k => Real.sqrt_pos.2 (hd k)
  have hR : (Matrix.diagonal r).PosDef := by
    refine ⟨Matrix.isHermitian_diagonal_of_self_adjoint _ ?_, ?_⟩
    · exact funext fun _ => star_trivial _
    · intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec_diagonal]
      have mul_eq (k : X) : v k * (r k * v k) = r k * (v k)^2 := by ring
      simp_rw [mul_eq]
      exact Finset.sum_pos' (fun k _ => mul_nonneg (hr k).le (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (hr i) (sq_pos_of_ne_zero hi)⟩
  have htr : star U = Uᵀ := (Matrix.star_eq_conjTranspose U).trans
    (Matrix.conjTranspose_eq_transpose_of_trivial U)
  refine ⟨rep r, rep (fun k => (r k)⁻¹), U, d, ?_, ?_, hinv r hr, ?_, hd,
    htr ▸ hU', by rw [← htr]; exact heig, hentry _, ?_⟩
  · apply hR.mul_mul_conjTranspose_same (B := U)
    intro v w eq
    have hh := congrArg (fun x => x ᵥ* star U) eq
    simpa only [Matrix.vecMul_vecMul, hU', Matrix.vecMul_one] using hh
  · rw [hmul, show (fun k => r k * r k) = d from
      funext fun k => Real.mul_self_sqrt (hd k).le]
    exact heig.symm
  · rw [hmul, show (fun k => (r k)⁻¹ * r k) = (fun _ => (1 : ℝ)) from
      funext fun k => inv_mul_cancel₀ (hr k).ne', hone]
  · intro t i j
    have hs : shift H (t^2) = rep (fun k => d k + t^2) := by
      unfold shift rep
      rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hU']
      exact congrArg (fun x => x + t^2 • (1 : Matrix X X ℝ)) heig
    have hi : (shift H (t^2))⁻¹ = rep (fun k => (d k + t^2)⁻¹) := by
      apply Matrix.inv_eq_right_inv
      rw [hs]
      exact hinv _ (fun k => add_pos_of_pos_of_nonneg (hd k) (sq_nonneg t))
    rw [hi]
    exact hentry _ i j

end KS.Decay
