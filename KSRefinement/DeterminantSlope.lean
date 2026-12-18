import KSRefinement.LevelDeterminant

/-!
# Jacobi's formula along a real parameter

At identity every nonidentity permutation has at least two vanishing
factors. Left multiplication by the frozen inverse gives the formula
at any invertible matrix, without a choice of eigenbasis.
-/
noncomputable section
namespace KS.Decay
open Matrix Finset Real

variable {X : Type} [Fintype X] [DecidableEq X]
  {A : ℝ → Matrix X X ℝ} {B : Matrix X X ℝ} {t : ℝ}

omit [Fintype X] in
private theorem second_move (σ : Equiv.Perm X) (hs : σ ≠ 1) (i : X) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hs
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (h (σ i) hi))
  exact h j hj

theorem det_derivative_one (ha : A t = 1)
    (hd : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => (A u).det) B.trace t := by
  let term (σ : Equiv.Perm X) (u : ℝ) :=
    (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ∏ i, A u (σ i) i
  have hterm (σ : Equiv.Perm X) :
      HasDerivAt (term σ) (if σ = 1 then B.trace else 0) t := by
    have hh := (HasDerivAt.fun_finsetProd (u := univ) (fun i (_ : i ∈ univ) =>
      hd (σ i) i)).const_mul (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ)
    convert hh using 1
    split
    · next h =>
        subst σ
        simp [ha,Matrix.trace]
    · next h =>
        have he (i : X) : ∏ j ∈ univ.erase i, A t (σ j) j = 0 := by
          obtain ⟨j,hj,hj'⟩ := second_move σ h i
          exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩) (by rw [ha,one_apply_ne hj'])
        simp only [he,zero_smul,sum_const_zero,mul_zero]
  have hh := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) => hterm σ
  simpa only [sum_ite_eq',mem_univ,ite_true,term,← det_apply'] using hh

theorem det_derivative (ha : (A t).det ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => (A u).det) ((A t).det * ((A t)⁻¹*B).trace) t := by
  have hinv := isUnit_iff_ne_zero.mpr ha
  have he (u : ℝ) : (A u).det = (A t).det * ((A t)⁻¹ * A u).det := by
    rw [← det_mul,← Matrix.mul_assoc,mul_nonsing_inv _ hinv,Matrix.one_mul]
  rw [show (fun u => (A u).det) = (fun u => (A t).det * ((A t)⁻¹ * A u).det) from funext he]
  refine (det_derivative_one (A := fun u => (A t)⁻¹ * A u) (B := (A t)⁻¹ * B)
    (nonsing_inv_mul _ hinv) ?_).const_mul _
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun k _ => (hd k j).const_mul ((A t)⁻¹ i k))

theorem log_det_derivative (ha : (A t).det ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun u => A u i j) (B i j) t) :
    HasDerivAt (fun u => log (A u).det) ((A t)⁻¹*B).trace t := by
  simpa only [mul_div_cancel_left₀ _ ha] using (det_derivative ha hd).log ha

end KS.Decay
