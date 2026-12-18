import KSRefinement.WalkWeights

/-!
# Poisson representation for one directed step

This works in an arbitrary real Banach algebra, in particular for
the operator norm on the space of bounded lattice functions.
-/
noncomputable section
namespace KS.Reconstruction.Walk
open NormedSpace
open scoped Nat
variable {u v t : ℝ}
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {S T : A}

def forward (S : A) (u : ℝ) := exp (u • (S - 1))

omit [CompleteSpace A] in
theorem forward_zero (S : A) : forward S 0 = 1 := by rw [forward,zero_smul,exp_zero]

theorem forward_add (S : A) (u v : ℝ) :
    forward S (u+v) = forward S u * forward S v := by
  simp only [forward,add_smul]
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  exact exp_add_of_commute (((Commute.refl _).smul_left u).smul_right v)

theorem forward_exp (S : A) (u : ℝ) :
    forward S u = Real.exp (-u) • exp (u • S) := by
  have he : u • (S-1) = (-u) • (1:A) + u • S := by rw [smul_sub,neg_smul,add_comm,sub_eq_add_neg]
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [forward,he,exp_add_of_commute (((Commute.one_left S).smul_left (-u)).smul_right u),
    ← Algebra.algebraMap_eq_smul_one,← algebraMap_exp_comm,← Real.exp_eq_exp_ℝ,
    ← Algebra.smul_def]

theorem forward_sum (S : A) (u : ℝ) :
    HasSum (fun n : ℕ => weight u n • S^n) (forward S u) := by
  rw [forward_exp]
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) (u • S)).const_smul (Real.exp (-u))
  simpa only [expSeries_apply_eq,smul_pow,smul_smul,weight] using h

theorem forward_shift (S : A) (u : ℝ) :
    HasSum (fun n : ℕ => weight u n • S^(n+1)) (S * forward S u) := by
  simpa only [pow_succ',mul_smul_comm] using (forward_sum S u).mul_left S

theorem forward_difference (S : A) (u : ℝ) :
    HasSum (fun n : ℕ => (((n:ℝ)-u) * weight u n) • S^n)
      (u • ((S-1)*forward S u)) := by
  have h := (shifted (fun n => S^n) (forward_shift S u)).sub
    ((forward_sum S u).const_smul u)
  simpa only [sub_mul,sub_smul,smul_sub,one_mul,smul_smul] using h

variable [NormOneClass A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem powers_contract (h : ‖S‖ ≤ 1) (n : ℕ) : ‖S^n‖ ≤ 1 :=
  (norm_pow_le S n).trans (pow_le_one₀ (norm_nonneg _) h)

theorem forward_contract (h : ‖S‖ ≤ 1) (hu : 0 ≤ u) :
    ‖forward S u‖ ≤ 1 := by
  refine (forward_sum S u).norm_le_of_bounded (weight_sum u) fun n => ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg hu n)]
  exact mul_le_of_le_one_right (weight_nonneg hu n) (powers_contract h n)

theorem forward_gradient (h : ‖S‖ ≤ 1) (hu : 0 < u) :
    Real.sqrt u * ‖(S-1)*forward S u‖ ≤ 1 := by
  have hp := Real.sqrt_pos.mpr hu
  have hb := (forward_difference S u).const_smul (2 * Real.sqrt u)
  have hc := hb.norm_le_of_bounded (majorant_sum u) (by
    intro n
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity :
      0 < 2*Real.sqrt u),← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (powers_contract h n)).trans
      (majorant hu.le n))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hu,
    abs_of_pos (by positivity : 0 < 2*Real.sqrt u)] at hc
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*u)
  linarith only [hc]

end KS.Reconstruction.Walk
