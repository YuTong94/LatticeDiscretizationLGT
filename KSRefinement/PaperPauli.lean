import KSRefinement.Hamiltonian
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.Matrix.Normed

/-!
# The Pauli basis in the fundamental representation

The three imaginary quaternion axes map to i times the Pauli matrices
in reverse order. The half angles below fix the sign and the factor of
two in the one-parameter subgroups used for the electric energy.
-/

noncomputable section
namespace KS.Paper
open Wilson Hamiltonian Real

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def pauli (j : Fin 3) : Mat :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] j

def T (j : Fin 3) : Mat := (-Complex.I / 2) • pauli j

theorem metric (i j : Fin 3) :
    (-2:ℂ) * (T i * T j).trace = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [T,pauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

private def mat (q : Quaternion ℝ) : Mat :=
  !![⟨q.re,q.imI⟩,⟨q.imJ,q.imK⟩;⟨-q.imJ,q.imK⟩,⟨q.re,-q.imI⟩]

private theorem qone : (1 : Quaternion ℝ) = ⟨1,0,0,0⟩ := rfl
private theorem qzero : (0 : Quaternion ℝ) = ⟨0,0,0,0⟩ := rfl

private def rep : Quaternion ℝ →ₐ[ℝ] Mat where
  toFun := mat
  map_one' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]
  map_mul' := by
    intro p q
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [mat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  map_zero' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat]
  map_add' := by
    intro p q
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [mat] <;> ring
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [mat,Complex.real_smul]

private theorem rep_axis (j : Fin 3) :
    rep ((-(1/2):ℝ) • axisQ j.rev) = T j := by
  change mat _ = _
  apply Matrix.ext
  intro k l
  fin_cases j <;> fin_cases k <;> fin_cases l <;> apply Complex.ext <;>
    norm_num [axisQ,Fin.rev,mat,T,pauli,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem circle_exp (j : Fin 3) (t : ℝ) :
    circle j t = NormedSpace.exp ((t/2) • axisQ j) := by
  have hr : (axisQ j).re = 0 := by fin_cases j <;> rfl
  have h := congrArg norm (axisQ_sq j)
  rw [norm_mul,norm_neg,norm_one] at h
  have hn : ‖axisQ j‖ = 1 := by nlinarith only [h,norm_nonneg (axisQ j)]
  unfold circle
  generalize t/2 = x
  by_cases hx : x = 0
  · simp [hx]
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [hr]),norm_smul,hn,mul_one,
    Real.norm_eq_abs,Real.cos_abs,smul_smul]
  have hs : sin |x| / |x| * x = sin x := by
    rcases lt_or_gt_of_ne hx with ht|ht
    · rw [abs_of_neg ht,Real.sin_neg,neg_div_neg_eq,mul_comm,mul_div_cancel₀ _ hx]
    · rw [abs_of_pos ht,div_mul_cancel₀ _ hx]
  rw [hs,← Quaternion.coe_mul_eq_smul,mul_one]

def rotation (j : Fin 3) (t : ℝ) : SU2 :=
  ⟨circle j.rev (-t), circle_unit _ _⟩

theorem rotation_matrix (j : Fin 3) (t : ℝ) :
    fundamental (rotation j t) = NormedSpace.exp (t • T j) := by
  let : SeminormedRing Mat := Matrix.linftyOpSemiNormedRing
  let : NormedRing Mat := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ Mat := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℚ (Quaternion ℝ) := .restrictScalars ℚ ℝ _
  have hc : Continuous rep := rep.toLinearMap.continuous_of_finiteDimensional
  change rep (circle j.rev (-t)) = _
  rw [circle_exp,NormedSpace.map_exp rep hc,← rep_axis,← map_smul,smul_smul]
  ring_nf
  rfl

end KS.Paper
