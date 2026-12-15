import KSRefinement.RatioHessian

/-!
# Comparing the averaged Hessians between two ratios

Specializing the transport estimates to identity matrices reduces them
to the ordinary absolute row sum. The volume factor is harmless on cubes.
-/
noncomputable section
namespace KS.Decay.Transfers
open Finset Real
open scoped Matrix
variable {I Z : Type} [PseudoMetricSpace Z] [Fintype I] [DecidableEq I]
  {p : I → Z} {z : Z} {C D : ℝ} {A B : Matrix I I ℝ}

theorem of_entries (h : ∀ i j, ‖A i j - B i j‖ ≤ C) :
    Transfers p z 0 0 (Fintype.card I * C) 1 1 A B := by
  unfold Transfers defect
  rw [Matrix.mul_one,Matrix.one_mul]
  intro i
  simp only [innerWeight,zero_mul,exp_zero,one_mul,Matrix.sub_apply]
  simpa only [sum_const,card_univ,nsmul_eq_mul,Real.norm_eq_abs] using
    sum_le_sum (s := univ) (fun j _ => h i j)

theorem entry_one (h : Transfers p z 0 0 C 1 1 A B) (i j : I) :
    ‖A i j - B i j‖ ≤ C := by
  unfold Transfers defect at h
  rw [Matrix.mul_one,Matrix.one_mul] at h
  simpa only [Matrix.sub_apply,neg_zero,zero_mul,exp_zero,mul_one,Real.norm_eq_abs] using h.entry i j

theorem mulVec_one (h : Transfers p z 0 0 C 1 1 A B) (hc : 0 ≤ C)
    {v : I → ℝ} (hv : ‖v‖ ≤ D) :
    ‖A *ᵥ v - B *ᵥ v‖ ≤ C * D := by
  unfold Transfers defect at h
  rw [Matrix.mul_one,Matrix.one_mul] at h
  rw [← Matrix.sub_mulVec]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc ((norm_nonneg _).trans hv))).mpr fun i => ?_
  simpa only [innerWeight,zero_mul,exp_zero,one_mul,Real.norm_eq_abs] using h.apply hv i

end KS.Decay.Transfers

namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

theorem buffer_pos : 0 < Q.bufferRadius := by
  have hd := Q.domainRadius_pos
  unfold bufferRadius innerRadius
  positivity

theorem average_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ≤ Q.P.σ/2/12 ∧ r ≤ Q.bufferRadius ∧
    ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r →
    let U := cubeInput i x
    Transfers (finePos (i+1) (i+1) k) (Flat.position 0) 0 0
      (u i * ((S.s:ℝ)^(-p))^n) 1 1
      (morseMatrix (Q.energy (j+S.k*n) U) (Q.center (j+S.k*n) U) v)
      (morseMatrix (Q.energy (l+S.k*n) U) (Q.center (l+S.k*n) U) v) := by
  obtain ⟨a,b,ha,hb,u,hu,hh⟩ := Q.shifted_hessian hA h
  refine ⟨min a _,min b _,lt_min ha Q.small_cube,lt_min hb Q.buffer_pos,
    min_le_right ..,min_le_right ..,_,(Subexponential.const zero_le_two).mul
      ((source_majorant k).mul hu),?_⟩
  intro i j l n x hx v hv U
  obtain ⟨hx',hx''⟩ := lt_min_iff.mp hx
  obtain ⟨hv',hv''⟩ := lt_min_iff.mp hv
  have hU : Q.near U := Q.cube_near i hx''.le
  let I := j+S.k*n
  let J := l+S.k*n
  apply integrated_defect (F := Q.weightedPath I U v) (H := Q.weightedPath J U v)
    (Q.weighted_continuous hU hv'' I) (Q.weighted_continuous hU hv'' J)
  intro t ht
  have htv : ‖t • v‖ < b := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv'
  have hw : |morseWeight t| ≤ 2 := by
    rw [morseWeight,abs_le]
    constructor <;> linarith [ht.1,ht.2]
  have h₁ := Transfers.of_entries (p := finePos (i+1) (i+1) k) (z := Flat.position 0)
    (hh i j l n x hx' (t • v) htv)
  refine (h₁.smul (morseWeight t)).weaken le_rfl le_rfl ?_
  have hn := hu.nonneg i
  unfold sourceSize
  exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq (by ring)

end KS.Tile.ShellChart
