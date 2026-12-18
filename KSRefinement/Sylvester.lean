import KSRefinement.InverseConsequences

/-!
# The Sylvester equation as a gapped system on pairs of indices

The max metric on pairs keeps the two one-coordinate actions at
the original exponential rate. Each contributes its own spectral gap.
-/
noncomputable section
namespace KS.Decay
open Finset Real
open scoped Matrix
variable {X : Type} [Fintype X] [DecidableEq X]
  {S T : Matrix X X ℝ} {b c η U V : ℝ}

def entries (A : Matrix X X ℝ) : X × X → ℝ := fun p => A p.1 p.2

def assemble (x : X × X → ℝ) : Matrix X X ℝ := Matrix.of (fun i j => x (i,j))

def sylvester (S T : Matrix X X ℝ) : Matrix (X × X) (X × X) ℝ :=
  Matrix.of fun p q => (if p.2 = q.2 then S p.1 q.1 else 0) +
    (if p.1 = q.1 then T p.2 q.2 else 0)

omit [Fintype X] in
theorem sylvester_symm (hs : Sᵀ = S) (ht : Tᵀ = T) (p q : X × X) :
    sylvester S T p q = sylvester S T q p := by
  have h₁ : S p.1 q.1 = S q.1 p.1 := congrArg (fun M => M q.1 p.1) hs
  have h₂ : T p.2 q.2 = T q.2 p.2 := congrArg (fun M => M q.2 p.2) ht
  simp only [sylvester,Matrix.of_apply,h₁,h₂,eq_comm (a := p.1),eq_comm (a := p.2)]

theorem sylvester_apply (S T : Matrix X X ℝ) (x : X × X → ℝ) (i j : X) :
    (sylvester S T *ᵥ x) (i,j) =
      (S *ᵥ fun k => x (k,j)) i + (T *ᵥ fun k => x (i,k)) j := by
  simp [sylvester,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,add_mul,
    ite_mul,sum_add_distrib]

theorem sylvester_matrix (S T A : Matrix X X ℝ) :
    sylvester S T *ᵥ entries A = entries (S*A + A*Tᵀ) := by
  ext ⟨i,j⟩
  rw [sylvester_apply]
  simp only [Matrix.mulVec,dotProduct,entries,Matrix.add_apply,Matrix.mul_apply,
    Matrix.transpose_apply,mul_comm (T j _)]

theorem sylvester_gap (hs : Gap b S) (ht : Gap c T) :
    Gap (b+c) (sylvester S T) := by
  intro x
  rw [add_mul,quad_as_mulVec,Fintype.sum_prod_type]
  simp only [sylvester_apply,mul_add,sum_add_distrib]
  apply add_le_add
  · rw [mass,Fintype.sum_prod_type_right,mul_sum,sum_comm (s := univ)
      (t := univ) (f := fun i j => x (i,j) * (S *ᵥ fun k => x (k,j)) i)]
    refine sum_le_sum fun j _ => ?_
    simpa only [quad_as_mulVec,mass] using hs (fun i => x (i,j))
  · rw [mass,Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa only [quad_as_mulVec,mass] using ht (fun j => x (i,j))

variable [PseudoMetricSpace X]

theorem sylvester_rows (hs : Rows η U S) (ht : Rows η V T) :
    Rows η (U+V) (sylvester S T) := by
  rintro ⟨i,j⟩
  refine le_trans (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (abs_add_le (if j = q.2 then S i q.1 else 0) (if i = q.1 then T j q.2 else 0)) (exp_pos _).le) ?_
  simp only [mul_add,sum_add_distrib]
  apply add_le_add
  · rw [Fintype.sum_prod_type]
    simpa [Prod.dist_eq,apply_ite abs,mul_ite,dist_nonneg] using! hs i
  · rw [Fintype.sum_prod_type_right]
    simpa [Prod.dist_eq,apply_ite abs,mul_ite,dist_nonneg] using! ht j

omit [DecidableEq X] in
theorem pair_growth (he : 0 ≤ η)
    (h : ∀ i : X, ∑ j, exp (-η * dist i j) ≤ U) (p : X × X) :
    ∑ q, exp (-(2*η) * dist p q) ≤ U*U := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul (h p.1) (h p.2)
    (sum_nonneg fun _ _ => (exp_pos _).le) ((sum_nonneg fun _ _ => (exp_pos _).le).trans (h p.1)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← exp_add,exp_le_exp,Prod.dist_eq]
  dsimp
  nlinarith [le_max_left (dist p.1 i) (dist p.2 j),le_max_right (dist p.1 i) (dist p.2 j)]

end KS.Decay
