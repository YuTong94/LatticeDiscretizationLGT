import KSRefinement.TensorRows
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Absolutely summable coefficient arrays and their transport

A uniform row bound gives an operator on ℓ¹, with the row index
representing the old coefficient. We prove composition by testing on
single coordinates, avoiding any conditional rearrangement of series.
-/

noncomputable section
namespace KS.Rooted
open Real

abbrev Array₁ (I : Type) := lp (fun _ : I => ℝ) 1

variable {I J K : Type}

theorem norm_array (x : Array₁ I) : ‖x‖ = ∑' i, |x i| := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) x

theorem summable_array (x : Array₁ I) : Summable (fun i => |x i|) := by
  simpa using (lp.memℓp x).summable (by simp)

def entry (i : I) : Array₁ I →L[ℝ] ℝ :=
  LinearMap.mkContinuous (⟨⟨fun x => x i,fun _ _ => rfl⟩,fun _ _ => rfl⟩ :
    Array₁ I →ₗ[ℝ] ℝ) 1 fun x =>
    (lp.norm_apply_le_norm one_ne_zero x i).trans_eq (one_mul _).symm

/-- A matrix acts by transporting coefficients from I to J. -/
structure Rows (I J : Type) where
  val : I → J → ℝ
  bound : ℝ
  pos : 0 ≤ bound
  mass : ∀ i, Mass (fun j => |val i j|) bound

namespace Rows
variable (P : Rows I J)

def row (i : I) : Array₁ J := ⟨P.val i,memℓp_gen (by
  simpa using (P.mass i).summable)⟩

@[simp] theorem row_apply (i : I) (j : J) : P.row i j = P.val i j := rfl

theorem row_le (i : I) : ‖P.row i‖ ≤ P.bound := by
  rw [norm_array]
  exact (P.mass i).bound

theorem row_series (x : Array₁ I) :
    Mass (fun i => ‖x i • P.row i‖) (P.bound * ‖x‖) := by
  have h : Mass (fun i => |x i|) ‖x‖ :=
    ⟨fun _ => abs_nonneg _,summable_array x,(norm_array x).symm.le⟩
  apply (h.scale P.pos).smaller (fun i => norm_nonneg _)
  intro i
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (P.row_le i) (abs_nonneg _)

def lin : Array₁ I →ₗ[ℝ] Array₁ J where
  toFun x := ∑' i, x i • P.row i
  map_add' x y := by
    simp only [FunLike.coe_add,Pi.add_apply,add_smul]
    exact ((P.row_series x).summable.of_norm.tsum_add
      (P.row_series y).summable.of_norm)
  map_smul' c x := by
    simp only [FunLike.coe_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
    rw [(P.row_series x).summable.of_norm.tsum_const_smul]

def op : Array₁ I →L[ℝ] Array₁ J :=
  P.lin.mkContinuous P.bound fun x =>
    (norm_tsum_le_tsum_norm (P.row_series x).summable).trans (P.row_series x).bound

theorem op_bound (x : Array₁ I) : ‖P.op x‖ ≤ P.bound * ‖x‖ :=
  (norm_tsum_le_tsum_norm (P.row_series x).summable).trans (P.row_series x).bound

theorem sum (x : Array₁ I) : HasSum (fun i => x i • P.row i) (P.op x) :=
  (P.row_series x).summable.of_norm.hasSum

theorem apply (x : Array₁ I) (j : J) :
    HasSum (fun i => x i * P.val i j) (P.op x j) := (P.sum x).mapL (entry j)

theorem single [DecidableEq I] (i : I) (a : ℝ) :
    P.op (lp.single 1 i a) = a • P.row i := by
  apply (P.sum _).unique
  refine (hasSum_ite_eq i _).congr_fun fun j => ?_
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl,lp.single_apply_self]
  rw [ite_eq_right h,lp.single_apply_ne _ _ _ h,zero_smul]

theorem ext {T R : Array₁ I →L[ℝ] Array₁ J} [DecidableEq I]
    (h : ∀ i (a : ℝ), T (lp.single 1 i a) = R (lp.single 1 i a)) : T = R := by
  apply ContinuousLinearMap.ext
  intro x
  have hs := lp.hasSum_single (by simp) x
  exact (hs.mapL T).unique ((hs.mapL R).congr_fun fun i => h i _)

theorem composition (Q : Rows J K) (R : Rows I K)
    (h : ∀ i k, HasSum (fun j => P.val i j * Q.val j k) (R.val i k)) :
    Q.op.comp P.op = R.op := by
  classical
  apply ext
  intro i a
  rw [ContinuousLinearMap.comp_apply,P.single,R.single,map_smul]
  congr 1
  exact lp.ext (funext fun k => (Q.apply (P.row i) k).unique (h i k))

end Rows
end KS.Rooted
