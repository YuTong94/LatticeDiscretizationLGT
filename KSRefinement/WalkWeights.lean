import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weights of the one-direction lattice heat semigroup

The first two moments give a dimension-free estimate on the first
difference of a Poisson average. The identities hold at time zero.
-/
noncomputable section
namespace KS.Reconstruction.Walk
open NormedSpace
open scoped Nat
variable {u v t : ℝ}

def weight (u : ℝ) (n : ℕ) := Real.exp (-u) * ((n.factorial:ℝ)⁻¹ * u^n)

theorem weight_nonneg (hu : 0 ≤ u) (n : ℕ) : 0 ≤ weight u n := by
  unfold weight
  positivity

theorem weight_sum (u : ℝ) : HasSum (weight u) 1 := by
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) u).mul_left (Real.exp (-u))
  simpa only [weight,expSeries_apply_eq,smul_eq_mul,← Real.exp_eq_exp_ℝ,
    ← Real.exp_add,neg_add_cancel,Real.exp_zero] using h

theorem weight_step (u : ℝ) (n : ℕ) : ((n:ℝ)+1)*weight u (n+1) = u * weight u n := by
  unfold weight
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have h : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem shifted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}
    (f : ℕ → E) (h : HasSum (fun n : ℕ => weight u n • f (n+1)) a) :
    HasSum (fun n : ℕ => ((n:ℝ) * weight u n) • f n) (u • a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,zero_smul,sub_zero,Nat.cast_succ,
    weight_step,mul_smul]
  exact h.const_smul u

theorem first (u : ℝ) : HasSum (fun n : ℕ => (n:ℝ)*weight u n) u := by
  have h := shifted (u := u) (fun _ => (1:ℝ)) (a := 1)
    (by simpa only [smul_eq_mul,mul_one] using weight_sum u)
  simpa only [smul_eq_mul,mul_one] using h

theorem second (u : ℝ) : HasSum (fun n : ℕ => (n:ℝ)^2 * weight u n) (u*(u+1)) := by
  have h := shifted (u := u) (fun n : ℕ => (n:ℝ)) (a := u+1) (by
    simpa only [smul_eq_mul,Nat.cast_succ,mul_add,add_mul,mul_one,one_mul,mul_comm] using
      (first u).add (weight_sum u))
  simpa only [smul_eq_mul,sq,mul_right_comm _ (weight u _)] using h

theorem variance (u : ℝ) : HasSum (fun n : ℕ => ((n:ℝ)-u)^2 * weight u n) u := by
  have hh := ((second u).sub ((first u).mul_left (2*u))).add ((weight_sum u).mul_left (u^2))
  convert hh using 1
  · funext n
    ring
  ring

theorem majorant (hu : 0 ≤ u) (n : ℕ) :
    2 * Real.sqrt u * |((n:ℝ)-u) * weight u n| ≤
      (((n:ℝ)-u)^2 + u) * weight u n := by
  rw [abs_mul,abs_of_nonneg (weight_nonneg hu n),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg hu n)
  nlinarith only [sq_nonneg (|(n:ℝ)-u| - Real.sqrt u),sq_abs ((n:ℝ)-u),Real.sq_sqrt hu]

theorem majorant_sum (u : ℝ) :
    HasSum (fun n : ℕ => (((n:ℝ)-u)^2 + u) * weight u n) (2*u) := by
  simpa only [add_mul,two_mul,mul_one] using (variance u).add ((weight_sum u).mul_left u)

end KS.Reconstruction.Walk
