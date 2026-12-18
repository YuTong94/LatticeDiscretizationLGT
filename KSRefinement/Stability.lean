import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 10. Stability prefactor on successful histories

Set `y = log(1/b)` and `z = log(1/S)`. The four exponentials in `reduce`
come from the linear mismatch in (T2) and the three deterministic errors
in (H2) for the choice `δ = b^(1/10)`. The lemma assumes this pointwise
comparison and eliminates the realization-dependent parameter `M`.
-/

noncomputable section
namespace KS.Stability

open Real

/-- A coefficient independent of both mesh scales. The extra unit absorbs
the growth of the linear error multiplier in (T2). -/
def amplitude (A : ℝ) : ℝ := A * (1 + A) ^ (1000000 : ℕ) + 1

private theorem amplitude_aux {A : ℝ} (hA : 1 ≤ A) (k : ℕ) :
    0 < A * (1 + A) ^ k + 1 := by
  have hp : 0 < A := by linarith
  positivity

theorem amplitude_pos {A : ℝ} (hA : 1 ≤ A) : 0 < amplitude A := by
  unfold amplitude
  generalize (1000000 : ℕ) = k
  exact amplitude_aux hA k

/-- Keep the power symbolic to avoid expanding the large integer exponent. -/
private theorem prefactor {A M z : ℝ} (k : ℕ) (hA : 1 ≤ A)
    (hz : 0 ≤ z) (hM : 1 ≤ M) (hm : M ≤ A * exp (10 * z))
    (hk : 1 ≤ (k : ℝ)) :
    A * (1 + M) ^ k + 10 * z ≤
      (A * (1 + A) ^ k + 1) * exp ((k : ℝ) * (10 * z)) := by
  have ha : 0 ≤ A := by linarith
  have hone : 1 ≤ exp (10 * z) := by
    exact (show 1 ≤ 10 * z + 1 by linarith).trans (Real.add_one_le_exp _)
  have hbase : 1 + M ≤ (1 + A) * exp (10 * z) := by
    rw [add_mul, one_mul]
    exact add_le_add hone hm
  have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + M) hbase k
  rw [mul_pow, ← Real.exp_natCast_mul] at hpow
  have hlin : 10 * z ≤ exp ((k : ℝ) * (10 * z)) := by
    have hle := le_mul_of_one_le_left (by positivity : 0 ≤ 10 * z) hk
    exact (hle.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)
  rw [add_mul, one_mul, mul_assoc A]
  exact add_le_add (mul_le_mul_of_nonneg_left hpow ha) hlin

private theorem errors {A M y z : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hm : M ≤ A * exp (10 * z)) :
    M * exp (-9*y/100) + exp (-17*y/1000) + exp (-947*y/1000) +
      exp (-18735*y/10000) ≤ (A+3) * exp (10*z - 17*y/1000) := by
  have ha : M * exp (-9*y/100) ≤ A * exp (10*z - 17*y/1000) := by
    have hA0 : 0 ≤ A := by linarith
    calc
      _ ≤ A * exp (10*z) * exp (-9*y/100) :=
        mul_le_mul_of_nonneg_right hm (exp_pos _).le
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hA0
  have hb : exp (-17*y/1000) ≤ exp (10*z - 17*y/1000) := exp_le_exp.mpr (by linarith)
  have hc : exp (-947*y/1000) ≤ exp (10*z - 17*y/1000) := exp_le_exp.mpr (by linarith)
  have hd : exp (-18735*y/10000) ≤ exp (10*z - 17*y/1000) := exp_le_exp.mpr (by linarith)
  exact (add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans_eq (by ring)

private theorem reduceAux (k : ℕ) (hk : 1 ≤ (k : ℝ)) {A M y z err : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hM : 1 ≤ M) (hm : M ≤ A * Real.exp (10*z))
    (h : err ≤ Real.exp (A * (1+M)^k) *
      (M * Real.exp (-9*y/100) + Real.exp (-17*y/1000) + Real.exp (-947*y/1000) +
        Real.exp (-18735*y/10000))) :
    err ≤ (A+3) * Real.exp ((A * (1 + A) ^ k + 1) * Real.exp ((k : ℝ) * (10*z)) - 17*y/1000) := by
  have hb := prefactor k hA hz hM hm hk
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (errors hA hy hz hm)
    (exp_pos (A * (1 + M) ^ k)).le).trans
  rw [mul_left_comm, ← exp_add, ← add_sub_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub_right hb _))
    (by linarith only [hA])

/-- Reduction of the pointwise Wilson-flow estimate to the uniform term of
(L2). The exceptional probability and likelihood ratio are handled separately. -/
theorem reduce {A M y z err : ℝ} (hA : 1 ≤ A) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hM : 1 ≤ M) (hm : M ≤ A * Real.exp (10*z))
    (h : err ≤ Real.exp (A * (1+M)^(1000000:ℕ)) *
      (M * Real.exp (-9*y/100) + Real.exp (-17*y/1000) + Real.exp (-947*y/1000) +
        Real.exp (-18735*y/10000))) :
    err ≤ (A+3) * Real.exp (amplitude A * Real.exp (10000000*z) - 17*y/1000) := by
  have he : ((1000000 : ℕ) : ℝ) * (10*z) = 10000000*z := by
    rw [← mul_assoc]
    norm_num
  rw [← he]
  exact reduceAux 1000000 (by norm_num) hA hy hz hM hm h

end KS.Stability
