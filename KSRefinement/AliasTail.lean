import KSRefinement.FiberIdentities
import Mathlib.Analysis.PSeries

/-!
# Summability over all aliases with a half-derivative to spare

Representatives 0,…,N−1 require a two-sided estimate. At both ends of
the interval the scaled chord controls the distance to the nearer end.
-/

noncomputable section
namespace KS.Fiber
open Finset Real Tent
open scoped ComplexConjugate

variable {N : ℕ}

def side (j : Fin N) := min j.val (N - j.val)

def wave (x : ℝ) (j : Fin N) := (N:ℂ) * (phase ((x+2*π*j.val)/N) - 1)

theorem chord_side (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π) (j : Fin N) :
    2*(side j:ℝ) ≤ ‖wave x j‖ := by
  by_cases hj : j.val = 0
  · simp [side,hj]
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let y := (x+2*π*j.val)/N
  have hy : (N:ℝ)*y = x+2*π*j.val := mul_div_cancel₀ _ hn.ne'
  have hk : (1:ℝ) ≤ j.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hl : (j.val:ℝ)+1 ≤ N := by exact_mod_cast j.isLt
  have h₁ : π * side j ≤ (N:ℝ)*y := by
    have hh : (side j:ℝ) ≤ j.val := by exact_mod_cast min_le_left _ _
    linarith only [hy,(abs_le.mp hx).1,mul_le_mul_of_nonneg_left hk pi_pos.le,
      mul_le_mul_of_nonneg_left hh pi_pos.le]
  have h₂ : π * side j ≤ (N:ℝ)*(2*π-y) := by
    have hh : (side j:ℝ) + j.val ≤ N := by
      exact_mod_cast (Nat.add_le_add_right (min_le_right _ _) _).trans
        (Nat.sub_add_cancel j.isLt.le).le
    linarith only [hy,(abs_le.mp hx).2,mul_le_mul_of_nonneg_left hl pi_pos.le,
      mul_le_mul_of_nonneg_left hh pi_pos.le]
  have aux (z : ℝ) (h : π * side j ≤ (N:ℝ)*z) (hu : z ≤ π) :
      2*(side j:ℝ) ≤ (N:ℝ)*‖phase z-1‖ := by
    have hz : 0 ≤ z := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ π * side j).trans h) hn
    have hc := chord_lower (show |z| ≤ π by rwa [abs_of_nonneg hz])
    rw [abs_of_nonneg hz] at hc
    have he := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/π)
    rw [← mul_assoc,div_mul_cancel₀ _ pi_pos.ne',mul_left_comm] at he
    exact he.trans (mul_le_mul_of_nonneg_left hc hn.le)
  rw [wave,norm_mul,Complex.norm_natCast]
  change _ ≤ N * ‖phase y - 1‖
  rcases le_total y π with h|h
  · exact aux y h₁ h
  have he : phase (2*π-y) = conj (phase y) := by
    rw [sub_eq_add_neg,phase_add,phase_neg,show phase (2*π) = 1 by simpa using phase_period 1,
      one_mul]
  have hh := aux (2*π-y) h₂ (by linarith)
  rwa [he,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj] at hh

def tailTerm (n : ℕ) : ℝ := (((n:ℝ)+1)^(3/2:ℝ))⁻¹

theorem tailTerm_pos (n : ℕ) : 0 < tailTerm n := by unfold tailTerm; positivity

theorem tail_sum : Summable tailTerm := by
  have hs := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3/2)
  simpa only [tailTerm,Function.comp_def,Nat.cast_add,Nat.cast_one]
    using! hs.comp_injective (i := fun n : ℕ => n + 1) (fun _ _ h => Nat.add_right_cancel h)

def aliasCost := 2 * ∑' n, tailTerm n

theorem aliasCost_pos : 0 < aliasCost :=
  mul_pos zero_lt_two ((tailTerm_pos 0).trans_le
    (tail_sum.le_tsum _ (fun i _ => (tailTerm_pos i).le)))

theorem tail_injective {f : Fin N → ℕ} (h : Function.Injective f) :
    ∑ j, tailTerm (f j) ≤ ∑' n, tailTerm n := by
  rw [← sum_image (f := tailTerm) h.injOn]
  exact tail_sum.sum_le_tsum _ (fun n _ => (tailTerm_pos n).le)

theorem alias_tail (N : ℕ) : ∑ j : Fin N, tailTerm (side j) ≤ aliasCost := by
  have he (j : Fin N) : tailTerm (side j) ≤ tailTerm j.val + tailTerm (N-j.val) := by
    unfold side
    rcases le_total j.val (N-j.val) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (tailTerm_pos _).le
    rw [min_eq_right h]
    exact le_add_of_nonneg_left (tailTerm_pos _).le
  refine (sum_le_sum fun j _ => he j).trans ?_
  rw [sum_add_distrib,aliasCost,two_mul]
  refine add_le_add (tail_injective Fin.val_injective) (tail_injective ?_)
  intro i j h
  change N - i.val = N - j.val at h
  apply Fin.ext
  omega

theorem wave_tail (hN : 0 < N) {x : ℝ} (hx : |x| ≤ π) :
    ∑ j : Fin N, ((1+‖wave x j‖)^(3/2:ℝ))⁻¹ ≤ aliasCost := by
  refine (sum_le_sum ?_).trans (alias_tail N)
  intro j _
  unfold tailTerm
  apply inv_anti₀ (by positivity)
  exact Real.rpow_le_rpow (by positivity)
    (by linarith only [chord_side hN hx j,Nat.cast_nonneg (α := ℝ) (side j)]) (by norm_num)

end KS.Fiber
