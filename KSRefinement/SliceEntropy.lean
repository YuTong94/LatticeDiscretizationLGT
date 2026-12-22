import KSRefinement.HeatSupremum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Logarithmic payments per spatial bond
-/

noncomputable section
namespace KS.Micro
open Wilson Energy Real Hamiltonian.Poly

variable {N : ℕ} [NeZero N] {G τ : ℝ}

def fee (D : ℝ) (N : ℕ) [NeZero N] := D * edges N * log (2+(N:ℝ))

theorem log_floor (N : ℕ) [NeZero N] : 1 ≤ log (2+(N:ℝ)) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (NeZero.pos N : 1 ≤ N)
  linarith [Real.exp_one_lt_d9]

theorem fee_nonneg {D : ℝ} (hD : 0 ≤ D) (N : ℕ) [NeZero N] : 0 ≤ fee D N :=
  mul_nonneg (by positivity) (zero_le_one.trans (log_floor N))

theorem fee_add (A B : ℝ) (N : ℕ) [NeZero N] : fee (A+B) N = fee A N + fee B N := by
  unfold fee
  ring

theorem edges_le (N : ℕ) [NeZero N] : (edges N:ℝ) ≤ fee 1 N := by
  rw [fee,one_mul]
  exact le_mul_of_one_le_right (by positivity) (log_floor N)

theorem power_two (N : ℕ) [NeZero N] : (2:ℝ)^edges N ≤ exp (fee 1 N) := by
  apply le_trans (b := (exp 1)^edges N)
  · exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  rw [← Real.exp_natCast_mul,mul_one]
  exact Real.exp_le_exp.mpr (edges_le N)

theorem poly_fee (N : ℕ) [NeZero N] {A : ℝ} (hA : 0 ≤ A) (d : ℕ) :
    (A * (N:ℝ)^d)^edges N ≤ exp (fee (A+d) N) := by
  have ha : A ≤ exp (A * log (2+(N:ℝ))) :=
    (le_mul_of_one_le_right hA (log_floor N)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hn : (N:ℝ)^d ≤ exp ((d:ℝ) * log (2+(N:ℝ))) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]
    gcongr
    exact le_add_of_nonneg_left (by norm_num)
  have h := pow_le_pow_left₀ (by positivity) (mul_le_mul ha hn (by positivity) (exp_pos _).le)
    (edges N)
  rw [← Real.exp_add,← Real.exp_natCast_mul] at h
  exact h.trans_eq (by unfold fee; congr 1; ring)

theorem free_ceiling (hG : 0 < G) (hτ : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) [NeZero N] (P : Hamiltonian.Poly.Family N hG 0)
      (U V : Config N), P.k (τ/N) U V ≤ exp (fee D N) := by
  obtain ⟨B⟩ := family 1 hG 0
  obtain ⟨A,hA,hB⟩ := B.kernel_sup hτ
  let d := order 1 * 2 + order 1
  refine ⟨A+d,by positivity,fun N _ P U V => ?_⟩
  have ht : 0 < τ/(N:ℝ) := div_pos hτ (Nat.cast_pos.mpr (NeZero.pos N))
  rw [B.free_product P ht]
  refine le_trans (b := ∏ _e : Link N, A*(N:ℝ)^d) ?_ ?_
  · exact Finset.prod_le_prod₀ (fun _ _ => (B.single_pos ht _ _).le)
      (fun _ _ => (B.single_le_kernel _ _ _).trans (hB N (by exact_mod_cast
        (NeZero.pos N : 1 ≤ N))))
  simpa only [Finset.prod_const,Finset.card_univ] using poly_fee N (zero_le_one.trans hA) d

end KS.Micro
