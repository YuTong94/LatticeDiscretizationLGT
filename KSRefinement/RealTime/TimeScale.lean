import KSRefinement.RealTime.Spacing

/-!
# Choosing the auxiliary comparison grid from a temporal separation

For u equal to a positive number of microscopic time steps choose a
dyadic level k with log inverse mesh near (-log u)/2. The common
comparison cell obtained from k covers the entire displacement. This
choice is independent of the grid used to compare the two physical laws.
-/
noncomputable section
namespace KS.RealTime
open Real Filter
variable {N : ℕ} [NeZero N]

def timeExponent : ℝ := (1/2:ℝ)^kappa

theorem timeExponent_pos : 0 < timeExponent := by unfold timeExponent; positivity

theorem time_scale (M : Model N) (T k₀ : ℕ) [NeZero T] :
    ∀ᶠ x : ℝ in atTop, ∀ n s : ℕ, 0 < s*dt M T n → x = -log (s*dt M T n) →
      ∃ k, k₀ ≤ k ∧ k ≤ n ∧ modulus 1 (level N k) ≤ modulus timeExponent x ∧
        ∀ i ≤ k, level N i ≤ level N k/48 → s ≤ 2^(n-i) := by
  let c := log (M.β*N/T)
  filter_upwards [eventually_ge_atTop (2*level N k₀),eventually_ge_atTop (2*log N),
    eventually_ge_atTop (-2*c),eventually_ge_atTop (2*log 2),eventually_ge_atTop (0:ℝ)]
    with x hx hn hc h₂ hx₀ n s hs he
  have ht := dt_pos M T n
  have hsp : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hs
  have hdt : dt M T n ≤ s*dt M T n :=
    le_mul_of_one_le_left ht.le (by exact_mod_cast hsp)
  have hlog := log_le_log ht hdt
  rw [log_dt] at hlog
  change c - level N n ≤ _ at hlog
  obtain ⟨k,hk,hk₁,hk₂⟩ := round_level N n 1 zero_lt_one (u := x/2)
    (by linarith) (by linarith)
  rw [Nat.cast_one,one_mul] at hk₂
  refine ⟨k,level_reflect (by linarith),hk.le,?_,?_⟩
  · have hp := rpow_le_rpow (show 0 ≤ (1/2:ℝ)*x by positivity)
      (show (1/2:ℝ)*x ≤ level N k by linarith) kappa_pos.le
    rw [Real.mul_rpow (by norm_num) hx₀] at hp
    unfold timeExponent
    exact exp_le_exp.mpr (by linarith)
  intro i hi hsmall
  have hcell : s*dt M T n ≤ dt M T i := by
    rw [← Real.log_le_log_iff hs (dt_pos _ _ _),log_dt]
    change _ ≤ c - level N i
    linarith
  rw [dt_factor M T (hi.trans hk.le)] at hcell
  exact_mod_cast le_of_mul_le_mul_right hcell ht

end KS.RealTime
