import KSRefinement.BlockComparison

/-!
# Comparing arbitrary dyadic microscopic cutoffs

Summing over all intermediate doublings costs a numerical constant.
Interpolation with a second exponential estimate gives every power
below 1/4 at a positive spatial decay rate.
-/

noncomputable section
namespace KS.Dyadic
open Real

variable {N s : ℕ} {C D x p : ℝ}

theorem quarter_mul (N M : ℕ) : quarter (N*M) = quarter N * quarter M := by
  rw [quarter,quarter,quarter,Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _),sqrt_mul (sqrt_nonneg _)]

theorem quarter_rpow (N : ℕ) : quarter N = (N:ℝ)^(1/4:ℝ) := by
  rw [quarter,sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem quarter_two : 8/7 ≤ quarter 2 := by
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (quarter_pos (by decide : 0 < 2)).le
  rw [quarter_four]
  norm_num

theorem quarter_chain {E : Type} [PseudoMetricSpace E] {f : ℕ → E}
    (hd : 0 ≤ D) (h : ∀ M : ℕ, 0 < M → dist (f M) (f (2*M)) ≤ D / quarter M)
    (hN : 0 < N) (k : ℕ) :
    dist (f N) (f (2^k*N)) ≤ 8*D / quarter N := by
  induction k generalizing N with
  | zero =>
    rw [pow_zero,one_mul,dist_self]
    exact div_nonneg (by positivity) (quarter_pos hN).le
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    refine (dist_triangle _ (f (2*N)) _).trans ((add_le_add (h N hN) (ih (by omega))).trans ?_)
    rw [quarter_mul,← div_div,← add_div]
    apply div_le_div_of_nonneg_right _ (quarter_pos hN).le
    have hh : 8 * D / quarter 2 ≤ 7 * D := by
      rw [div_le_iff₀ (quarter_pos (by decide))]
      linarith only [mul_le_mul_of_nonneg_right quarter_two hd]
    linarith only [hh]

theorem quarter_between {E : Type} [PseudoMetricSpace E] {f : ℕ → E}
    (hd : 0 ≤ D) (h : ∀ M : ℕ, 0 < M → dist (f M) (f (2*M)) ≤ D / quarter M)
    (hN : 0 < N) (k l : ℕ) :
    dist (f (2^k*N)) (f (2^l*N)) ≤ 16*D / quarter N := by
  refine (dist_triangle _ (f N) _).trans ?_
  rw [dist_comm _ (f N)]
  exact (add_le_add (quarter_chain hd h hN k) (quarter_chain hd h hN l)).trans_eq (by ring)

def mixed (C D p : ℝ) := C^(1-4*p) * D^(4*p)

theorem mixed_nonneg (hc : 0 ≤ C) (hd : 0 ≤ D) (p : ℝ) : 0 ≤ mixed C D p :=
  mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hd _)

theorem cutoff_rate (hs : 0 < s) (m : ℕ) (hp : 0 < p) (hu : p < 1/4) (r : ℝ)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : 0 ≤ x) (ha : x ≤ C * exp r)
    (hb : x ≤ D / quarter (s^m)) :
    x ≤ mixed C D p * ((s:ℝ)^(-p))^m * exp (r * (1-4*p)) := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hq := quarter_pos (pow_pos hs m)
  have hh : quarter (s^m) ^ (4*p) = ((s:ℝ)^p)^m := by
    rw [quarter_rpow,Nat.cast_pow,← Real.rpow_mul (by positivity),← Real.rpow_natCast_mul hs'.le,
      ← Real.rpow_mul_natCast hs'.le]
    ring_nf
  have he : x = x^(1-4*p) * x^(4*p) := by
    rw [← Real.rpow_add' hx (by ring_nf; norm_num),sub_add_cancel,Real.rpow_one]
  calc
    x = _ := he
    _ ≤ (C * exp r)^(1-4*p) * (D / quarter (s^m))^(4*p) :=
      mul_le_mul (Real.rpow_le_rpow hx ha (by linarith only [hu]))
        (Real.rpow_le_rpow hx hb (by positivity)) (Real.rpow_nonneg hx _)
        (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      rw [Real.mul_rpow hc (exp_pos _).le,Real.div_rpow hd hq.le,hh,Real.exp_mul,mixed,
        Real.rpow_neg hs'.le,inv_pow]
      ring

end KS.Dyadic
