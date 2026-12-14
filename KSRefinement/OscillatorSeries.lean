import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Nonsingular series for the slab oscillator

Write Sₙ(x) for the series with coefficients 1/(2j+n)!.
The correction to the spatial curl in the Kogut–Susskind endpoint
form is a ratio of three of these series. The representation is
regular even when the spatial frequency vanishes.
-/

noncomputable section
namespace KS.Slab
open Real

def term (n : ℕ) (x : ℝ) (j : ℕ) := x^j / (Nat.factorial (2*j+n):ℝ)
def series (n : ℕ) (x : ℝ) := ∑' j, term n x j

variable {x y c u r : ℝ} {m n : ℕ}

theorem term_nonneg (hx : 0 ≤ x) (n j : ℕ) : 0 ≤ term n x j := by
  unfold term
  positivity

theorem term_decrease (hx : 0 ≤ x) (h : m ≤ n) (j : ℕ) : term n x j ≤ term m x j :=
  div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.add_le_add_left h (2*j)))

theorem cosh_series (z : ℝ) : HasSum (term 0 (z^2)) (cosh z) := by
  refine (Real.hasSum_cosh z).congr_fun fun i => ?_
  rw [term,← pow_mul,add_zero]

theorem summable_term (hx : 0 ≤ x) (n : ℕ) : Summable (term n x) := by
  have hs := (cosh_series (√x)).summable
  rw [sq_sqrt hx] at hs
  exact Summable.of_nonneg_of_le (term_nonneg hx _) (term_decrease hx (Nat.zero_le _)) hs

theorem series_nonneg (hx : 0 ≤ x) (n : ℕ) : 0 ≤ series n x :=
  tsum_nonneg (term_nonneg hx n)

theorem series_mono (hx : 0 ≤ x) (h : x ≤ y) (n : ℕ) : series n x ≤ series n y := by
  exact (summable_term hx n).tsum_le_tsum
    (fun j => div_le_div_of_nonneg_right (pow_le_pow_left₀ hx h j) (by positivity))
    (summable_term (hx.trans h) n)

theorem series_decrease (hx : 0 ≤ x) (h : m ≤ n) : series n x ≤ series m x :=
  (summable_term hx _).tsum_le_tsum (term_decrease hx h) (summable_term hx _)

theorem series_rec (hx : 0 ≤ x) (n : ℕ) :
    series n x = 1/(n.factorial:ℝ) + x * series (n+2) x := by
  rw [series,(summable_term hx _).tsum_eq_zero_add,series,← tsum_mul_left]
  congr 1
  · simp [term]
  refine tsum_congr fun j => ?_
  rw [term,term,show 2*(j+1)+n = 2*j+(n+2) by omega,pow_succ',mul_div_assoc]

theorem series_one (hx : 0 ≤ x) : 1 ≤ series 1 x := by
  rw [series_rec hx]
  norm_num
  exact mul_nonneg hx (series_nonneg hx _)

theorem series_three (hx : 0 ≤ x) : 1/6 ≤ series 2 x - 2 * series 3 x := by
  let f := fun j => term 2 x j - 2 * term 3 x j
  have hn (j : ℕ) : 0 ≤ f j := by
    have hp : 0 < (Nat.factorial (2*j+2) : ℝ) := by positivity
    have hh : 2 ≤ (2:ℝ)*j + 3 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    unfold f term
    rw [show 2*j+3 = (2*j+2)+1 by omega,Nat.factorial_succ (2*j+2),Nat.cast_mul,
      sub_nonneg,← mul_div_assoc]
    rw [div_le_div_iff₀ (by positivity) hp]
    push_cast
    have hw := mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hx j) hp.le)
    linarith only [hw]
  have hs : Summable f := (summable_term hx 2).sub ((summable_term hx 3).mul_left 2)
  have h := hs.le_tsum 0 (fun i _ => hn i)
  unfold f at h
  rw [Summable.tsum_sub (summable_term hx 2) ((summable_term hx 3).mul_left 2),tsum_mul_left] at h
  exact le_trans (by norm_num [term,Nat.factorial]) h

theorem cosh_expand (z : ℝ) : cosh z = 1 + z^2 * series 2 (z^2) := by
  have h : cosh z = series 0 (z^2) := (cosh_series z).tsum_eq.symm
  rw [h,series_rec (sq_nonneg _)]
  norm_num

theorem sinh_expand (z : ℝ) : sinh z = z * series 1 (z^2) := by
  rw [series,← tsum_mul_left,Real.sinh_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [term,← pow_mul,← mul_div_assoc,pow_succ' z (2*j)]

/-- r is the squared spatial frequency in lattice units. The time
increment u equals one minus the cosine of the temporal momentum. -/
def magnetic (c r u : ℝ) :=
  2*c * (series 2 (c^2*r) - u * series 3 (c^2*r)) / series 1 (c^2*r)

def lower (c : ℝ) := min 1 (min (1/c) (c / (3 * series 1 (c^2 * 8))))
def upper (c : ℝ) := max 1 (max (1/c) (2*c))

theorem lower_pos (hc : 0 < c) : 0 < lower c := by
  have hp := zero_lt_one.trans_le (series_one (by positivity : 0 ≤ c^2*8))
  unfold lower
  positivity

theorem magnetic_bounds (hc : 0 < c) (hr : 0 ≤ r) (hr' : r ≤ 8) (hu : 0 ≤ u) (hu' : u ≤ 2) :
    lower c ≤ magnetic c r u ∧ magnetic c r u ≤ upper c := by
  have hx : 0 ≤ c^2*r := by positivity
  have hp := zero_lt_one.trans_le (series_one hx)
  have h₃ := series_nonneg hx 3
  have h₁ : (1:ℝ)/6 ≤ series 2 (c^2*r) - u * series 3 (c^2*r) :=
    (series_three hx).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hu' h₃) _)
  constructor
  · refine (min_le_of_right_le (min_le_right _ _)).trans ?_
    have h := series_mono hx (mul_le_mul_of_nonneg_left hr' (sq_nonneg c)) 1
    rw [show c / (3 * series 1 (c^2*8)) = 2*c*(1/6)/series 1 (c^2*8) by ring]
    unfold magnetic
    exact (div_le_div_of_nonneg_left (by positivity) hp h).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hp.le)
  refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
  rw [magnetic,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg hu h₃)).trans
    (series_decrease hx (by decide : 1 ≤ 2))) (by positivity)

end KS.Slab
