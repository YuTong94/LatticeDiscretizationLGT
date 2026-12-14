import KSRefinement.Iteration

/-!
# From adjacent Gaussian estimates to arbitrary dyadic cutoffs

For a pair of dyadic cutoff indices, order the two endpoints from coarse to
fine. Their separation counts the intervening halvings. At a common output
mesh R = a s^n, the j-th microscopic spacing a / 2^j gives the ratio
1 / (s^n 2^j). The argument sums the adjacent differences in the same
normed group, keeping the prefactor independent of the separation.
-/

noncomputable section
open Finset KS.Iteration
namespace KS.Adjacent

def separation (i : ℕ × ℕ) : ℕ := max i.1 i.2 - min i.1 i.2

theorem separation_ordered {a b : ℕ} (hab : a ≤ b) : separation (a, b) = b - a := by
  simp [separation, max_eq_right hab, min_eq_left hab]

theorem geometric_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (m : ℕ) :
    ∑ j ∈ range m, q ^ j ≤ 1 / (1 - q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
  rw [show 1 - q = -(q - 1) by ring, mul_neg, geom_sum_mul]
  linarith [pow_nonneg hq m]

/-- Separate the common output ratio from the decay in the cutoff index. -/
theorem ratio_factor {s : ℝ} (hs : 0 ≤ s) (p : ℝ) (n j : ℕ) :
    (1 / (s ^ n * (2 : ℝ) ^ j)) ^ p = (s ^ (-p)) ^ n * ((2 : ℝ) ^ (-p)) ^ j := by
  have h₂ : 0 ≤ (2 : ℝ) := zero_le_two
  rw [one_div, Real.inv_rpow (mul_nonneg (pow_nonneg hs n) (pow_nonneg h₂ j)),
    ← Real.rpow_neg (mul_nonneg (pow_nonneg hs n) (pow_nonneg h₂ j)),
    Real.mul_rpow (pow_nonneg hs n) (pow_nonneg h₂ j), grouped_power hs, grouped_power h₂]

/-- An arbitrary chain of adjacent Gaussian tensors at the same output
mesh has endpoint error bounded by a geometric series. -/
theorem telescope {V : Type*} [NormedAddCommGroup V] {s p C : ℝ}
    (hs : 1 < s) (hp : 0 < p) (hC : 0 ≤ C) (n m : ℕ) (f : ℕ → V)
    (adjacent : ∀ j, j < m →
      ‖f j - f (j + 1)‖ ≤ C * (1 / (s ^ n * (2 : ℝ) ^ j)) ^ p) :
    ‖f 0 - f m‖ ≤ C / (1 - (2 : ℝ) ^ (-p)) * (s ^ (-p)) ^ n := by
  have hs₀ := zero_le_one.trans hs.le
  have hq := Real.rpow_nonneg (x := 2) zero_le_two (-p)
  have hq' := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (neg_lt_zero.mpr hp)
  calc
    ‖f 0 - f m‖ = ‖∑ j ∈ range m, (f j - f (j + 1))‖ := by rw [sum_range_sub']
    _ ≤ ∑ j ∈ range m, ‖f j - f (j + 1)‖ := norm_sum_le _ _
    _ ≤ C * (s ^ (-p)) ^ n * ∑ j ∈ range m, ((2 : ℝ) ^ (-p)) ^ j := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro j hj
      rw [mul_assoc, ← ratio_factor hs₀]
      exact adjacent j (mem_range.mp hj)
    _ ≤ C * (s ^ (-p)) ^ n * (1 / (1 - (2 : ℝ) ^ (-p))) :=
      mul_le_mul_of_nonneg_left (geometric_bound hq hq' m)
        (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg hs₀ _) n))
    _ = _ := by ring

/-- The adjacent estimate is the only Gaussian comparison assumption.
The chain can vary with the cutoff pair and the common output depth. -/
def AdjacentBound {J : ℕ} {E : Degree J → Type*} [∀ d, NormedAddCommGroup (E d)]
    (s p : ℝ) (x y : ∀ d, (ℕ × ℕ) → ℕ → E d) : Prop :=
  ∀ d, d.Gaussian → ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ × ℕ) (n : ℕ),
    ∃ f : ℕ → E d, f 0 = x d i n ∧ f (separation i) = y d i n ∧
      ∀ j, j < separation i →
        ‖f j - f (j + 1)‖ ≤ C * (1 / (s ^ n * (2 : ℝ) ^ j)) ^ p

theorem gaussian_rate {J : ℕ} {E : Degree J → Type*} [∀ d, NormedAddCommGroup (E d)]
    {s p : ℝ} (hs : 1 < s) (hp : 0 < p)
    {x y : ∀ d, (ℕ × ℕ) → ℕ → E d} (h : AdjacentBound s p x y) :
    ∀ d, d.Gaussian → UniformRate (s ^ (-p)) (fun i n => x d i n - y d i n) := by
  intro d hd
  obtain ⟨C, hC, chain⟩ := h d hd
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (x := 2) (by norm_num) (neg_lt_zero.mpr hp)
  refine ⟨C / (1 - (2 : ℝ) ^ (-p)), div_nonneg hC (sub_nonneg.mpr hq.le), ?_⟩
  intro i n
  obtain ⟨f, hx, hy, hstep⟩ := chain i n
  dsimp only
  rw [← hx, ← hy]
  exact telescope hs hp hC n (separation i) f hstep

/-- This has exactly the type of the Gaussian field of ComparisonData
in Section 10 with loop cutoff 5 and target exponent 1/8. -/
theorem gauss {E : Degree 5 → Type*} [∀ d, NormedAddCommGroup (E d)]
    {s : ℝ} (hs : 1 < s) {x y : ∀ d, (ℕ × ℕ) → ℕ → E d}
    (h : AdjacentBound s (3 / 16) x y) :
    ∀ d, d.Gaussian → UniformRate (s ^ (-(1 / 8 : ℝ))) (fun i n => x d i n - y d i n) := by
  intro d hd
  exact UniformRate.weaken hs (by norm_num : (1 / 8 : ℝ) ≤ 3 / 16)
    (gaussian_rate hs (by norm_num : (0 : ℝ) < 3 / 16) h d hd)

end KS.Adjacent
