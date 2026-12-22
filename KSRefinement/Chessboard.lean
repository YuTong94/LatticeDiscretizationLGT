import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6. From mixed dissemination to a uniform failure bound

The probabilistic hypotheses are isolated as inequalities. The argument here does
not assume independence. The scale variable is `x j = d * (n j)^(1/50)`, with
`4*d` the constant in (R2). We prove the estimate for every finite hierarchy,
with a threshold independent of its depth. We use the allowed choice K = 200.
-/

namespace KS.Chessboard

open Real Finset

noncomputable section

/-- In one coordinate a face at a multiple of four preserves both tile offsets.
The left endpoint of the reflected interval of length eight includes a shift by eight. -/
theorem reflected_anchor (c o k : ℤ) (hc : 4 ∣ c) (ho : 4 ∣ o) :
    ∃ l : ℤ, 2 * c - (o + 8 * k + 8) = o + 8 * l := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨b, rfl⟩ := ho
  exact ⟨a - b - k - 1, by ring⟩

/-- The exponent calculation in (R3). There are `m` supercells and `8*m` tiles.
The input is the powered chessboard estimate with the two disseminated
probabilities bounded respectively by `u^(8*m)` and `v^m`. -/
theorem mixed_exponents {m : ℕ} (hm : 0 < m)
    {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : p ^ m ≤ (u ^ (8 * m)) ^ (m - 1) * v ^ m) :
    p ≤ u ^ (8 * m - 8) * v := by
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  rw [mul_pow, ← pow_mul, show (8 * m - 8) * m = 8 * m * (m - 1) by
    rw [show 8 * m - 8 = 8 * (m - 1) by omega]
    ring, pow_mul]
  exact h

/-- Union bound over all eight offsets and every tile, for levels strictly below `k`. -/
def mass (R : ℕ → ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, 8 * (R i : ℝ) * u i

/-- Sum the mixed bounds without dropping the power of the current probability. -/
theorem recurrence_of_mixed (R : ℕ → ℕ) (u : ℕ → ℝ) (j k : ℕ)
    (base : ℝ) (p : ℕ → ℕ → ℝ)
    (hsplit : u j ^ R j ≤ base + ∑ i ∈ range k, ∑ t ∈ range (8 * R i), p i t)
    (hmixed : ∀ i < k, ∀ t < 8 * R i, p i t ≤ u j ^ (R j - 8) * u i) :
    u j ^ R j ≤ base + u j ^ (R j - 8) * mass R u k := by
  refine hsplit.trans (add_le_add_right ?_ _)
  rw [mass, mul_sum]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ _t ∈ range (8 * R i), u j ^ (R j - 8) * u i :=
      sum_le_sum fun t ht => hmixed i (mem_range.mp hi) t (mem_range.mp ht)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring

private theorem half_exp {a b : ℝ} (h : a + 1 ≤ b) :
    exp a ≤ exp b / 2 := by
  have h1 : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
  rw [← Real.exp_add] at h2
  linarith [Real.exp_le_exp.mpr h]

/-- Absorb the old-level contribution in a single step of the recurrence. -/
theorem absorb {r : ℕ} {u x s : ℝ} (hr : 8 ≤ r) (hx : 1 ≤ x)
    (hs : s ≤ exp (-2 * x) ^ 8 / 2)
    (h : u ^ r ≤ exp (-4 * x) ^ r + u ^ (r - 8) * s) :
    u ≤ exp (-2 * x) := by
  by_contra! hlt
  have hu : 0 ≤ u := (Real.exp_pos _).le.trans hlt.le
  have hr' : 8 ≤ (r : ℝ) := by exact_mod_cast hr
  have hb : exp (-4 * x) ^ r ≤ exp (-2 * x) ^ r / 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    apply half_exp
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) r)]
  have hs' : s ≤ u ^ 8 / 2 :=
    hs.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le hlt.le 8) (by norm_num))
  have htail := mul_le_mul_of_nonneg_left hs' (pow_nonneg hu (r - 8))
  rw [← mul_div_assoc, ← pow_add, Nat.sub_add_cancel hr] at htail
  have hp : exp (-2 * x) ^ r < u ^ r :=
    pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by omega)
  linarith

/-- Uniform strong induction. The second conclusion controls the full union
bound and is reused at the last level covered by the earlier failures. -/
theorem uniform_induction (J K : ℕ) (hK : 0 < K)
    (R : ℕ → ℕ) (u x : ℕ → ℝ)
    (hR : ∀ j ≤ J, 8 ≤ R j) (hx : ∀ j ≤ J, 1 ≤ x j)
    (hcost : ∀ j ≤ J, 32 * (R j : ℝ) ≤ exp (x j))
    (hstep : ∀ i, i + 1 ≤ J → x (i + 1) + 1 ≤ x i)
    (hskip : ∀ i, i + K ≤ J → 16 * x (i + K) ≤ x i)
    (hrec : ∀ j ≤ J, u j ^ R j ≤ exp (-4 * x j) ^ R j +
      u j ^ (R j - 8) * mass R u (j + 1 - K)) :
    ∀ j ≤ J, u j ≤ exp (-2 * x j) ∧ mass R u (j + 1) ≤ exp (-(x j)) / 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hs : mass R u (j + 1 - K) ≤ exp (-2 * x j) ^ 8 / 2 := by
      by_cases hjk : K ≤ j
      · rw [show j + 1 - K = j - K + 1 by omega]
        refine (ih (j - K) (by omega) (by omega)).2.trans ?_
        rw [← Real.exp_natCast_mul]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have h := hskip (j - K) (by omega)
        rw [Nat.sub_add_cancel hjk] at h
        norm_num
        linarith
      · rw [show j + 1 - K = 0 by omega, mass, range_zero, sum_empty]
        positivity
    have hu := absorb (hR j hj) (hx j hj) hs (hrec j hj)
    refine ⟨hu, ?_⟩
    have hold : mass R u j ≤ exp (-(x j)) / 4 := by
      cases j with
      | zero => rw [mass, range_zero, sum_empty]; positivity
      | succ i =>
        have hg : -(x i) + 1 ≤ -(x (i + 1)) := by linarith [hstep i hj]
        linarith [(ih i (by omega) (by omega)).2, half_exp hg]
    have hnew : 8 * (R j : ℝ) * u j ≤ exp (-(x j)) / 4 := by
      have hm := mul_le_mul_of_nonneg_right (hcost j hj) (Real.exp_pos (-2 * x j)).le
      rw [← Real.exp_add, show x j + -2 * x j = -(x j) by ring] at hm
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (R j))]
    rw [mass, sum_range_succ]
    unfold mass at hold
    linarith

/-- The exponent ξ in the regularity cutoff is 1/50. -/
def scale (n : ℝ) : ℝ := n ^ (1 / 50 : ℝ)

theorem scale_fifty {n : ℝ} (hn : 0 ≤ n) : scale n ^ 50 = n := by
  unfold scale
  rw [← Real.rpow_mul_natCast hn]
  norm_num

theorem scale_skip : scale 2 ^ 200 = 16 := by
  rw [show 200 = 50 * 4 by rfl, pow_mul, scale_fifty (by norm_num)]
  norm_num

/-- Multiply the successive scale inequalities before taking a large skip. -/
private theorem growth_iterate {J : ℕ} {x : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ i, i + 1 ≤ J → q * x (i + 1) ≤ x i) (i k : ℕ) (hi : i + k ≤ J) :
    q ^ k * x (i + k) ≤ x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left (h (i + k) hi) (pow_nonneg hq k)).trans
      (ih (by omega))

set_option maxRecDepth 4096 in
/-- The cost of all tiles is eventually absorbed in a single exponential.
The threshold depends only on the fixed constants and not on the hierarchy. -/
private theorem threshold (d C : ℝ) (hd : 0 < d) :
    ∃ N : ℝ, 0 < N ∧ ∀ n : ℝ, N ≤ n →
      1 ≤ d * scale n ∧ 1 ≤ (scale 2 - 1) * (d * scale n) ∧
      32 * (C * n ^ 3) ≤ exp (d * scale n) := by
  have hq : 1 < scale 2 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hq' : 0 < scale 2 - 1 := sub_pos.mpr hq
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_exp_div_pow_atTop 150).eventually
      (Filter.eventually_ge_atTop (32 * C / d ^ 150)))
  let Y := max 1 (max B (1 / (scale 2 - 1)))
  have hY : 1 ≤ Y := le_max_left _ _
  have hY' : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hN : 0 < (Y / d) ^ 50 := by positivity
  refine ⟨(Y / d) ^ 50, hN, ?_⟩
  intro n hn
  have hn' : 0 ≤ n := hN.le.trans hn
  have hs : 0 ≤ scale n := Real.rpow_nonneg hn' _
  have hy : Y ≤ d * scale n := by
    rw [mul_comm d, ← div_le_iff₀ hd]
    apply le_of_pow_le_pow_left₀ (show (50 : ℕ) ≠ 0 by decide) hs
    rwa [scale_fifty hn']
  have hx := hY.trans hy
  have hx' : 0 < d * scale n := zero_lt_one.trans_le hx
  refine ⟨hx, ?_, ?_⟩
  · rw [mul_comm (scale 2 - 1), ← div_le_iff₀ hq']
    exact (le_max_of_le_right (le_max_right _ _)).trans hy
  · have hbx : B ≤ d * scale n := (le_max_of_le_right (le_max_left _ _)).trans hy
    have h := (le_div_iff₀ (pow_pos hx' 150)).mp (hB (d * scale n) hbx)
    have hp : (d * scale n) ^ 150 = d ^ 150 * n ^ 3 := by
      rw [mul_pow, show 150 = 50 * 3 by rfl, pow_mul (scale n), scale_fifty hn']
    rw [hp, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne'), mul_assoc] at h
    exact h

/-- The numerical implication (R2)–(R4), with K = 200. Assume the recurrence
obtained from the probability estimates, side counts growing by at least two
backwards, and the cubic upper bound for the number of tiles. The resulting
bound holds for all levels of any finite hierarchy above one fixed threshold.
The second conclusion bounds the sum used in the final union bound. -/
theorem dyadic_tail (d C : ℝ) (hd : 0 < d) :
    ∃ N : ℝ, 0 < N ∧ ∀ (J : ℕ) (n : ℕ → ℝ) (R : ℕ → ℕ) (u : ℕ → ℝ),
      (∀ j ≤ J, N ≤ n j) →
      (∀ j ≤ J, 8 ≤ R j ∧ (R j : ℝ) ≤ C * n j ^ 3) →
      (∀ i, i + 1 ≤ J → 2 * n (i + 1) ≤ n i) →
      (∀ j ≤ J, u j ^ R j ≤ exp (-4 * (d * scale (n j))) ^ R j +
        u j ^ (R j - 8) * mass R u (j + 1 - 200)) →
      ∀ j ≤ J, u j ≤ exp (-2 * (d * scale (n j))) ∧
        mass R u (j + 1) ≤ exp (-(d * scale (n j))) / 2 := by
  obtain ⟨N, hN, hbound⟩ := threshold d C hd
  refine ⟨N, hN, ?_⟩
  intro J n R u hn hR hratio hrec
  let x := fun j => d * scale (n j)
  have hg : ∀ i, i + 1 ≤ J → scale 2 * x (i + 1) ≤ x i := by
    intro i hi
    have hn' : 0 ≤ n (i + 1) := hN.le.trans (hn _ hi)
    have he : scale 2 * scale (n (i + 1)) ≤ scale (n i) := by
      unfold scale
      rw [← Real.mul_rpow (by norm_num) hn']
      exact Real.rpow_le_rpow (by positivity) (hratio i hi) (by norm_num)
    dsimp [x]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hd.le
  apply uniform_induction J 200 (by decide) R u x (fun j hj => (hR j hj).1)
      (fun j hj => (hbound _ (hn j hj)).1) _ _ _ hrec
  · intro j hj
    exact (mul_le_mul_of_nonneg_left (hR j hj).2 (by norm_num : (0 : ℝ) ≤ 32)).trans
      (hbound _ (hn j hj)).2.2
  · intro i hi
    have ha : 1 ≤ (scale 2 - 1) * x (i + 1) := (hbound _ (hn _ hi)).2.1
    linarith [hg i hi]
  · intro i hi
    have h := growth_iterate (show 0 ≤ scale 2 by unfold scale; positivity) hg i 200 hi
    rwa [scale_skip] at h

/-- Combine the powered mixed dissemination inequality with the split into
regular and earlier exceptional cases. Here `p j i t` is the probability of the
intersection at level `j` with the earlier exceptional tile `t` of level `i`,
`m j` counts supercells and `f j` is the probability of failure through level `j`.
No recurrence or smallness of the earlier failure probabilities is assumed. -/
theorem failure_of_dissemination (d C : ℝ) (hd : 0 < d) :
    ∃ N : ℝ, 0 < N ∧ ∀ (J : ℕ) (n : ℕ → ℝ) (m : ℕ → ℕ)
      (u : ℕ → ℝ) (p : ℕ → ℕ → ℕ → ℝ) (f : ℕ → ℝ),
      let R := fun j => 8 * m j
      (∀ j ≤ J, N ≤ n j) →
      (∀ j ≤ J, 0 < m j ∧ (R j : ℝ) ≤ C * n j ^ 3) →
      (∀ i, i + 1 ≤ J → 2 * n (i + 1) ≤ n i) →
      (∀ j ≤ J, 0 ≤ u j) →
      (∀ j ≤ J, u j ^ R j ≤ exp (-4 * (d * scale (n j))) ^ R j +
        ∑ i ∈ range (j + 1 - 200), ∑ t ∈ range (8 * R i), p j i t) →
      (∀ j ≤ J, ∀ i < j + 1 - 200, ∀ t < 8 * R i,
        p j i t ^ m j ≤ (u j ^ R j) ^ (m j - 1) * u i ^ m j) →
      (∀ j ≤ J, f j ≤ mass R u (j + 1)) →
      ∀ j ≤ J, f j ≤ exp (-(d * scale (n j))) / 2 := by
  obtain ⟨N, hN, htail⟩ := dyadic_tail d C hd
  refine ⟨N, hN, ?_⟩
  intro J n m u p f R hn hm hratio hu hsplit hmix hf
  have hR : ∀ j ≤ J, 8 ≤ R j ∧ (R j : ℝ) ≤ C * n j ^ 3 := by
    intro j hj
    obtain ⟨hpos, hcost⟩ := hm j hj
    exact ⟨by unfold R; omega, hcost⟩
  have hrec : ∀ j ≤ J, u j ^ R j ≤ exp (-4 * (d * scale (n j))) ^ R j +
      u j ^ (R j - 8) * mass R u (j + 1 - 200) := by
    intro j hj
    apply recurrence_of_mixed R u j (j + 1 - 200) _ (p j) (hsplit j hj)
    intro i hi t ht
    exact mixed_exponents (hm j hj).1 (hu j hj) (hu i (by omega)) (hmix j hj i hi t ht)
  intro j hj
  exact (hf j hj).trans (htail J n R u hn hR hratio hrec j hj).2

/-- A finite history with its terminal side count and the failure probability.
The input from reflection positivity and (R2) is precisely the mixed recurrence.
The preceding lemmas give its derivation from the powered inequalities. -/
def History (d C nFinal failure : ℝ) : Prop :=
  ∃ (J : ℕ) (n : ℕ → ℝ) (R : ℕ → ℕ) (u : ℕ → ℝ),
    n J = nFinal ∧
    (∀ j ≤ J, 8 ≤ R j ∧ (R j : ℝ) ≤ C * n j ^ 3) ∧
    (∀ i, i + 1 ≤ J → 2 * n (i + 1) ≤ n i) ∧
    (∀ j ≤ J, u j ^ R j ≤ exp (-4 * (d * scale (n j))) ^ R j +
      u j ^ (R j - 8) * mass R u (j + 1 - 200)) ∧
    failure ≤ mass R u (J + 1)

/-- The final side length alone determines when the uniform tail bound holds. -/
theorem history_bound (d C : ℝ) (hd : 0 < d) :
    ∃ N : ℝ, ∀ n f : ℝ, N ≤ n → History d C n f →
      f ≤ Real.exp (-d * n ^ (1 / 50 : ℝ)) := by
  obtain ⟨N, hN, htail⟩ := dyadic_tail d C hd
  refine ⟨N, ?_⟩
  intro nFinal f hn h
  obtain ⟨J, n, R, u, hlast, hR, hstep, hrec, hf⟩ := h
  rw [← hlast] at hn ⊢
  have hmin : ∀ i ≤ J, N ≤ n i := by
    intro i hi
    have hg := growth_iterate (by norm_num : (0 : ℝ) ≤ 2) hstep i (J - i) (by omega)
    rw [Nat.add_sub_of_le hi] at hg
    refine hn.trans (le_trans ?_ hg)
    exact le_mul_of_one_le_left (hN.le.trans hn) (one_le_pow₀ (by norm_num))
  have hfinal := (htail J n R u hmin hR hstep hrec J le_rfl).2
  rw [neg_mul]
  change f ≤ exp (-(d * scale (n J)))
  exact hf.trans (hfinal.trans (half_le_self (Real.exp_pos _).le))

end
end KS.Chessboard
