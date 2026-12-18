import KSRefinement.ReplayObservation

/-!
# Joint use of the blocked laws and the replay estimates

We keep the actual blocking maps in the total variation and observable
comparisons. The constants for these two estimates can differ.
-/
noncomputable section
namespace KS
open Real MeasureTheory ProbabilityTheory Filter

theorem lawCost_enlarge {A B C q r : ℝ} (hA : A ≤ B) (hC : 0 < C)
    (hr : r ≤ q) (x y : ℝ) :
    lawCost A C q x y ≤ lawCost B C r x y := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (by positivity)) (by norm_num)
  exact mul_le_mul_of_nonneg_left (rare_smaller hr _) zero_le_two

theorem level_reflect {N i j : ℕ} (h : level N i ≤ level N j) : i ≤ j := by
  unfold level at h
  exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left h)
    (log_pos (by norm_num : (1:ℝ) < 2))

namespace Model
attribute [local irreducible] Stability.amplitude
open Tile Trial Block
variable {N T n m i j : ℕ} [NeZero N] [NeZero T] {M : Model N} {γ : List Wilson.Rectangle}

theorem compare_blocked (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (n m i : ℕ) :
    |M.correlation γ n - M.correlation γ m| ≤ 2 * Comparison.tv (M.blocked T n i) (M.blocked T m i)
      + (∫ U, M.discrepancy T γ n i U ∂((M.lattice T).laws n).μ)
      + (∫ U, M.discrepancy T γ m i U ∂((M.lattice T).laws m).μ) := by
  let L := (M.lattice T).family γ
  let := ((M.lattice T).laws n).prob
  let := ((M.lattice T).laws m).prob
  rw [M.euclidean T γ n, M.euclidean T γ m]
  exact Comparison.comparison ((M.lattice T).laws n).μ ((M.lattice T).laws m).μ
    (Binary.endpoint N T n i) (Binary.endpoint N T m i) (M.value T γ n) (M.value T γ m)
    (M.value T γ i) (Binary.measurable_endpoint ..) (Binary.measurable_endpoint ..)
    (Comparison.integrable_unit _ (L.measurable n) (L.unit n))
    (Comparison.integrable_unit _ (L.measurable m) (L.unit m))
    (L.measurable i) (L.unit i)

theorem blocked_limit {k : ℕ} (hk : 0 < k) {K D A C q : ℝ} (hK : 1 ≤ K)
    (hA : 1 ≤ A) (hC : 0 < C) (hq : 0 < q)
    (law : ∀ i, D ≤ level N i → ∀ n m, Grouped k n i → n ≤ m →
      Comparison.tv (M.blocked T n i) (M.blocked T m i) ≤
        lawCost A C q (level N n) (level N i))
    (obs : ∀ n i j, i ≤ n → Grouped k i j → D ≤ level N j → K * level N j ≤ level N i →
      TimeWindow A q (level N i) (level N j) 1000000 →
      (∫ U, M.discrepancy T γ n i U ∂((M.lattice T).laws n).μ) ≤
        obsCost A (Stability.amplitude A) q (level N i) (level N j)) :
    Conclusion N (M.correlation γ) (totalConst A C) q := by
  have h₀ : 0 < A := zero_lt_one.trans_le hA
  refine PairBound.finish ?_ (by unfold totalConst; positivity) hq
  filter_upwards [choose_scales_rounded N k hk K D hK,
    (level_top N).eventually (balance (K := K) (T := D) hA (Stability.amplitude_pos hA) hC hq),
    (level_top N).eventually (time_window (K := K) (T := D) hA hq 1000000)]
    with n hs hb ht m hm
  obtain ⟨i,j,hi,hj,h,_⟩ := hs
  have hw := ht _ _ h
  exact (M.compare_blocked T γ n m i).trans
    ((add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (law _ (h.large.trans h.order) n m hi hm) zero_le_two)
      (obs n i j hi.le hj h.large h.separated hw))
      (obs m i j (hi.le.trans hm) hj h.large h.separated hw)).trans (hb _ _ h))

end Model
end KS
