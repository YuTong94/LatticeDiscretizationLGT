import KSRefinement.DecayBasic

/-!
# Rectangular Schur bounds and stability of the constraint Gram matrix

The constraint has a coarse row and a fine column index. Its cross-distance
need only satisfy the triangle inequality used in each product. Local changes
are compared on the actual support of a localization window. The column
discrepancy counts only rows meeting this support.
-/

noncomputable section
namespace KS.Decay
open Finset Real
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Exponential weighted absolute row sums for rectangular matrices. -/
def RectRows (d : X → Y → ℝ) (μ A : ℝ) (L : Matrix X Y ℝ) : Prop :=
  ∀ i, ∑ k, exp (μ * d i k) * |L i k| ≤ A

variable {μ A B δ : ℝ} {L F : Matrix X Y ℝ} {d : X → Y → ℝ}

omit [Fintype X] in
theorem RectRows.unweighted (h : RectRows d μ A L) (hμ : 0 ≤ μ)
    (hd : ∀ i j, 0 ≤ d i j) : ∀ i, ∑ k, |L i k| ≤ A := by
  intro i
  apply le_trans _ (h i)
  exact sum_le_sum fun k _ => le_mul_of_one_le_left (abs_nonneg _)
    (one_le_exp (mul_nonneg hμ (hd i k)))

omit [Fintype X] in
/-- A finite-range matrix needs only the ordinary absolute row bound. -/
theorem rectRows_finite_range {R : ℝ} (hμ : 0 ≤ μ)
    (hR : ∀ i k, L i k ≠ 0 → d i k ≤ R) (hr : ∀ i, ∑ k, |L i k| ≤ A) :
    RectRows d μ (exp (μ * R) * A) L := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr i) (exp_pos _).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  by_cases h : L i k = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hR i k h) hμ)) (abs_nonneg _)

omit [Fintype X] in
/-- Exponential row bounds multiply under a rectangular contraction. -/
theorem RectRows.mul {e : Y → Z → ℝ} {r : X → Z → ℝ} {K : Matrix Y Z ℝ}
    (hr : RectRows d μ A L) (hc : RectRows e μ B K)
    (hμ : 0 ≤ μ) (hb : 0 ≤ B) (ht : ∀ i j k, r i j ≤ d i k + e k j) :
    RectRows r μ (A * B) (L * K) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, (exp (μ*d i k) * |L i k|) * (exp (μ*e k j) * |K k j|) := by
      apply sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le) ?_
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro k _
      rw [abs_mul, mul_mul_mul_comm (exp (μ*d i k)), ← exp_add, ← mul_add]
      exact mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht i j k) hμ))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ A * B := by
      rw [sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr i) hb)
      rw [Finset.sum_mul]
      refine sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hc k) (mul_nonneg (exp_pos _).le (abs_nonneg _))

theorem gram_rows [PseudoMetricSpace X] (hμ : 0 ≤ μ) (hb : 0 ≤ B)
    (htri : ∀ i j k, dist i j ≤ d i k + d j k)
    (hr : RectRows d μ A L) (hc : RectRows (flip d) μ B Lᵀ) :
    Rows μ (A * B) (L * Lᵀ) :=
  hr.mul hc hμ hb htri

/-- The local error in a Gram matrix separates into one change of a row
of L and one change of a column. Both allow a different frame per window. -/
theorem gram_near (φ : X → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (fr : ∀ i, ∑ k, |F i k| ≤ A) (lc : ∀ k, ∑ j, |L j k| ≤ B)
    (dr : ∀ i, φ i ≠ 0 → ∑ k, |L i k - F i k| ≤ δ)
    (dc : ∀ k, ∑ j, (if φ j ≠ 0 then |L j k - F j k| else 0) ≤ δ) :
    ∀ i, ∑ j, (if φ i ≠ 0 ∧ φ j ≠ 0 then
      |(L * Lᵀ) i j - (F * Fᵀ) i j| else 0) ≤ δ * B + A * δ := by
  intro i
  by_cases hi : φ i ≠ 0
  · calc
      _ ≤ ∑ j, ∑ k, (|L i k - F i k| * |L j k| +
          |F i k| * (if φ j ≠ 0 then |L j k - F j k| else 0)) := by
        apply sum_le_sum
        intro j _
        by_cases hj : φ j ≠ 0
        · simp only [ite_eq_left (And.intro hi hj), ite_eq_left hj, Matrix.mul_apply,
            Matrix.transpose_apply, ← sum_sub_distrib]
          refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun k _ => ?_)
          rw [show L i k * L j k - F i k * F j k =
            (L i k - F i k) * L j k + F i k * (L j k - F j k) by ring]
          simpa only [abs_mul] using abs_add_le ((L i k - F i k) * L j k)
            (F i k * (L j k - F j k))
        · simp only [hj, and_false, ite_false, mul_zero, add_zero]
          exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      _ ≤ δ * B + A * δ := by
        rw [sum_comm]
        refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (dr i hi) hB)
          (mul_le_mul_of_nonneg_right (fr i) hδ))
        rw [Finset.sum_mul, Finset.sum_mul, ← sum_add_distrib]
        refine sum_le_sum fun k _ => ?_
        rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (lc k) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (dc k) (abs_nonneg _))
  · simp only [hi, false_and, ite_false, sum_const_zero]
    exact add_nonneg (mul_nonneg hδ hB) (mul_nonneg hA hδ)

/-- A local stencil with at most N terms bounded by δ incurs a row error Nδ. -/
theorem sum_of_stencil {N : ℕ} (s : Finset X) (f : X → ℝ)
    (hδ : 0 ≤ δ) (hs : s.card ≤ N)
    (support : ∀ i, f i ≠ 0 → i ∈ s) (size : ∀ i, f i ≤ δ) :
    ∑ i, f i ≤ (N : ℝ) * δ := by
  have he : ∑ i ∈ s, f i = ∑ i, f i := by
    refine Finset.sum_subset (Finset.subset_univ s) ?_
    intro i _ h
    exact not_ne_iff.mp (fun hn => h (support i hn))
  rw [← he]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ s) => size i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hδ

/-- On a finite range stencil, the discrepancy need only be controlled
entrywise for coarse rows inside the window. The fine columns may go outside it. -/
theorem gram_near_entrywise (φ : X → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (fr : ∀ i, ∑ k, |F i k| ≤ A) (lc : ∀ k, ∑ j, |L j k| ≤ B)
    (N : ℕ) (s : X → Finset Y) (t : Y → Finset X)
    (hs : ∀ i, (s i).card ≤ N) (ht : ∀ k, (t k).card ≤ N)
    (supp : ∀ i k, φ i ≠ 0 → L i k ≠ F i k → k ∈ s i ∧ i ∈ t k)
    (size : ∀ i k, φ i ≠ 0 → |L i k - F i k| ≤ δ) :
    ∀ i, ∑ j, (if φ i ≠ 0 ∧ φ j ≠ 0 then
      |(L * Lᵀ) i j - (F * Fᵀ) i j| else 0) ≤ (N:ℝ)*δ * B + A * ((N:ℝ)*δ) := by
  refine gram_near φ hA hB (mul_nonneg (Nat.cast_nonneg N) hδ) fr lc ?_ ?_
  · intro i hi
    apply sum_of_stencil (s i) _ hδ (hs i) _ (fun k => size i k hi)
    intro k h
    exact (supp i k hi (fun eq => h (by simp [eq]))).1
  · intro k
    refine sum_of_stencil (t k) _ hδ (ht k) ?_ ?_
    · intro i h
      by_cases hi : φ i ≠ 0
      · exact (supp i k hi (fun eq => h (by simp [eq]))).2
      · simp [hi] at h
    · intro i
      by_cases hi : φ i ≠ 0
      · simpa only [ite_eq_left hi] using size i k hi
      · simpa only [ite_eq_right hi] using hδ

end KS.Decay
