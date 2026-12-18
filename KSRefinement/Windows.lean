import KSRefinement.Localization
import Mathlib.Tactic.FieldSimp

/-!
# Construction of a quadratic partition on a doubling lattice

The centers range over the entire periodic lattice. The degrees of freedom
may belong to a subset or include several components at the same site.
The windows are translates of a tent, normalized in the center index.
-/

noncomputable section
open Finset Real
namespace KS.Decay
variable {X Y : Type} [Fintype Y] [PseudoMetricSpace Y]
variable {M K : ℝ}

def tentWeight (M : ℝ) (i a : Y) := max (M - dist i a) 0

def tentScale (M : ℝ) (i : Y) := Real.sqrt (∑ a, tentWeight M i a ^ 2)

def tentWindow (M : ℝ) (a i : Y) := tentWeight M i a / tentScale M i

theorem tentScale_pos (hM : 0 < M) (i : Y) : 0 < tentScale M i := by
  apply Real.sqrt_pos.mpr
  have h : 0 < tentWeight M i i := by simpa [tentWeight] using hM
  exact lt_of_lt_of_le (pow_pos h 2)
    (single_le_sum (f := fun a => tentWeight M i a ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem tentScale_sq (M : ℝ) (i : Y) :
    (tentScale M i)^2 = ∑ a, (tentWeight M i a)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem tentWindow_support (hM : 0 < M) (a i : Y) :
    tentWindow M a i ≠ 0 ↔ dist i a < M := by
  rw [tentWindow, div_ne_zero_iff, and_iff_left (tentScale_pos hM i).ne']
  constructor
  · intro h
    by_contra! hi
    exact h (max_eq_right (sub_nonpos.mpr hi))
  · exact fun h => (lt_of_lt_of_le (sub_pos.mpr h) (le_max_left _ (0:ℝ))).ne'

theorem tentWindow_partition (hM : 0 < M) (i : Y) : ∑ a, (tentWindow M a i)^2 = 1 := by
  simp only [tentWindow, div_eq_mul_inv, mul_pow, inv_pow, ← sum_mul]
  rw [← tentScale_sq, mul_inv_cancel₀ (pow_ne_zero _ (tentScale_pos hM i).ne')]

private theorem raw_variation (i j : Y) :
    ∑ a, (tentWeight M i a - tentWeight M j a)^2 ≤
      (((univ.filter fun a => dist i a < M).card : ℝ) +
       ((univ.filter fun a => dist j a < M).card : ℝ)) * dist i j ^ 2 := by
  have h (a : Y) :
      (tentWeight M i a - tentWeight M j a)^2 ≤
      (if dist i a < M then dist i j ^ 2 else 0) + (if dist j a < M then dist i j ^ 2 else 0) := by
    have ha : |tentWeight M i a - tentWeight M j a| ≤ dist i j := by
      apply (abs_max_sub_max_le_abs _ _ _).trans
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact abs_dist_sub_le i j a
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hb
    by_cases hi : dist i a < M
    · rw [ite_eq_left hi]
      exact hb.trans (le_add_of_nonneg_right (by split <;> positivity))
    rw [ite_eq_right hi, zero_add]
    by_cases hj : dist j a < M
    · rwa [ite_eq_left hj]
    rw [ite_eq_right hj, tentWeight, tentWeight, max_eq_right (sub_nonpos.mpr (not_lt.mp hi)),
      max_eq_right (sub_nonpos.mpr (not_lt.mp hj))]
    simp
  refine (sum_le_sum (s := univ) fun a _ => h a).trans_eq ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, add_mul]

private theorem tent_count (hM : 0 < M) (i : Y) :
    ((univ.filter fun a => dist i a < M / 2).card : ℝ) * M^2 ≤ 4 * tentScale M i ^ 2 := by
  rw [tentScale_sq, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.filter fun a => dist i a < M/2)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro a ha
  have hb : M / 2 ≤ tentWeight M i a := by
    apply le_max_of_le_left
    linarith only [(mem_filter.mp ha).2]
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ M/2) hb 2]

private theorem normalized_variation (hM : 0 < M) (i j : Y) :
    tentScale M i * tentScale M j * ∑ a, (tentWindow M a i - tentWindow M a j)^2 ≤
      ∑ a, (tentWeight M i a - tentWeight M j a)^2 := by
  let U := tentScale M i
  let V := tentScale M j
  have hv (a : Y) :
      (tentWeight M i a - tentWeight M j a)^2 =
      U * V * (tentWindow M a i - tentWindow M a j)^2 +
        ((U^2-U*V) * (tentWindow M a i)^2 + (V^2-U*V) * (tentWindow M a j)^2) := by
    have hi : tentWeight M i a = U * tentWindow M a i :=
      (mul_div_cancel₀ _ (tentScale_pos hM i).ne').symm
    have hj : tentWeight M j a = V * tentWindow M a j :=
      (mul_div_cancel₀ _ (tentScale_pos hM j).ne').symm
    rw [hi, hj]
    ring
  simp_rw [hv, sum_add_distrib, ← mul_sum, tentWindow_partition hM]
  apply le_add_of_nonneg_right
  linarith only [sq_nonneg (U - V)]

/-- Doubling is only needed for the centers. In particular gauge fixing may
delete an arbitrary subset of the field coordinates. -/
theorem tentWindow_smooth (hK : 0 ≤ K) (hM : 0 < M)
    (hdbl : ∀ i j : Y, ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      K * ((univ.filter fun a => dist j a < M/2).card : ℝ)) (i j : Y) :
    ∑ a, (tentWindow M a i - tentWindow M a j)^2 ≤ 8*K * dist i j ^ 2 / M^2 := by
  have hc (p q : Y) : ((univ.filter fun a => dist p a < M).card : ℝ) * M^2 ≤
      4*K * tentScale M q ^ 2 := by
    apply (mul_le_mul_of_nonneg_right (hdbl p q) (sq_nonneg M)).trans
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (tent_count hM q) hK).trans_eq (by ring)
  have hcnt (p : Y) : ((univ.filter fun a => dist p a < M).card : ℝ) * M^2 ≤
      4*K * (tentScale M i * tentScale M j) := by
    rcases le_total (tentScale M i) (tentScale M j) with h | h
    · exact (hc p i).trans (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul_of_nonneg_left h (tentScale_pos hM i).le) (by positivity))
    · exact (hc p j).trans (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact mul_le_mul_of_nonneg_right h (tentScale_pos hM j).le) (by positivity))
  apply (le_div_iff₀ (pow_pos hM 2)).mpr
  apply le_of_mul_le_mul_left _ (mul_pos (tentScale_pos hM i) (tentScale_pos hM j))
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right ((normalized_variation hM i j).trans (raw_variation i j))
    (sq_nonneg M)).trans
  linarith only [mul_le_mul_of_nonneg_right (add_le_add (hcnt i) (hcnt j)) (sq_nonneg (dist i j))]

variable [Fintype X] [PseudoMetricSpace X]

theorem relative_ball_half_gap {H : Matrix X X ℝ} {μ C g ε : ℝ}
    (hμ : 0 < μ) (hK : 0 ≤ K) (hM : 0 < M)
    (hsym : ∀ i j, H i j = H j i) (hrows : Rows μ C H)
    (site : X → Y) (hsite : ∀ i j, dist (site i) (site j) ≤ dist i j)
    (hdbl : ∀ i j : Y, ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      K * ((univ.filter fun a => dist j a < M/2).card : ℝ))
    (flat : Y → Matrix X X ℝ) (hflat : ∀ a, Gap g (flat a))
    (hflat_sym : ∀ a i j, flat a i j = flat a j i)
    (hnear : ∀ a i, ∑ j, (if dist (site i) a < M ∧ dist (site j) a < M
      then |H i j - flat a i j| else 0) ≤ ε)
    (hε : ε ≤ g / 4) (hscale : 8*K*C / (M^2*μ^2) ≤ g / 4) :
    Gap (g / 2) H := by
  let φ : Y → X → ℝ := fun a i => tentWindow M a (site i)
  apply localized_half_gap hμ (by positivity : 0 ≤ 8*K) hM hsym hrows φ
    (fun i => tentWindow_partition hM (site i)) _ flat hflat hflat_sym _ hε hscale
  · intro i j
    exact (tentWindow_smooth hK hM hdbl (site i) (site j)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hsite i j) 2) (by positivity)) (sq_nonneg _))
  · simpa only [φ, tentWindow_support hM] using hnear

theorem ball_half_gap {H : Matrix X X ℝ} {μ C g ε : ℝ}
    (hμ : 0 < μ) (hK : 0 ≤ K) (hM : 0 < M)
    (hsym : ∀ i j, H i j = H j i) (hrows : Rows μ C H)
    (hdbl : ∀ i j : X, ((univ.filter fun a => dist i a < M).card : ℝ) ≤
      K * ((univ.filter fun a => dist j a < M/2).card : ℝ))
    (flat : X → Matrix X X ℝ) (hflat : ∀ a, Gap g (flat a))
    (hflat_sym : ∀ a i j, flat a i j = flat a j i)
    (hnear : ∀ a i, ∑ j, (if dist i a < M ∧ dist j a < M
      then |H i j - flat a i j| else 0) ≤ ε)
    (hε : ε ≤ g / 4) (hscale : 8*K*C / (M^2*μ^2) ≤ g / 4) :
    Gap (g / 2) H :=
  relative_ball_half_gap hμ hK hM hsym hrows id (fun _ _ => le_rfl)
    hdbl flat hflat hflat_sym hnear hε hscale

end KS.Decay
