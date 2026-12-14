import KSRefinement.CellGrowth

/-!
# Exponential rows for matrices between different sets of labels

Both index sets are located in one pseudometric space. A range bound
plus an entry bound gives a row estimate at any fixed exponential rate.
-/
noncomputable section
namespace KS.Decay
open Finset Real
open scoped Matrix

variable {Z I J K : Type} [PseudoMetricSpace Z]

def Band (p : I → Z) (q : J → Z) (D : ℝ) (A : Matrix I J ℝ) :=
  ∀ i j, A i j ≠ 0 → dist (p i) (q j) ≤ D

def ExpRows [Fintype J] (p : I → Z) (q : J → Z) (η M : ℝ) (A : Matrix I J ℝ) :=
  ∀ i, ∑ j, exp (η * dist (p i) (q j)) * |A i j| ≤ M

variable {p : I → Z} {q : J → Z} {r : K → Z} {A B : Matrix I J ℝ} {H : Matrix J K ℝ}
    {D E M L C η : ℝ}

theorem Band.transpose (h : Band p q D A) : Band q p D Aᵀ := by
  intro i j hij
  rw [dist_comm]
  exact h _ _ hij

theorem Band.sub (h : Band p q D A) (hb : Band p q D B) : Band p q D (A-B) := by
  intro i j hij
  by_cases ha : A i j = 0
  · exact hb _ _ (fun h' => hij (by simp [ha,h']))
  exact h _ _ ha

theorem Band.one [DecidableEq I] (p : I → Z) (h : 0 ≤ D) : Band p p D 1 := by
  intro i j hij
  by_cases he : i = j
  · rwa [he,dist_self]
  exact False.elim (hij (Matrix.one_apply_ne he))

theorem Band.mul [Fintype J] (h : Band p q D A) (hh : Band q r E H) :
    Band p r (D+E) (A*H) := by
  intro i k hik
  by_contra! hc
  apply hik
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases ha : A i j = 0
  · exact mul_eq_zero_of_left ha _
  exact mul_eq_zero_of_right _ (by
    by_contra hb
    exact (not_le.mpr hc) ((dist_triangle _ (q j) _).trans (add_le_add (h _ _ ha) (hh _ _ hb))))

variable [Fintype J]

theorem Band.rows (h : Band p q D A) (hg : GrowthAt q 1 C)
    (hm : 0 ≤ M) (he : ∀ i j, |A i j| ≤ M) (hη : 0 ≤ η) :
    ExpRows p q η (exp ((η+1)*D) * C * M) A := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hg (p i)) (exp_pos _).le) hm)
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hz : A i j = 0
  · rw [hz,abs_zero,mul_zero]
    positivity
  refine mul_le_mul ?_ (he i j) (abs_nonneg _) (by positivity)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (h i j hz) (show 0 ≤ η + 1 by positivity)]

theorem ExpRows.mono (h : ExpRows p q η M A) (he : M ≤ L) : ExpRows p q η L A :=
  fun i => (h i).trans he

theorem ExpRows.plain (h : ExpRows p q η M A) (hη : 0 ≤ η) (i : I) :
    ∑ j, |A i j| ≤ M := by
  refine le_trans (sum_le_sum fun j _ => ?_) (h i)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_exp (mul_nonneg hη dist_nonneg))

theorem ExpRows.apply (h : ExpRows p q η M A) (hη : 0 ≤ η) (v : J → ℝ) (i : I) :
    |(A *ᵥ v) i| ≤ M * ‖v‖ := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.plain hη i) (norm_nonneg v)))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,← Real.norm_eq_abs (v j)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)

theorem ExpRows.norm [Fintype I] (h : ExpRows p q η M A) (hη : 0 ≤ η)
    (hm : 0 ≤ M) (v : J → ℝ) : ‖A *ᵥ v‖ ≤ M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact h.apply hη v i

theorem ExpRows.mul [Fintype K] (h : ExpRows p q η M A) (hh : ExpRows q r η L H)
    (hη : 0 ≤ η) (hl : 0 ≤ L) : ExpRows p r η (M*L) (A*H) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) hl)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j)
    (mul_nonneg (exp_pos _).le (abs_nonneg _)))
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (exp_pos _).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (dist_triangle _ (q j) _) hη)) (by positivity)).trans_eq ?_
  rw [mul_add,exp_add]
  ring

end KS.Decay
