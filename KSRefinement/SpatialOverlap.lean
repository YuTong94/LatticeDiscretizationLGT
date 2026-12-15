import KSRefinement.SpatialArea

/-!
# Quadratic mass of the smoothed covariance

The same upper bound controls the two ways of summing over the spatial
slice. One uses absolute row sums. The other uses squared row norms
and the area of the covariance profile.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U a C H : ℝ}

variable {f g : Field N}

/-- Row bounds after moving part of an exponential weight onto the heat kernel. -/
structure RowMass (f : Field N) (U H : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  total : ∑ x, f x ≤ H
  square : ∑ x, (f x)^2 ≤ H^2 * (mesh N / U)^2

def overlap (r p : ℝ) (f g : Field N) :=
  ∑ x, ∑ y, f x * g y * profile r p x y

theorem RowMass.coarse (hf : RowMass f U H) (hg : RowMass g U H)
    (hr : 0 < r) (hp : 0 < p) : overlap r p f g ≤ H^2 := by
  have hf' : 0 ≤ H := (sum_nonneg fun x _ => hf.nonneg x).trans hf.total
  rw [sq]
  refine le_trans ?_ (mul_le_mul hf.total hg.total (sum_nonneg fun y _ => hg.nonneg y) hf')
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right
    (mul_nonneg (hf.nonneg x) (hg.nonneg y)) (profile_le_one hr.le hp x y)

theorem RowMass.diagonal (hf : RowMass f U H) (hr : 0 < r) (hp : mesh N ≤ p) :
    ∑ x, ∑ y, (f x)^2 * profile r p x y ≤ H^2 * areaCost r * (p/U)^2 := by
  have h := areaCost_pos hr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hf.square
    (by positivity : 0 ≤ areaCost r * (p / mesh N)^2)).trans_eq ?_)
  · rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (profile_sum hr hp x) (sq_nonneg _)
  have ht := mesh_pos N
  rw [show p/U = mesh N / U * (p/mesh N) by
    rw [div_mul_div_comm,mul_comm U, mul_div_mul_left _ _ ht.ne']]
  ring

theorem RowMass.fine (hf : RowMass f U H) (hg : RowMass g U H)
    (hr : 0 < r) (hp : mesh N ≤ p) :
    overlap r p f g ≤ H^2 * areaCost r * (p/U)^2 := by
  have hh := hg.diagonal hr hp
  rw [sum_comm] at hh
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ ((add_le_add (hf.diagonal hr hp) hh).trans_eq (two_mul _).symm)
  rw [overlap,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [profile_comm r p y x,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (f x - g y)])
    (exp_pos _).le

theorem RowMass.bound (hf : RowMass f U H) (hg : RowMass g U H)
    (hr : 0 < r) (hp : mesh N ≤ p) (hu : 0 < U) :
    overlap r p f g ≤ H^2 * (1+areaCost r) * (min 1 (p/U))^2 := by
  rcases le_total U p with h|h
  · rw [min_eq_left ((one_le_div hu).mpr h),one_pow,mul_one]
    exact (hf.coarse hg hr ((mesh_pos N).trans_le hp)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (areaCost_pos hr).le))
  rw [min_eq_right ((div_le_one hu).mpr h)]
  exact (hf.fine hg hr hp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) (sq_nonneg _))

end KS.SpatialHeat
