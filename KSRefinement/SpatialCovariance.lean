import KSRefinement.HeatRowMass

/-!
# Exponential decay of the spatial covariance after heat smoothing

The estimate transfers a spatial weight to both heat kernels and the
unsmoothed covariance. At most half of the covariance exponent is used
in this transfer. The remaining half controls the sum on the slice.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U a C H : ℝ}

def reduced (r : ℝ) := min (1/4) (r/2)
theorem reduced_pos (hr : 0 < r) : 0 < reduced r := lt_min (by norm_num) (half_pos hr)

def Decays (F : Vertex N → Vertex N → ℝ) (r p C : ℝ) : Prop :=
  ∀ x y, |F x y| ≤ C * profile r p x y

def smoothPair (F : Op N) (V : Vertex N → Vertex N → ℝ) (x y : Vertex N) :=
  ∑ z, ∑ w, matrix F x z * matrix F y w * V z w

theorem distance_weight (hr : 0 < r) (hp : 0 < p) (hu : 0 < U)
    (x y z w : Vertex N) :
    reduced r * separation x y / max p U ≤
      separation x z / (4*U) + separation y w / (4*U) + reduced r * separation z w / p := by
  have h := reduced_pos hr
  have hb (x y : Vertex N) :
      reduced r * separation x y / max p U ≤ separation x y / (4*U) := by
    have hxy := separation_nonneg x y
    refine (div_le_div_of_nonneg_left (by positivity) hu (le_max_right p U)).trans ?_
    rw [show separation x y / (4*U) = 1/4 * separation x y / U by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) hxy) hu.le
  have hc : reduced r * separation z w / max p U ≤ reduced r * separation z w / p :=
    div_le_div_of_nonneg_left (mul_nonneg h.le (separation_nonneg ..)) hp (le_max_left ..)
  refine le_trans ?_ (add_le_add (add_le_add (hb x z) (hb y w)) hc)
  rw [← add_div,← add_div,← mul_add,← mul_add]
  apply div_le_div_of_nonneg_right _ (hp.le.trans (le_max_left ..))
  apply mul_le_mul_of_nonneg_left _ h.le
  rw [separation_comm y w]
  linarith only [separation_triangle x z y,separation_triangle z w y]

theorem profile_transfer (hr : 0 < r) (hp : 0 < p) (hu : 0 < U)
    (x y z w : Vertex N) :
    profile r p z w ≤ exp (separation x z / (4*U)) * exp (separation y w / (4*U)) *
      profile (reduced r) p z w * profile (reduced r) (max p U) x y := by
  simp only [profile,← exp_add]
  apply exp_le_exp.mpr
  have h₁ : 2 * reduced r ≤ r := by
    have hv : reduced r ≤ r / 2 := min_le_right ..
    linarith
  have h₂ := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (separation_nonneg z w)) hp.le
  rw [mul_assoc,mul_div_assoc] at h₂
  simp only [neg_mul,neg_div]
  linarith only [h₂,distance_weight hr hp hu x y z w]

theorem smooth_overlap {V : Vertex N → Vertex N → ℝ} (hv : Decays V r p C)
    (hr : 0 < r) (hp : 0 < p) (hu : 0 < U) (hC : 0 ≤ C)
    (F : Op N) (x y : Vertex N) :
    |smoothPair F V x y| ≤
      C * profile (reduced r) (max p U) x y *
        overlap (reduced r) p (weightedRow F U x) (weightedRow F U y) := by
  unfold smoothPair overlap
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [abs_mul,abs_mul,weightedRow,weightedRow]
  refine (mul_le_mul_of_nonneg_left ((hv z w).trans
    (mul_le_mul_of_nonneg_left (profile_transfer hr hp hu x y z w) hC)) (by positivity)).trans_eq ?_
  ring

def smoothCost (r : ℝ) (j : ℕ) := rowCost j ^ 2 * (1+areaCost (reduced r))

theorem smoothCost_pos (hr : 0 < r) (j : ℕ) : 0 < smoothCost r j :=
  mul_pos (pow_pos (rowCost_pos j) _) (add_pos zero_lt_one (areaCost_pos (reduced_pos hr)))

theorem Decays.smoothed {V : Vertex N → Vertex N → ℝ} (hv : Decays V r p C)
    (hr : 0 < r) (hp : mesh N ≤ p) (hC : 0 ≤ C)
    {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1) (hu : 0 ≤ u) (ht : u ≤ 1) :
    Decays (smoothPair (word l * heat N u) V) (reduced r) (max p (length N u))
      (smoothCost r l.length * C / length N u ^ (2*l.length) *
        (min 1 (p / length N u))^2) := by
  intro x y
  have h := heat_mass hl hd hu ht
  have hU := length_pos N hu
  refine (smooth_overlap hv hr ((mesh_pos N).trans_le hp) hU hC _ x y).trans ?_
  refine (mul_le_mul_of_nonneg_left
    ((h x).bound (h y) (reduced_pos hr) hp hU) (mul_nonneg hC (exp_pos _).le)).trans_eq ?_
  rw [smoothCost,mul_comm 2 l.length,pow_mul,div_pow,profile]
  ring

def polynomialCost (r : ℝ) (m : ℕ) := (m.factorial:ℝ) / r^m * exp r

theorem polynomialCost_pos (hr : 0 < r) (m : ℕ) : 0 < polynomialCost r m := by
  unfold polynomialCost
  positivity

theorem Decays.polynomial {V : Vertex N → Vertex N → ℝ} (hv : Decays V r p C)
    (hr : 0 < r) (hp : 0 < p) (hC : 0 ≤ C) (m : ℕ) (x y : Vertex N) :
    |V x y| * (1+separation x y/p)^m ≤ C * polynomialCost r m := by
  let D := separation x y / p
  have hD : 0 ≤ D := div_nonneg (separation_nonneg ..) hp.le
  have hm : 0 < (m.factorial:ℝ) := by positivity
  have he := (div_le_iff₀ hm).mp (pow_div_factorial_le_exp (r * (1+D))
    (by positivity) m)
  rw [mul_pow] at he
  have hw : (1+D)^m ≤ (m.factorial:ℝ) / r^m * exp (r*(1+D)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hr m)]
    simpa only [mul_comm] using he
  refine (mul_le_mul (hv x y) hw (by positivity) (mul_nonneg hC (exp_pos _).le)).trans_eq ?_
  rw [polynomialCost,mul_mul_mul_comm C,profile,← exp_add]
  unfold D
  rw [show -r * separation x y / p + r*(1+separation x y / p) = r by ring,mul_assoc]

/-- The covariance convolution in (T4). The input matrix can be any
kernel with the exponential decay of an unsmoothed shell. -/
theorem Decays.T4 {V : Vertex N → Vertex N → ℝ} (hv : Decays V r p C)
    (hr : 0 < r) (hp : mesh N ≤ p) (hC : 0 ≤ C)
    {l : List (Vertex N)} (hl : Steps l) (hd : l.length ≤ 1) (hu : 0 ≤ u) (ht : u ≤ 1)
    (m : ℕ) (x y : Vertex N) :
    |smoothPair (word l * heat N u) V x y| *
        (1+separation x y / max p (length N u))^m ≤
      smoothCost r l.length * C / length N u ^ (2*l.length) *
        (min 1 (p / length N u))^2 * polynomialCost (reduced r) m := by
  have h := smoothCost_pos hr l.length
  have hU := length_pos N hu
  exact (hv.smoothed hr hp hC hl hd hu ht).polynomial (reduced_pos hr)
    (hU.trans_le (le_max_right ..)) (by positivity) m x y

end KS.SpatialHeat
