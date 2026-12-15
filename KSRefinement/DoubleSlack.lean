import KSRefinement.MaximalConstants

/-!
# Two smoothing lengths in the quadratic estimate

Use the outer length for the spatial maximum. The weight in the
second time variable gives the additional small factor needed
when the outer length is smaller than the inner one.
-/
noncomputable section
namespace KS.Maximal
open MeasureTheory Set Finset
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {I J : Type} {m k : ℕ} {a b c r : ℝ} {f g : Ω → ℝ}
open SpatialHeat Wilson
variable {N : ℕ} [NeZero N]
variable {F : Ω → Field N} {l : List (Vertex N)} {u α p s : ℝ} {d : ℕ}
variable {U V v w : ℝ} {i j : Bool}

def attenuation (U V : ℝ) := min 1 (U^(2/5:ℝ) / V^(2/5:ℝ))

theorem attenuation_pos (hU : 0 < U) (hV : 0 < V) : 0 < attenuation U V :=
  lt_min one_pos (by positivity)

theorem length_weights (hU : 0 < U) (hV : 0 < V) :
    U^(83/50:ℝ) * V^(2/5:ℝ) * (attenuation U V / U^2) =
      U^(3/50:ℝ) * min 1 ((V/U)^(2/5:ℝ)) := by
  have he : U^(83/50:ℝ) = U^(3/50:ℝ)*U^2 / U^(2/5:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hU,← Real.rpow_sub hU]
    norm_num
  have hp := Real.rpow_pos_of_pos hU (2/5)
  have hq := Real.rpow_pos_of_pos hV (2/5)
  rw [he,attenuation,Real.div_rpow hV.le hU.le]
  rcases le_total (U^(2/5:ℝ)) (V^(2/5:ℝ)) with h|h
  · rw [min_eq_right ((div_le_one hq).mpr h),min_eq_left ((one_le_div hp).mpr h)]
    field_simp
    ring
  rw [min_eq_left ((one_le_div hq).mpr h),min_eq_right ((div_le_one hp).mpr h)]
  field_simp
  ring

theorem four_ratio (hk : 600 ≤ k) (h : 0 < r) :
    (min 1 (r^(2/5:ℝ)))^k ≤ r^4 := by
  rcases le_total r 1 with h'|h'
  · refine (pow_le_pow_left₀ (by positivity) (min_le_right _ _) k).trans ?_
    rw [← Real.rpow_mul_natCast h.le,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge h h'
    have hn : (600:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  simpa using (pow_le_pow_left₀ (show 0 ≤ min 1 (r^(2/5:ℝ)) by positivity)
    (min_le_left _ _) k).trans ((one_pow k).le.trans (one_le_pow₀ (n := 4) h'))

theorem double_slack (hk : 600 ≤ k) (hU : 0 < U) (hu : U ≤ 2) (hV : 0 < V) :
    (U^(83/50:ℝ) * V^(2/5:ℝ) * (attenuation U V / U^2))^k ≤ 2^k * U^2 * V^4 := by
  rw [length_weights hU hV,mul_pow]
  refine (mul_le_mul (slack hk hU hu (s := 3/50) (by norm_num) (by norm_num)
    (d := 6) le_rfl) (four_ratio hk (div_pos hV hU)) (by positivity)
      (by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

def jump (i : Bool) (r : ℝ) := if i then r^2 else 1

theorem jump_pos (i : Bool) (hr : 0 < r) : 0 < jump i r := by
  unfold jump
  split <;> positivity

def price (b U V : ℝ) := b * (attenuation U V / U^2)

theorem double_adjust (hk : 600 ≤ k) (hU : 0 < U) (hu : U ≤ 2) (hV : 0 < V)
    (hb : 0 ≤ b) (i j : Bool) :
    (rowCost k/V)^2 *
        (U^(83/50:ℝ) * jump i U * (V^(2/5:ℝ) * jump j V) *
          (4 * (price b U V / jump i U) / jump j V))^k ≤
      spaceCost k b * V^2 * U^2 := by
  have hi := jump_pos i hU
  have hj := jump_pos j hV
  have he : U^(83/50:ℝ) * jump i U * (V^(2/5:ℝ) * jump j V) *
      (4 * (price b U V / jump i U) / jump j V) =
      4*b * (U^(83/50:ℝ) * V^(2/5:ℝ) * (attenuation U V / U^2)) := by
    unfold price
    field_simp
    ring
  rw [he,mul_pow (4*b)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (double_slack hk hU hu hV) (by positivity)) (sq_nonneg _)).trans ?_
  apply le_of_eq
  unfold spaceCost
  rw [show (8:ℝ)*b = 4*b*2 by ring,mul_pow (4*b)]
  field_simp
  ring

end KS.Maximal
