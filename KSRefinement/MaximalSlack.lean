import KSRefinement.MaximalSlice

/-!
# Paying for derivatives by a small power of the smoothing length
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

theorem slack (hk : 600 ≤ k) (hr : 0 < r) (hr' : r ≤ 2)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (hd : d ≤ 6) :
    (r ^ s)^k ≤ 2^k * r^d := by
  rcases le_total r 1 with h|h
  · refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg hr.le _)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hr h
    have hk' : (600:ℝ) ≤ k := by exact_mod_cast hk
    have hd' : (d:ℝ) ≤ 6 := by exact_mod_cast hd
    nlinarith
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  apply pow_le_pow_left₀ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le h hs').trans (by rwa [Real.rpow_one])

theorem absorb_four (hk : 600 ≤ k) (hr : 0 < r) (hr' : r ≤ 2)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a) :
    (rowCost k / r)^2 * (a * r^s)^k ≤ (rowCost k)^2 * (2*a)^k * r^2 := by
  rw [mul_pow a]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (slack hk hr hr' hs hs' (d := 4) (by decide)) (by positivity)) (sq_nonneg _)).trans ?_
  rw [mul_pow]
  apply le_of_eq
  field_simp
  ring

theorem absorb_space_time (hk : 600 ≤ k) (hr : 0 < r) (hr' : r ≤ 2)
    (hs : 1/100 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a) (d : ℕ) (α : ℝ) :
    (rowCost k/r)^2 * (r^(α+d+s) * (a / r^α / r^d))^k ≤
      (rowCost k)^2 * (2*a)^k * r^2 := by
  have he : r^(α+d+s) * (a / r^α / r^d) = a * r^s := by
    rw [Real.rpow_add hr,Real.rpow_add hr,Real.rpow_natCast]
    have h := Real.rpow_pos_of_pos hr α
    field_simp
    ring
  rw [he]
  exact absorb_four hk hr hr' hs hs' ha

end KS.Maximal
