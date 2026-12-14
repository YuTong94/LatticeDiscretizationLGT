import KSRefinement.ComplexFace

/-!
# Wilson comparison for the oscillator face weight

Two terms of the entire series are sufficient. The estimates do not
divide by a spatial or temporal frequency and include every zero mode.
-/

noncomputable section
namespace KS.Slab
open Fiber Real Finset

variable {N : ℕ} {c r u : ℝ}

def wilson (c : ℝ) (i j : Dir) := if i = 0 ∨ j = 0 then 1/c else c
def consistency (c : ℝ) := c * (12*c^2 + 2)

theorem consistency_pos (hc : 0 < c) : 0 < consistency c := by
  unfold consistency
  positivity

theorem magnetic_error (hc : 0 < c) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    |magnetic c r u - c| ≤ c * (3*(c^2*r) + 2*u) := by
  let x := c^2*r
  have hx : 0 ≤ x := by unfold x; positivity
  have h₁ := zero_lt_one.trans_le (series_one hx)
  have h₃ := series_nonneg hx 3
  have h₄ := series_nonneg hx 4
  have h₃' : series 3 x ≤ series 1 x := series_decrease hx (by decide)
  have h₄' : series 4 x ≤ series 1 x := series_decrease hx (by decide)
  have hA : 2 * series 2 x = 1 + 2*x*series 4 x := by
    rw [series_rec hx 2]
    norm_num [Nat.factorial]
    ring
  have hB : series 1 x = 1 + x*series 3 x := by rw [series_rec hx 1]; norm_num
  have he : magnetic c r u - c =
      c * (2*x*series 4 x - (2*u+x)*series 3 x) / series 1 x := by
    change 2*c * (series 2 x - u * series 3 x) / series 1 x - c = _
    rw [div_sub' h₁.ne']
    congr 1
    linear_combination c * hA - c * hB
  rw [he,abs_div,abs_mul,abs_of_pos hc,abs_of_pos h₁,div_le_iff₀ h₁,mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*x*series 4 x),
    abs_of_nonneg (by positivity : 0 ≤ (2*u+x)*series 3 x)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₄' (by positivity : 0 ≤ 2*x))
    (mul_le_mul_of_nonneg_left h₃' (by positivity : 0 ≤ 2*u+x))).trans_eq (by unfold x; ring)

theorem phase_error (θ : Momentum) (m : Alias N) (i : Dir) :
    N * ‖phaseAt θ m i - 1‖^2 ≤ 2 * √(lambda θ m) := by
  have he : (N:ℝ) * ‖phaseAt θ m i - 1‖ ≤ √(lambda θ m) := by
    simpa only [q,norm_mul,Complex.norm_natCast,phaseAt] using axis_le θ m i
  have hl : ‖phaseAt θ m i - 1‖ ≤ 2 := by
    simpa only [phaseAt_norm,norm_one,one_add_one_eq_two] using norm_sub_le (phaseAt θ m i) 1
  rw [sq,← mul_assoc,mul_comm 2]
  exact mul_le_mul he hl (norm_nonneg _) (sqrt_nonneg _)

theorem spatial_error (θ : Momentum) (m : Alias N) :
    N * spatial θ m ≤ 4 * √(lambda θ m) := by
  rw [spatial,mul_add]
  linarith only [phase_error θ m 1,phase_error θ m 2]

theorem temporal_error (θ : Momentum) (m : Alias N) :
    N * temporal θ m ≤ √(lambda θ m) := by
  have ht := phase_error θ m 0
  rw [time_norm (phaseAt_norm θ m 0)] at ht
  unfold temporal
  linarith only [ht]

theorem weight_error (hc : 0 < c) (θ : Momentum) (m : Alias N) (i j : Dir) :
    N * |faceWeight c θ (m,i,j) - wilson c i j| ≤ consistency c * √(lambda θ m) := by
  have hw := consistency_pos hc
  unfold faceWeight wilson
  split
  · simp [mul_nonneg hw.le (sqrt_nonneg _)]
  have hm := magnetic_error hc (spatial_bounds θ m).1 (time_bounds (phaseAt_norm θ m 0)).1
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)).trans ?_
  unfold consistency
  have ht := temporal_error θ m
  unfold temporal at ht
  linarith only [mul_le_mul_of_nonneg_left (spatial_error θ m) (pow_nonneg hc.le 3),
    mul_le_mul_of_nonneg_left ht hc.le]

end KS.Slab
