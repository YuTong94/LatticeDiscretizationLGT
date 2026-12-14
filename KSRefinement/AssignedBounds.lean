import KSRefinement.AssignedColors

/-!
# Upper and comparison bounds for a positive rooted assignment
-/

noncomputable section
namespace KS.SlabTime
open Finset Real
open Cover (Edge Field Tempered damped edgeRadius)

variable {N : ℕ} {c : ℝ} {A B : Field}

def sizeAtRoot (c : ℝ) (A : Field) := ∑' b, damped (exponent c) A b

theorem sizeAtRoot_nonneg (c : ℝ) (A : Field) : 0 ≤ sizeAtRoot c A :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le

theorem assigned_le (hc : Short c) (hN : 0 < N) (ha : Tempered A) :
    assigned N c 0 A ≤ densityCost c * sizeAtRoot c A ^ 2 := by
  have hs := ha.summable (exponent_pos hc.1)
  have hh := (hs.hasSum.mul hs.hasSum
    (summable_mul_of_summable_norm hs.norm hs.norm)).mul_left (densityCost c)
  rw [sq]
  refine hasSum_le (fun b => ?_) (assigned_sum hc hN ha) hh
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (rooted_bound hc hN 0 _ _) (by positivity :
    0 ≤ |A b.1| * |A b.2|)).trans_eq ?_
  simp only [damped,edgeRadius,sub_zero,mul_add,exp_add]
  ring

theorem power_triangle (hc : 0 < c) {u v w : Modes} (h : ∀ i, w i = u i - v i) :
    power c u ≤ 2*power c v + 2*power c w := by
  unfold power
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hh : kinetic (u i) ≤ 2*(kinetic (v i)+kinetic (w i)) := by
    rw [h,kinetic_sub]
    have he := kinetic_nonneg (u i - (v i + v i))
    rw [kinetic_sub,pairing_add_right,kinetic_add] at he
    change 0 ≤ kinetic (u i) - 2*(pairing (u i) (v i)+pairing (u i) (v i)) +
      (kinetic (v i)+2*kinetic (v i)+kinetic (v i)) at he
    linarith only [he]
  exact (mul_le_mul_of_nonneg_left hh (factor_pos hc i).le).trans_eq (by ring)

theorem assigned_triangle (hc : Short c) (hN : 0 < N) (ha : Tempered A) (hb : Tempered B) :
    assigned N c 0 A ≤ 2 * assigned N c 0 B + 2 * assigned N c 0 (A-B) := by
  unfold assigned cube
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ =>
    power_triangle hc.1 (signal_sub hc hN ha hb u)) (by positivity)

end KS.SlabTime
