import KSRefinement.EllipticBound
import KSRefinement.StripRows
import KSRefinement.SystemAnalytic

/-!
# A complex inverse in a mesh-independent neighborhood

Use the real two-derivative estimate once, at the center of the ball.
A Schwarz estimate on the image of each fixed vector then proves a
uniform lower bound throughout the smaller ball.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Real Metric

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def size (θ : Momentum) (p : Pair N) := H2 θ p.1 + ‖p.2‖
def matrixCost (c : ℝ) := 4*modeCost c + columnCost*rowCost + avgCost
def realCost (c : ℝ) := 2 * regularity (Slab.lower c) (Slab.upper c)
def invertibleRadius (c : ℝ) := Disk.inverseRadius (radius c) (matrixCost c) (realCost c)
def inverse (N : ℕ) (c : ℝ) (z : Point) := Ring.inverse (system N c z)

theorem size_nonneg (θ : Momentum) (p : Pair N) : 0 ≤ size θ p :=
  add_nonneg (H2_nonneg _ _) (norm_nonneg _)

theorem le_size (θ : Momentum) (p : Pair N) : ‖p‖ ≤ size θ p := by
  rw [Prod.norm_def]
  exact max_le ((le_H2 θ p.1).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (H2_nonneg _ _))

theorem matrixCost_pos (hc : 0 < c) : 0 < matrixCost c :=
  add_pos (add_pos (mul_pos (by norm_num) (modeCost_pos hc))
    (mul_pos columnCost_pos rowCost_pos)) avgCost_pos

theorem regularity_pos (hc : 0 < c) : 0 < regularity (Slab.lower c) (Slab.upper c) := by
  have ha := Slab.lower_pos hc
  have hb := cost_pos ha (show 1 ≤ Slab.upper c from le_max_left _ _)
  unfold regularity
  positivity

theorem realCost_pos (hc : 0 < c) : 0 < realCost c := mul_pos zero_lt_two (regularity_pos hc)

theorem invertibleRadius_pos (hc : 0 < c) : 0 < invertibleRadius c :=
  Disk.inverseRadius_pos (radius_pos c) (matrixCost_pos hc) (realCost_pos hc)

theorem bigger (h : z ∈ ball (center θ) (invertibleRadius c)) : z ∈ ball (center θ) (radius c) :=
  Disk.enlarge h

theorem system_bound (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (radius c)) (p : Pair N) :
    ‖system N c z p‖ ≤ matrixCost c * size θ p := by
  have hu := radius_one h
  have hs : H2 θ p.1 ≤ size θ p := le_add_of_nonneg_right (norm_nonneg _)
  have ht : ‖p.2‖ ≤ size θ p := le_add_of_nonneg_left (H2_nonneg _ _)
  have hx := (le_H2 _ _).trans hs
  have hm := modeCost_pos hc
  have ha := avgCost_pos
  have hcol := columnCost_pos
  have hr := rowCost_pos
  have hp := size_nonneg θ p
  rw [system_apply,Prod.norm_def,matrixCost,add_mul,add_mul]
  apply max_le
  · refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact (elliptic_bound hc hN h p.1).trans (mul_le_mul_of_nonneg_left hs (by positivity))
    · rw [mul_assoc]
      exact (column_bound hN hθ hu _).trans (mul_le_mul_of_nonneg_left
        ((row_bound hN hθ (radius_gram h) _).trans (mul_le_mul_of_nonneg_left hx hr.le)) hcol.le)
    exact (inject_bound hN hθ hu _).trans (mul_le_mul_of_nonneg_left ht ha.le)
  exact (average_bound hN hθ hu _).trans ((mul_le_mul_of_nonneg_left hx ha.le).trans
    (le_add_of_nonneg_left (by positivity)))

theorem system_lower (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (p : Pair N) :
    size θ p ≤ realCost c * ‖system N c (center θ) p‖ := by
  rw [system_real,saddle_apply,Prod.norm_def,realCost,mul_comm 2,mul_assoc,two_mul]
  exact ((Slab.quadratic N hc θ).H2_estimate hN hθ (Slab.diagonal N c θ) p.1 p.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_max_left _ _) (le_max_right _ _))
      (regularity_pos hc).le)

theorem complex_lower (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (invertibleRadius c)) (p : Pair N) :
    size θ p ≤ 2 * realCost c * ‖system N c z p‖ :=
  Disk.persist (T := system N c) (x := center θ) (radius_pos c) (matrixCost_pos hc)
    (realCost_pos hc) (size_nonneg θ) (fun _ hu => system_holo hN hθ hu)
    (fun _ hu => system_bound hc hN hθ hu) (system_lower hc hN hθ) h p

theorem system_unit (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (invertibleRadius c)) : IsUnit (system N c z) :=
  Disk.unit_of_bound (le_size θ) (complex_lower hc hN hθ h)

theorem inverse_holo (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (invertibleRadius c)) : DifferentiableAt ℂ (inverse N c) z :=
  (system_holo hN hθ (bigger h)).inverse (system_unit hc hN hθ h)

theorem solve (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (invertibleRadius c)) (p : Pair N) :
    system N c z (inverse N c z p) = p := by
  rw [inverse,← ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ (system_unit hc hN hθ h),
    ContinuousLinearMap.one_apply]

theorem inverse_bound_H2 (hc : 0 < c) (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π)
    (h : z ∈ ball (center θ) (invertibleRadius c)) (p : Pair N) :
    size θ (inverse N c z p) ≤ 2 * realCost c * ‖p‖ := by
  simpa only [solve hc hN hθ h] using complex_lower hc hN hθ h (inverse N c z p)

end KS.Strip
