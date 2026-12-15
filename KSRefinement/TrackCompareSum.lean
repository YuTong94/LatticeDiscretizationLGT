import KSRefinement.TrackSum

/-!
# Comparing extensive sums with local responses

Only the terms in the common ball are paired between the two tori.
Both outer sums are estimated on their own torus. This avoids a
spurious volume factor in the comparison.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}
variable {v : Quat}

def nearby (x : Vertex N) (R : ℝ) := univ.filter fun z => span x z ≤ R
def distant (x : Vertex N) (R : ℝ) := univ.filter fun z => ¬span x z ≤ R

theorem mem_nearby : z ∈ nearby x R ↔ span x z ≤ R := by simp [nearby]

theorem split_sites (f : Vertex N → ℝ) (x : Vertex N) (R : ℝ) :
    ∑ z, f z = ∑ z ∈ nearby x R, f z + ∑ z ∈ distant x R, f z :=
  (sum_filter_add_sum_filter_not _ _ _).symm

theorem Fits.sum (h : Fits N M R) (x : Vertex N) (y : Vertex M) (f : Vertex M → ℝ) :
    ∑ z ∈ nearby x R, f (align x y z) = ∑ w ∈ nearby y R, f w := by
  refine sum_bij' (fun z _ => align x y z) (fun w _ => align y x w)
    (fun z hz => mem_nearby.mpr ((align_le ..).trans (mem_nearby.mp hz)))
    (fun w hw => mem_nearby.mpr ((align_le ..).trans (mem_nearby.mp hw)))
    (fun z hz => h.reverse y (mem_nearby.mp hz))
    (fun w hw => h.symm.reverse x (mem_nearby.mp hw)) (fun _ _ => rfl)

theorem portion (hη : 0 < η) (hc : 0 ≤ C) {S : Finset (Vertex N)} {f : Vertex N → ℝ}
    (h : ∀ z ∈ S, |f z| ≤ C * exp (-η * span z x)) : |∑ z ∈ S, f z| ≤ C * growth η := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg hc (exp_pos _).le)).trans (growth_weighted hη hc x)

theorem outer_part (hη : 0 < η) (hc : 0 ≤ C) {f : Vertex N → ℝ}
    (h : ∀ z, |f z| ≤ C * exp (-η * span z x)) (R : ℝ) :
    |∑ z ∈ distant x (R/2), f z| ≤ C * growth (η/2) * exp (-(η/4)*R) := by
  rw [mul_right_comm C]
  apply portion (x := x) (half_pos hη) (by positivity)
  intro z hz
  have hs : R/2 < span z x := by
    rw [span_comm]
    exact lt_of_not_ge (mem_filter.mp hz).2
  refine (h z).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_lt_mul_of_pos_left hs hη])) hc

theorem inner_part (hη : 0 < η) (hc : 0 ≤ C) {f : Vertex N → ℝ}
    (h : ∀ z, span x z ≤ R/2 → |f z| ≤ C * exp (-η*(R/2))) :
    |∑ z ∈ nearby x (R/2), f z| ≤ C * growth (η/2) * exp (-(η/4)*R) := by
  rw [mul_right_comm C]
  apply portion (x := x) (half_pos hη) (by positivity)
  intro z hz
  have hs := mem_nearby.mp hz
  refine (h z hs).trans ?_
  rw [span_comm z x,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hs hη.le])) hc

theorem compare_sites (hη : 0 < η) (hc : 0 ≤ C) {f : Vertex N → ℝ} {g : Vertex M → ℝ}
    (hf : ∀ z, |f z| ≤ C * exp (-η * span z x))
    (hg : ∀ w, |g w| ≤ C * exp (-η * span w y)) (hm : Fits N M (R/2))
    (hi : ∀ z, span x z ≤ R/2 → |f z - g (align x y z)| ≤ C * exp (-η*(R/2))) :
    |∑ z, f z - ∑ w, g w| ≤ 3*(C * growth (η/2)) * exp (-(η/4)*R) := by
  rw [split_sites f x (R/2),split_sites g y (R/2),← hm.sum x y,add_sub_add_comm,← sum_sub_distrib]
  refine (abs_add_le ..).trans ((add_le_add (inner_part hη hc hi)
    ((abs_sub ..).trans (add_le_add (outer_part hη hc hf R) (outer_part hη hc hg R)))).trans_eq ?_)
  ring

end KS.Microscopic.Path
