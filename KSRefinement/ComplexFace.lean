import KSRefinement.ComplexGram
import KSRefinement.ComplexOscillator

/-!
# Holomorphic face weights with common radius

All estimates apply on the same ball around an arbitrary point of
the closed real Brillouin zone.
-/

noncomputable section
namespace KS.Strip
open Fiber Finset Metric Real

variable {N : ℕ} {θ : Momentum} {z : Point} {c : ℝ}

def radius (c : ℝ) := min gramRadius (seriesRadius c)
def weightCost (c : ℝ) := 1 + 1/c + 20*c*seriesCost c

def magnetic (c : ℝ) (z : Point) (m : Alias N) :=
  2*(c:ℂ) * (oscill c 2 z m - temporal z m * oscill c 3 z m) * (oscill c 1 z m)⁻¹

def weight (c : ℝ) (z : Point) (e : FaceIndex N) :=
  if e.2.1 = 0 ∨ e.2.2 = 0 then 1/(c:ℂ) else magnetic c z e.1

theorem radius_pos (c : ℝ) : 0 < radius c := lt_min gramRadius_pos (seriesRadius_pos c)

theorem radius_one (h : z ∈ ball (center θ) (radius c)) : z ∈ ball (center θ) 1 :=
  Disk.enlarge (ball_subset_ball (min_le_left gramRadius (seriesRadius c)) h)

theorem radius_gram (h : z ∈ ball (center θ) (radius c)) :
    z ∈ ball (center θ) gramRadius := ball_subset_ball (min_le_left _ _) h

theorem radius_series (h : z ∈ ball (center θ) (radius c)) :
    z ∈ ball (center θ) (seriesRadius c) := ball_subset_ball (min_le_right _ _) h

theorem weightCost_pos (hc : 0 < c) : 0 < weightCost c := by
  have := seriesCost_pos c
  unfold weightCost
  positivity

theorem weight_real (c : ℝ) (θ : Momentum) (e : FaceIndex N) :
    weight c (center θ) e = (Slab.faceWeight c θ e:ℂ) := by
  unfold weight Slab.faceWeight
  split <;> simp [magnetic,Slab.magnetic,div_eq_mul_inv]

theorem weight_holo (hN : 0 < N) (h : z ∈ ball (center θ) (radius c)) (e : FaceIndex N) :
    DifferentiableAt ℂ (fun u => weight c u e) z := by
  have hd := denominator hN (radius_series h) e.1
  have hn : oscill c 1 z e.1 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hd)
  unfold weight
  split_ifs
  · exact differentiableAt_const _
  exact ((differentiableAt_const _).mul ((oscill_holo c 2 e.1 z).sub
    ((temporal_holo e.1 z).mul (oscill_holo c 3 e.1 z)))).mul ((oscill_holo c 1 e.1 z).inv hn)

theorem magnetic_bound (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (radius c))
    (m : Alias N) : ‖magnetic c z m‖ ≤ 20*c*seriesCost c := by
  have hu := radius_one h
  have hx := seriesCost_pos c
  have hv : ‖(oscill c 1 z m)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (denominator hN (radius_series h) m)).trans_eq (by norm_num)
  have hh : ‖oscill c 2 z m - temporal z m * oscill c 3 z m‖ ≤ seriesCost c + 4 * seriesCost c := by
    refine (norm_sub_le _ _).trans (add_le_add (oscill_bound hN hu _ (by decide) _) ?_)
    rw [norm_mul]
    exact mul_le_mul (temporal_bound hN hu _) (oscill_bound hN hu _ (by decide) _)
      (norm_nonneg _) (by norm_num)
  rw [magnetic,norm_mul,norm_mul,norm_mul,RCLike.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg hc.le]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) hv (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem weight_bound (hc : 0 < c) (hN : 0 < N) (h : z ∈ ball (center θ) (radius c))
    (e : FaceIndex N) : ‖weight c z e‖ ≤ weightCost c := by
  have hx := seriesCost_pos c
  unfold weight weightCost
  split
  · rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hc.le]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  exact (magnetic_bound hc hN h _).trans (le_add_of_nonneg_left (by positivity))

end KS.Strip
