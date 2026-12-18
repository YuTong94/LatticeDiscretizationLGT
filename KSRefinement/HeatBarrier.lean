import KSRefinement.SpatialSemigroup
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Integrating the two consistency bounds in the mesh comparison

A single smooth upper bound handles both the initial layer and the
late-time fourth-difference estimate, including mesh time zero.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Set
variable {b C : ℝ}

def barrier (N : ℕ) (b C u : ℝ) :=
  8*C*b * (length N u / (b + length N u))

def slope (N : ℕ) (b C u : ℝ) :=
  4*C*b^2 / (length N u * (b + length N u)^2)

theorem barrier_deriv (N : ℕ) [NeZero N] (hb : 0 < b) (C : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (barrier N b C) (slope N b C u) u := by
  have hm := mesh_pos N
  have h : HasDerivAt (length N) (1/(2*length N u)) u :=
    ((hasDerivAt_id' u).add_const (mesh N ^ 2)).sqrt (by dsimp; positivity)
  have hl := length_pos N hu
  convert! (h.div (h.const_add b) (by positivity)).const_mul (8*C*b) using 1
  unfold slope
  field_simp
  ring

theorem slope_controls {X : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hx : 0 ≤ X)
    (h₁ : length N u * X ≤ C) (h₂ : length N u ^ 3 * X ≤ C*b^2) :
    X ≤ slope N b C u := by
  have hL := length_pos N hu
  have hq : (b+length N u)^2 ≤ 2*(b^2 + length N u^2) := by
    nlinarith [sq_nonneg (b-length N u)]
  rw [slope,le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hq (mul_nonneg hx hL.le)
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (sq_nonneg b),h₂]

theorem compare_path {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → E} (hb : 0 < b) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hd : ∀ u ∈ Icc 0 t, HasDerivAt F (G u) u)
    (h₁ : ∀ u ∈ Icc 0 t, length N u * ‖G u‖ ≤ C)
    (h₂ : ∀ u ∈ Icc 0 t, length N u ^ 3 * ‖G u‖ ≤ C*b^2) :
    ‖F t - F 0‖ ≤ 8*C*b := by
  have hF : ContinuousOn (fun u => F u - F 0) (Icc 0 t) :=
    fun u hu => ((hd u hu).sub_const _).continuousAt.continuousWithinAt
  have hB : ContinuousOn (barrier N b C) (Icc 0 t) :=
    fun u hu => (barrier_deriv N hb C hu.1).continuousAt.continuousWithinAt
  have ha : ‖F 0 - F 0‖ ≤ barrier N b C 0 := by
    have := length_pos N (show (0:ℝ) ≤ 0 from le_rfl)
    rw [sub_self,norm_zero,barrier]
    positivity
  have he := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f' := G) hF
    (fun u hu => ((hd u (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt)
    (B' := slope N b C) ha hB (fun u hu => (barrier_deriv N hb C hu.1).hasDerivWithinAt)
    (fun u hu => slope_controls hb hu.1 (norm_nonneg _) (h₁ _ (Ico_subset_Icc_self hu))
      (h₂ _ (Ico_subset_Icc_self hu))) (right_mem_Icc.mpr ht)
  have hp := length_pos N ht
  exact he.trans (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left hb.le)))

end KS.SpatialHeat
