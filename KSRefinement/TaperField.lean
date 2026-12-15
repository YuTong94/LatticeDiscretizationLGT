import KSRefinement.AngleFace

/-!
# Tapering a field inside a periodic patch

The cutoff is applied to the angles. Its change across an edge is
at most the reciprocal radius, which cancels the linear growth of
link angles in the local tree frame.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Grid Wilson
open scoped Classical

variable {N T : ℕ} {U : Links} {z : Center N T} {R d : ℝ}

def radialDistance (z : Center N T) (x : Site) :=
  dist (position (project N T x)) z

def taperWeight (z : Center N T) (R : ℝ) (x : Site) :=
  min 1 (max 0 (2 - radialDistance z x / R))

def taper (z : Center N T) (R : ℝ) (U : Links) : Links :=
  fun e => rotate (taperWeight z R e.1 • angle (U e))

def TreePatch (z : Center N T) (R d : ℝ) (U : Links) : Prop :=
  ∀ e : Edge, radialDistance z e.1 < 4*R → gap (U e) ≤ d

theorem radius_step [NeZero N] [NeZero T] (z : Center N T) (x : Site) (i : Fin 3) :
    |radialDistance z (step x i) - radialDistance z x| ≤ 1 :=
  (abs_dist_sub_le _ _ _).trans (distance_step N T x i)

theorem taper_weight (z : Center N T) (R : ℝ) (x : Site) :
    0 ≤ taperWeight z R x ∧ taperWeight z R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem taper_step [NeZero N] [NeZero T] (z : Center N T) (hR : 0 < R) (x : Site) (i : Fin 3) :
    |taperWeight z R (step x i) - taperWeight z R x| ≤ 1/R := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by rw [sub_self,abs_zero]; positivity) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self,abs_zero]; positivity) ?_)
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hR,abs_sub_comm]
  exact div_le_div_of_nonneg_right (radius_step z x i) hR.le

theorem taper_zero {x : Site} (hR : 0 < R) (h : 2*R ≤ radialDistance z x) :
    taperWeight z R x = 0 := by
  rw [taperWeight,max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hR).mpr h)),min_eq_right zero_le_one]

theorem taper_repeats (hu : Repeats N T U) (z : Center N T) (R : ℝ) :
    Repeats N T (taper z R U) := by
  intro x y h i
  simp only [taper,taperWeight,radialDistance,h,hu _ _ h]

theorem TreePatch.matching [NeZero N] [NeZero T] (h : TreePatch z R d U) (hR : 0 < R) (hd : d < Chart.width/4) :
    MatchAt z R U (taper z R U) := by
  intro e he
  have hh : radialDistance z e.1 < R := he
  have hw : taperWeight z R e.1 = 1 := by
    rw [taperWeight,min_eq_left]
    exact le_max_of_le_right (by linarith [(div_lt_one hR).mpr hh])
  rw [taper,hw,one_smul,rotate_angle ((h e (by linarith only [hh,hR])).trans_lt hd)]

theorem TreePatch.scaled (h : TreePatch z R d U) (hR : 0 < R) (hd : 0 ≤ d) (e : Edge) :
    ‖taperWeight z R e.1 • angle (U e)‖ ≤ coordCost*d := by
  by_cases he : radialDistance z e.1 < 4*R
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (taper_weight _ _ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (taper_weight _ _ _).2).trans
      ((angle_le _).trans (mul_le_mul_of_nonneg_left (h e he) coordCost_nonneg))
  rw [taper_zero hR (by linarith only [hR,he] : 2*R ≤ radialDistance z e.1),zero_smul,norm_zero]
  exact mul_nonneg coordCost_nonneg hd

theorem TreePatch.chord (h : TreePatch z R d U) (hR : 0 < R) (hd : 0 ≤ d) (e : Edge) :
    gap (taper z R U e) ≤ 3*(coordCost*d) :=
  (rotate_gap _).trans (mul_le_mul_of_nonneg_left (h.scaled hR hd e) (by norm_num))

theorem TreePatch.angle (h : TreePatch z R d U) (hR : 0 < R) (hd : 0 ≤ d)
    (hc : coordCost*d < logRadius) (e : Edge) (l : Fin 3) :
    Cube.angle (taper z R U e) l = taperWeight z R e.1 * Cube.angle (U e) l :=
  congrFun (angle_rotate.choose_spec.2 _ ((h.scaled hR hd e).trans_lt hc)) l

end KS.Flat
