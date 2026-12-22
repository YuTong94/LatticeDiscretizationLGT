import KSRefinement.MorseLogTransfer
import KSRefinement.ClassicalTransfer
import KSRefinement.HaarSensitivity

/-!
# The reconstructed free variables and their two local densities

An interior error for two trimmed inverse images controls the
discrepancy in the physical coordinates. The two log factors below
come from the Haar density on one free bond and the derivative of
the hard coordinate correction.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box Cube Metric
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L C D : ℝ}
  {v : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

theorem input_shift (m : ℕ) (U : SpaceTime N T) (v : Source N T k → ℝ) :
    Q.input m U v = Q.center m U + Q.shiftInput m U v := rfl

theorem input_transfer (B : Q.ComparisonScale) (he : 0 ≤ η) (ht : η ≤ B.rate)
    (hu : Axial.Regular B.radius (lift U)) (hw : Axial.Regular B.radius (lift W))
    {hz : Box.Fits N T R} {hy : Box.Fits M P R} (h : Agrees z y R (lift U) (lift W))
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (Q.shiftInput m U v - (fineMap k z y hz hy).mat *ᵥ Q.shiftInput m W w)) :
    InteriorError (finePos N T k) (Flat.position z) R η (B.size+L)
      (Q.input m U v - (fineMap k z y hz hy).mat *ᵥ Q.input m W w) := by
  have hx := (B.center N T M P m U W hu hw z y R hz hy h).weaken he ht le_rfl le_rfl
  rw [input_shift,input_shift,Matrix.mulVec_add,add_sub_add_comm]
  exact hx.add hi

theorem haar_transfer :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P), Q.near U → Q.near W →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    ∀ (v : Source N T k → ℝ) (w : Source M P k → ℝ) (η L : ℝ), 0 ≤ L →
    InteriorError (finePos N T k) (Flat.position z) R η L
      (Q.free m U v - (fineMap k z y hz hy).mat *ᵥ Q.free m W w) →
    ∀ i, dist (Flat.position z) (finePos N T k (i,0)) ≤ R →
    |logHaar Q.R.d (pickColor i (Q.free m U v)) -
     logHaar Q.R.d (pickColor (copyFree k z y i) (Q.free m W w))| ≤
      C * L * exp (-η*(R-dist (Flat.position z) (finePos N T k (i,0)))) := by
  have ha : Q.P.cap < Q.R.d := Q.P.cap_inside.trans_le (min_le_left ..)
  obtain ⟨C,hc,h⟩ := Q.R.valid.size.box.log_derivative ha
  refine ⟨C,hc,?_⟩
  intro N T M P _ _ _ _ m U W hu hw z y R hz hy v w η L hl he i hi
  rw [← Real.norm_eq_abs,mul_assoc]
  refine le_trans ((convex_closedBall (0:Color) Q.P.cap).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := logHaar Q.R.d) ?_ (fun x hx => h x (mem_closedBall_zero_iff.mp hx))
    (mem_closedBall_zero_iff.mpr ((pick_le (copyFree k z y i) _).trans (Q.cap_bound hw m w)))
    (mem_closedBall_zero_iff.mpr ((pick_le i _).trans (Q.cap_bound hu m v)))) ?_
  · intro x hx
    exact (Q.R.valid.size.box.log_smooth ((mem_closedBall_zero_iff.mp hx).trans_lt ha) 1
      ).differentiableAt (by simp)
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) hc
  intro j
  have hj : dist (Flat.position z) (finePos N T k (i,j)) ≤ R := hi
  have h₁ := he.error (i,j)
  rw [Pi.sub_apply,BoxMap.mulVec_apply,ite_eq_left hj,clearance,max_eq_right (sub_nonneg.mpr hj)] at h₁
  rw [Real.norm_eq_abs]
  exact h₁

theorem correction_transfer (H : HardControl Q.R)
    (hu : Q.near U) (hw : Q.near W) (hη : 0 ≤ η) (ht : η ≤ H.rate) (hl : 0 ≤ L)
    {hz : Box.Fits N T R} {hy : Box.Fits M P R} (h : Agrees z y R (lift U) (lift W))
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (Q.free m U v - (fineMap k z y hz hy).mat *ᵥ Q.free m W w))
    (i : Source N T k) (hj : dist (Flat.position z) (finePos N T k i) ≤ R) :
    |correctionEntry k (readB U) (Q.free m U v) i -
      correctionEntry k (readB W) (Q.free m W w) (copyAxis k z y i)| ≤
      2*H.normalCost η L*2 * exp (-η*(R-dist (Flat.position z) (finePos N T k i))) := by
  let F := fineMap k z y hz hy
  have ha := Q.P.cap_inside.le.trans (min_le_left ..)
  have hh := H.logarithm (Q.box_fields hu hw h) ((Q.cap_bound hu m v).trans ha)
    ((Q.cap_bound hw m w).trans ha) hη ht hl hi
  simp only [correctionEntry,readB,coarseField,(Torus.chart _ _).pack_read]
  exact F.transfer_entry F hh hj hj

end KS.Tile.ShellChart
