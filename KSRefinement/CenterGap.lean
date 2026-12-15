import KSRefinement.SlopeRotation

/-!
# Comparing the segments between two stationary points

A single positive curvature threshold puts the segments from the
reference center to the physical center inside the reference chart.
The exponential interior estimate holds along the full segments.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Set Real Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T M P : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U : SpaceTime N T} {W : SpaceTime M P} {z : Point N T} {y : Point M P}
  {R η C D L : ℝ} (Q : ShellChart A k) (G : ShellChart B k)

theorem center_small {a : ℝ} (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      ∀ U : SpaceTime N T, Axial.Regular s (lift U) → ‖Q.center m U‖ < a := by
  obtain ⟨r,hr,h⟩ := small_multiple Q.d.L ha
  have hp := lt_min hr Q.d.tolerance
  refine ⟨_,hp,?_⟩
  intro N T _ _ m U hu
  exact (Q.center_valid m hp.le (min_le_right ..) hu).1.minimum.size.trans_lt
    (h _ hp.le (min_le_left ..))

theorem gap_small :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      ∀ U : SpaceTime N T, Axial.Regular s (lift U) →
      ‖Q.centerGap G m U‖ < min 1 G.domainRadius := by
  have hp := half_pos (lt_min zero_lt_one G.domainRadius_pos)
  obtain ⟨s,hs,h⟩ := Q.center_small hp
  obtain ⟨t,ht,j⟩ := G.center_small hp
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro N T _ _ m U hu
  exact (norm_sub_le _ _).trans_lt ((add_lt_add
    (h N T m U (hu.weaken (min_le_left ..))) (j N T m U (hu.weaken (min_le_right ..)))).trans_eq
    (add_halves _))

theorem gap_segment (hz : Box.Fits N T R) (hy : Box.Fits M P R)
    (hx : InteriorError (finePos N T k) (Flat.position z) R η C
      (Q.center m U - (fineMap k z y hz hy).mat *ᵥ Q.center m W))
    (hw : InteriorError (finePos N T k) (Flat.position z) R η D
      (G.center m U - (fineMap k z y hz hy).mat *ᵥ G.center m W)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    InteriorError (finePos N T k) (Flat.position z) R η (D+(C+D))
      ((G.center m U + t • Q.centerGap G m U) -
        (fineMap k z y hz hy).mat *ᵥ (G.center m W + t • Q.centerGap G m W)) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,add_sub_add_comm,← smul_sub,centerGap,centerGap,
    Matrix.mulVec_sub,sub_sub_sub_comm (Q.center m U)]
  exact hw.add ((hx.sub hw).scale (by rw [abs_of_nonneg ht.1]; exact ht.2))

end KS.Tile.ShellChart
