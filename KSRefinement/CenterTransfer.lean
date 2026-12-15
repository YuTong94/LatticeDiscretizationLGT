import KSRefinement.MorseGradient

/-!
# Exponential agreement of the true constrained minimizers

A copied center has a small interior gradient, since its source center
is stationary. Both centers are small in sup norm at a common threshold.
The inverse Morse factors bound their difference without a volume loss.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Axial Decay Real Trial Block Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η L D : ℝ}
  (Q : ShellChart A k)

theorem small_centers :
    ∃ s : ℝ, 0 < s ∧ s ≤ Q.P.σ/2 ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
      ∀ U : SpaceTime N T, Axial.Regular s (lift U) → ‖Q.center m U‖ < Q.domainRadius/2 := by
  obtain ⟨r,hr,h⟩ := small_multiple Q.d.L (half_pos Q.domainRadius_pos)
  let s := min r (min Q.d.c (Q.P.σ/2))
  have hs : 0 < s := lt_min hr (lt_min Q.d.tolerance (half_pos Q.P.small))
  refine ⟨s,hs,(min_le_right ..).trans (min_le_right ..),?_⟩
  intro N T _ _ m U hu
  have hm := Q.center_valid m hs.le ((min_le_right ..).trans (min_le_left ..)) hu
  exact hm.1.minimum.size.trans_lt (h s hs.le (min_le_left ..))

theorem copied_center (hη : 0 ≤ η) (ht : η ≤ Q.d.ρ) (hd : 0 ≤ D)
    (hg : Q.GradientComparison η 0 D) (hu : Q.near U) (hv : Q.near W)
    (hz : Box.Fits N T R) (hy : Box.Fits M P R) (he : Agrees z y R (lift U) (lift W))
    (hx : ‖Q.center m U‖ < Q.domainRadius/2)
    (hw : ‖Q.center m W‖ < Q.domainRadius/2) :
    InteriorError (finePos N T k) (Flat.position z) R η (Q.d.inverse*(2*Q.d.inverse*D))
      (Q.center m U - (fineMap k z y hz hy).mat *ᵥ Q.center m W) := by
  let F := fineMap k z y hz hy
  let w := F.mat *ᵥ Q.center m W
  have hi : Q.Inside m U w := by
    apply lt_of_le_of_lt (norm_sub_le w _)
    have h : ‖w‖ < Q.domainRadius/2 := (F.mul_norm _).trans_lt hw
    linarith
  have h₁ := hg N T M P m U W hu hv z y R hz hy he w _ hi (Q.center_inside m W)
    (by intro i; simp [w,F])
  rw [(Q.center_control hv m).1.minimum.stationary,Matrix.mulVec_zero,sub_zero] at h₁
  have h₂ := Q.displacement_from_gradient hu hi hη ht hd h₁
  intro i
  rw [Pi.sub_apply,abs_sub_comm]
  exact h₂ i

def CenterComparison (s η C : ℝ) :=
  ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P], ∀ m : ℕ,
    ∀ (U : SpaceTime N T) (W : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift W) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Box.Fits N T R) (hy : Box.Fits M P R),
    Agrees z y R (lift U) (lift W) →
    InteriorError (finePos N T k) (Flat.position z) R η C
      (Q.center m U - (fineMap k z y hz hy).mat *ᵥ Q.center m W)

theorem center_transfer (hA : A.Regular) (H : HardControl Q.R) :
    ∃ s η C : ℝ, 0 < s ∧ s ≤ Q.P.σ/2 ∧ 0 < η ∧ η ≤ H.rate ∧
      η ≤ S.μ/12 ∧ η ≤ Q.d.ρ ∧ 0 ≤ C ∧ Q.CenterComparison s η C := by
  obtain ⟨s,hs,ht,h⟩ := Q.small_centers
  let η := min H.rate (min (S.μ/12) Q.d.ρ)
  have he : 0 < η := lt_min H.pos (lt_min (by have := S.positive; positivity) Q.d.decay)
  have hμ : η ≤ S.μ/12 := (min_le_right ..).trans (min_le_left ..)
  have hr : η ≤ Q.d.ρ := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨D,hd,hg⟩ := Q.gradient_transfer hA H he.le (min_le_left ..) hμ (le_refl 0)
  have := Q.d.inverse_pos
  refine ⟨s,η,Q.d.inverse*(2*Q.d.inverse*D),hs,ht,he,min_le_left ..,hμ,hr,by positivity,?_⟩
  intro N T M P _ _ _ _ m U W hu hv z y R hz hy ha
  exact Q.copied_center he.le hr hd hg (hu.weaken ht) (hv.weaken ht) hz hy ha
    (h N T m U hu) (h M P m W hv)

end KS.Tile.ShellChart
