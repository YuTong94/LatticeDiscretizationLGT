import KSRefinement.CompensationTransfer

/-!
# Uniform cover control for the compensated assignment

This choice of sites satisfies the geometric hypotheses of the
Taylor segment construction, independently of any identification
of its derivatives with the next-scale tensors.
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

theorem stationary_control (hA : A.Regular) (ha : Q.R.Adequate) :
    Nonempty (CoverControl Q.stationaryAssignment) := by
  obtain ⟨s,hs,a,h⟩ := Q.output_locality hA ha
  obtain ⟨t,ht,b,h'⟩ := Q.compensation_locality (reference S k) hA ha
    S.quadratic_regular (reference_adequate S k)
  obtain ⟨u,hu,hg⟩ := Q.stationary_gauge hA ha
  refine ⟨⟨min u (min s t),lt_min hu (lt_min hs ht),a.add b,?_,?_⟩⟩
  · intro N T M P _ _ _ _ m U W hU hW z y R hr hz hy he l hl
    have h₁ := h N T M P m U W (hU.weaken ((min_le_right ..).trans (min_le_left ..)))
      (hW.weaken ((min_le_right ..).trans (min_le_left ..))) z y R hr hz hy he l hl
    have h₂ := h' N T M P m U W (hU.weaken ((min_le_right ..).trans (min_le_right ..)))
      (hW.weaken ((min_le_right ..).trans (min_le_right ..))) z y R hr hz hy he
    simp only [stationaryAssignment,compensated,sub_sub_sub_comm (Q.outputRoot m U z l)]
    refine (abs_sub _ _).trans ((add_le_add h₁ (show _ ≤ b.size * exp (-b.rate*R) from ?_)).trans ?_)
    · split
      · exact h₂
      rw [sub_zero,abs_zero]
      exact mul_nonneg b.nonneg (exp_pos _).le
    simpa only [KernelCost.weight,Real.dist_eq,sub_zero,abs_of_nonneg hr] using
      a.weight_add b R 0
  intro N T _ _ m hc U hU
  exact hg N T m hc U (hU.weaken (min_le_left ..))

def StationaryTensors : Prop :=
  ∃ s C, BackgroundBounds Q.stationaryAssignment s C ∧
    ∀ m, m = 0 ∨ k = S.k → Q.stationaryAssignment.Identifies m (A.atRatio (m+k))

theorem matches_of_stationary (hA : A.Regular) (ha : Q.R.Adequate)
    (h : Q.StationaryTensors) : Q.Matches := by
  obtain ⟨s,C,hb,hi⟩ := h
  exact ⟨_,s,C,⟨Q.stationary_balance⟩,Q.stationary_control hA ha,hb,hi⟩

end KS.Tile.ShellChart
