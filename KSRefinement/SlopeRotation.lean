import KSRefinement.ClassicalAssignment

/-!
# Gauge invariance of the classical redistribution

The two stationary points transform by the same rotation, even when
their small-field radii are different. Differentiating the equality
of one planted density transports its first variation.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Decay Smooth Filter Topology Finset
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A B : Interaction S} {k m N T : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {g : Frame} (Q : ShellChart A k)

theorem FrameComparison.slope {G : ShellChart B k} (h : G.FrameComparison m U W g)
    (hB : B.Regular) (hb : G.R.Adequate) (v : Source N T k → ℝ)
    (z : Point (N*2^k) (T*2^k)) :
    G.siteSlope m W ((sourceSpin N T k g).op v) z = G.siteSlope m U v z := by
  let L := (sourceSpin N T k g).op
  have he : G.siteEnergy m U z =ᶠ[𝓝 (G.center m U)] G.siteEnergy m W z ∘ L := by
    filter_upwards [h.nearby] with x hx
    simp only [Function.comp_apply,L,siteEnergy,h.field hx,scaledRoot,h.color.gauge]
  have hd : DifferentiableAt ℝ (G.siteEnergy m W z) (L (G.center m U)) := by
    rw [show L (G.center m U) = G.center m W from h.center_eq.symm]
    exact G.site_diff hB hb h.right m z
  rw [siteSlope,siteSlope,h.center_eq,he.fderiv_eq,
    fderiv_comp _ hd L.differentiableAt,ContinuousLinearMap.fderiv]
  rfl

variable (G : ShellChart B k)

theorem compensation_gauge (hB : B.Regular) (hb : G.R.Adequate)
    (h : Q.FrameComparison m U W g) (h' : G.FrameComparison m U W g) (z : Point N T) :
    Q.compensation G m U z = Q.compensation G m W z := by
  have he : Q.centerGap G m W = (sourceSpin N T k g).op (Q.centerGap G m U) := by
    rw [centerGap,centerGap,h.center_eq,h'.center_eq,map_sub]
  simp only [compensation,he,collectAt,h'.slope hB hb]

theorem stationary_gauge (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
    ∀ U : SpaceTime N T, Axial.Regular s (lift U) →
    ∀ W : SpaceTime N T, ∀ g : Frame, Period N T g → lift W = Axial.gauge g (lift U) →
    ∀ z d, Q.stationaryAssignment.outputRoot m U z d =
      Q.stationaryAssignment.outputRoot m W z d := by
  obtain ⟨s,hs,h⟩ := Q.output_gauge hA ha
  obtain ⟨a,ha',h₁⟩ := Q.frame_radius
  obtain ⟨b,hb',h₂⟩ := (reference S k).frame_radius
  refine ⟨min s (min a b),lt_min hs (lt_min ha' hb'),?_⟩
  intro N T _ _ m hc U hu W g hp he z d
  have hf := h₁ N T m hc U W g (hu.weaken ((min_le_right ..).trans (min_le_left ..))) hp he
  have hg := h₂ N T m (Schedule.quadratic_invariant hc) U W g
    (hu.weaken ((min_le_right ..).trans (min_le_right ..))) hp he
  simp only [stationaryAssignment,compensated,h N T m hc U (hu.weaken (min_le_left ..)) W g hp he z d,
    Q.compensation_gauge (reference S k) S.quadratic_regular (reference_adequate S k) hf hg]

end KS.Tile.ShellChart
