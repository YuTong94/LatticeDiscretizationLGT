import KSRefinement.SiteJacobian
import KSRefinement.LoopRotation

/-!
# Gauge invariance at each output root

For a fixed regular chart one curvature threshold suffices at every
period and incoming ratio. Color symmetry is required for the incoming
interaction. The periodic gauge transformation itself is arbitrary.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h
local notation "Φ" => sourceSpin N T k g

theorem fluctuations {C D : ℝ} (hu : Q.bounded m U C) (hw : Q.bounded m W D)
    (z : Point N T) (d : ℕ) :
    Q.fluctuation m U d z = Q.fluctuation m W d z := by
  rw [fluctuation,fluctuation]
  split
  · exact h.site_jacobian z
  exact Shell.loopSource_rotate (R := Φ) hu hw (fun j _ => h.potentials j) z
    (Rotation.color_preserves (fineFrame N T k g) (fun i =>
      if pairRoot N T k (i,0) = z then 1 else 0)) d

theorem output {C D : ℝ} (hu : Q.bounded m U C) (hw : Q.bounded m W D)
    (z : Point N T) (d : ℕ) :
    Q.outputRoot m U z d = Q.outputRoot m W z d := by
  cases d with
  | zero => rw [outputRoot,outputRoot,h.classical]
  | succ n => rw [outputRoot,outputRoot,h.inherited,h.fluctuations hu hw]

end FrameComparison

theorem output_gauge (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m,
    ColorInvariant S.μ (A.atRatio m) → ∀ U : SpaceTime N T, Axial.Regular s (lift U) →
    ∀ W : SpaceTime N T, ∀ g : Frame, Period N T g → lift W = Axial.gauge g (lift U) →
    ∀ z d, Q.outputRoot m U z d = Q.outputRoot m W z d := by
  obtain ⟨s,hs,h⟩ := Q.frame_radius
  obtain ⟨t,D,ht,_,H⟩ := Q.uniform_perturbation hA ha
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro N T _ _ m hc U hu W g hg hw
  have he := h N T m hc U W g (hu.weaken (min_le_left ..)) hg hw
  have hW : Axial.Regular t (lift W) := hw.symm ▸ (hu.gauge g).weaken (min_le_right ..)
  exact he.output (H N T m U (hu.weaken (min_le_right ..))) (H N T m W hW)

theorem gauge_locality (Q : ShellChart A k) (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s : ℝ, 0 < s ∧ ∃ a : KernelCost, ∀ N T M P, ∀ [NeZero N] [NeZero T]
      [NeZero M] [NeZero P], ∀ m, ColorInvariant S.μ (A.atRatio m) →
    ∀ (U : SpaceTime N T) (V : SpaceTime M P),
    Axial.Regular s (lift U) → Axial.Regular s (lift V) →
    ∀ (z : Point N T) (y : Point M P) (R : ℝ), 0 ≤ R → Box.Fits N T R → Box.Fits M P R →
    ∀ g : Frame, Period N T g → Box.Agrees z y R (Axial.gauge g (lift U)) (lift V) →
    ∀ l ∈ Finset.range 6,
      |Q.outputRoot m U z l - Q.outputRoot m V y l| ≤ a.size * Real.exp (-a.rate*R) := by
  obtain ⟨s,hs,hg⟩ := Q.output_gauge hA ha
  obtain ⟨t,ht,a,h⟩ := Q.output_locality hA ha
  refine ⟨min s t,lt_min hs ht,a,?_⟩
  intro N T M P _ _ _ _ m hc U V hu hv z y R hr hz hy g hp he l hl
  let W := spacetimeGauge (Grid.restrict N T g) U
  have hw : lift W = Axial.gauge g (lift U) := by
    unfold W
    rw [lift_gauge,extend_restrict hp]
  rw [hg N T m hc U (hu.weaken (min_le_left ..)) W g hp hw]
  apply h N T M P m W V _ (hv.weaken (min_le_right ..)) z y R hr hz hy _ l hl
  · rw [hw]
    exact (hu.gauge g).weaken (min_le_right ..)
  rwa [hw]

end KS.Tile.ShellChart
