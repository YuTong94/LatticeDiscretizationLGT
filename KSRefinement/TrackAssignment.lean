import KSRefinement.TrackSlabJets
import KSRefinement.TrackTrace

/-!
# Microscopic Taylor segments on the actual cutoff grids

The common cover argument applies directly to the signed microscopic
densities. At a fixed aspect the densities do not depend on the ratio
index. Their gauge invariance is unconditional on the regular set.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real Filter Topology Set Finset Function Grid Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T M P : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {U W : SpaceTime N T} {V : SpaceTime M P}
  {z : Point N T} {y : Point M P}
  {c r s t A B C D R η : ℝ} {l n : ℕ}
open Tile Tile.ShellChart Decay
open Axial (LogField edgeL edgeL_le angles_small)
open Block Trial
variable {S : Schedule} {v : Jets} {p : PhysicalParameters N}

def slabAssignment (S : Schedule) (c : ℝ) : Assignment S where
  outputRoot _ U z l := slabRoot c U z l
  admissible _ := True

theorem slab_control (S : Schedule) (hc : |c| < radius) :
    Nonempty (CoverControl (slabAssignment S c)) := by
  obtain ⟨a,h⟩ := slab_decay hc
  refine ⟨⟨slabRadius,slabRadius_pos,a,?_,?_⟩⟩
  · intro N T M P _ _ _ _ _
    exact h N T M P
  intro N T _ _ _ _ U hu V g hg hw
  exact slab_gauge hc hu hg hw

theorem slab_periodic (S : Schedule) (hc : |c| < radius) (n : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      PeriodicBounds (slabAssignment S c) n s u := by
  obtain ⟨s,hs,C,hc',h⟩ := slab_derivatives hc n
  exact ⟨s,hs,_,Subexponential.const hc',fun _ => h⟩

theorem slab_background (S : Schedule) (hc : |c| < radius) :
    ∃ s C, BackgroundBounds (slabAssignment S c) s C := by
  obtain ⟨H⟩ := slab_control S hc
  obtain ⟨_,hs,_,hu,h⟩ := slab_periodic S hc 14
  exact H.background_bounds hs hu h

theorem slab_identified (hc : 0 < p.aspect T) (hs : p.aspect T < radius)
    (hi : (slabAssignment S (p.aspect T)).Identifies 0 v) :
    WKB.Identified p T S.μ v (mesh N) := by
  have ht : |p.aspect T| < radius := by rwa [abs_of_pos hc]
  obtain ⟨H⟩ := slab_control S ht
  obtain ⟨s,C,h⟩ := slab_background S ht
  let Y := slabAssignment S (p.aspect T)
  have hr := mul_pos p.coupling_pos p.length_pos
  intro b hb
  obtain ⟨n,hn⟩ := H.physical_ray N hr hb h.pos
  refine ⟨max H.cost.size (C * (max 1 (H.linkConstant (p.G*p.L) b))^13),
    H.cost.nonneg.trans (le_max_left ..),?_⟩
  filter_upwards [eventually_ge_atTop n,(chordScale_zero N b).eventually
    (ge_mem_nhds slabRadius_pos)] with j hj hδ
  refine ⟨fun _ l => Y.coverRoot 0 l 0,fun U hu => ⟨Y.outputRoot 0 U,?_,?_⟩⟩
  · intro l _
    exact slab_balance ((Cube.belongs (chordScale_pos N j hb) (chordScale_sq N j hb).le
      hu).weaken hδ) hc hs l
  intro z l hl
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hn j hj T 0 trivial U hu z l hl
  exact h.segment H hr hb le_rfl trivial hi hl (localCoupling_pos hr N j) _ _
    (logBox_pos H.factor_pos _).le h₁ h₂ h₃ (h₄.trans (min_le_left ..)) h₅

end KS.Microscopic.Path
