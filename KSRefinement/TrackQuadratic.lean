import KSRefinement.TrackInitial
import KSRefinement.TrackEndpoints
import KSRefinement.TrackLinearPower

/-!
# Identification of the physical initial Taylor array

The Maxwell calculation gives the value on every cubic probe.
Convergence in the bounded field space and canonical uniqueness then
give exact equality of the principal coefficient arrays.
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

theorem quadratic_test (hc : SlabTime.Short c) (hs : |c| < radius) : QuadraticTest c := by
  intro i x _
  obtain ⟨r,hr,_,_,hb⟩ := slab_derivatives hs 2
  have hd := (hb 0 (by decide) i 0 (by simpa using hr)).smooth
  exact (leading_ray hd x (probe_limit_energy hc hs i x)).trans (wave_value hc x i)

theorem initial_data (p : PhysicalParameters N) (S : Schedule) (hc : S.c = p.aspect T)
    (ht : p.aspect T < radius) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ, ∃ v, InitialJets (S.withWeight hp hl) v ∧
      WKB.Identified p T μ v (mesh N) := by
  obtain ⟨μ,hp,hl,v,h,hv⟩ := microscopic_identification p S ht
  have hs : |S.c| < radius := by rw [hc,abs_of_pos (p.aspect_pos T)]; exact ht
  rw [← hc] at h
  exact ⟨μ,hp,hl,v,h.initial hs (quadratic_test S.short hs),hv⟩

theorem initial_orbit (p : PhysicalParameters N) (S : Schedule) (hc : S.c = p.aspect T)
    (ht : p.aspect T < aspectLimit) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ, ∃ v, InitialJets (S.withWeight hp hl) v ∧
      Start p T μ v := by
  obtain ⟨μ,hp,hl,v,h,hv⟩ := initial_data p S hc (ht.trans_le (min_le_left ..))
  exact ⟨μ,hp,hl,v,h,start_identified (S := S.withWeight hp hl) ht.le hv⟩

end KS.Microscopic.Path
