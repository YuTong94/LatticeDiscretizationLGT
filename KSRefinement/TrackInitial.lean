import KSRefinement.TrackAssignment

/-!
# Extraction of a microscopic Taylor array

The exponential weight may be reduced after the decay estimate.
The rooted finite-volume functions do not use that weight. The
quadratic identification therefore reduces to one calculation on a
periodic probe. Every other retained coefficient is extracted directly.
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

structure SlabJets (S : Schedule) (c : ℝ) (v : Jets) : Prop where
  identifies : (slabAssignment S c).Identifies 0 v
  canonical : ∀ d, Axial.Canonical (v d)
  invariant : ColorInvariant S.μ v

theorem extract_slab (S : Schedule) (hc : |c| < radius) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ, ∃ v, SlabJets (S.withWeight hp hl) c v := by
  obtain ⟨H⟩ := slab_control S hc
  obtain ⟨_,hs,_,hu,h⟩ := slab_periodic S hc 14
  obtain ⟨a,ha⟩ := H.taylor_decay hs hu h
  let μ := min S.μ (a.rate/2)
  have hp : 0 < μ := lt_min S.positive (half_pos a.pos)
  have hl : μ ≤ S.μ := min_le_left ..
  have hm : μ < a.rate := (min_le_right ..).trans_lt (half_lt_self a.pos)
  have he := ha.represents hm hp 0
  refine ⟨μ,hp,hl,ha.extract hm 0,?_,ha.canonical hm 0,H.represents_color hs hu h trivial he⟩
  exact he

theorem microscopic_identification (p : PhysicalParameters N) (S : Schedule)
    (ht : p.aspect T < radius) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ, ∃ v, SlabJets (S.withWeight hp hl) (p.aspect T) v ∧
      WKB.Identified p T μ v (mesh N) := by
  obtain ⟨μ,hp,hl,v,h⟩ := extract_slab S (by rwa [abs_of_pos (p.aspect_pos T)] :
    |p.aspect T| < radius)
  exact ⟨μ,hp,hl,v,h,slab_identified (p.aspect_pos T) ht h.identifies⟩

def quadrature (c : ℝ) (i : ℕ) (x : LogField) :=
  (Nat.factorial 2:ℝ)⁻¹ *
    iteratedFDeriv ℝ 2 (fun y => slabRoot c (cubeInput i y) 0 0) 0 (fun _ => x)

def QuadraticTest (c : ℝ) : Prop :=
  ∀ i x, Axial.LocalField x →
    quadrature c i x =
      ∑ a, SlabTime.assigned 1 c 0 (Flat.channel (periodicProbe i x) a)

theorem SlabJets.initial (h : SlabJets S S.c v) (hc : |S.c| < radius)
    (hq : QuadraticTest S.c) : InitialJets S v := by
  obtain ⟨H⟩ := slab_control S hc
  obtain ⟨_,hs,_,hu,hb⟩ := slab_periodic S hc 14
  refine ⟨?_,h.canonical,h.invariant⟩
  refine (h.canonical Trial.principal).ext (S.canonical_quadratic 0) S.positive ?_
  intro x hx
  have he := (H.periodic_iff hs hu hb).mpr h.identifies Trial.principal x hx
  change Tendsto (fun i => quadrature S.c i x) atTop _ at he
  refine tendsto_nhds_unique he ((probe_limit S.positive (S.quadratic 0) x).congr' ?_)
  filter_upwards with i
  rw [hq i x hx,quadratic_probe S 0 i hx.1,pow_zero]

end KS.Microscopic.Path
