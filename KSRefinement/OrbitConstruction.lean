import KSRefinement.OrbitInduction

/-!
# Conditional construction from the physical response and the seed

The two local laws are explicit hypotheses. The construction derives
regularity, color invariance, all periodic identities and preservation
of the input densities at ratio zero.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

variable {hA : A.Regular}

structure MatchedOrbit (hA : A.Regular) : Prop where
  canonical : ∀ m d, Canonical (A.atRatio m d)
  invariant : ∀ m, ColorInvariant S.μ (A.atRatio m)
  matched : ∀ d, Interaction.Matched hA d

theorem MatchedOrbit.periodic (h : MatchedOrbit hA) (hk : 0 < k) (hk' : k ≤ S.k) :
    (charts A hA k).PeriodicIdentities := by
  obtain ⟨H⟩ := (charts A hA k).stationary_control hA (charts_adequate A hA k)
  obtain ⟨_,hs,_,hu,hb⟩ := (charts A hA k).periodic_derivatives hA 14
  intro m hm
  exact (H.periodic_iff hs hu hb).mpr (fun d => h.matched d k hk hk' m hm)

theorem PartialOrbit.finish (H : PartialOrbit hA p 78) (hg : GaussianLaw S.c S.k) :
    MatchedOrbit hA := by
  refine ⟨H.canonical,H.invariant,fun d => ?_⟩
  by_cases hd : d.Gaussian
  · rw [principal_of_gaussian d hd]
    exact hg rfl rfl hA
  exact H.matched d hd (lt_of_le_of_lt d.rank_bound (by decide))

theorem InitialJets.change (h : InitialJets S v) (hp : 0 < μ) (hl : μ ≤ S.μ) :
    InitialJets (S.withWeight hp hl) (fun e => reweight Cover.radius hl e.k (v e)) := by
  refine ⟨?_,fun e => (h.canonical e).reweight hl,?_⟩
  · rw [h.gaussian]
    exact S.reweight_quadratic hp hl 0
  intro e z a U
  have ht := (reweight_same Cover.radius hl (v e)).density S.positive hp z
  exact (ht _).symm.trans ((h.invariant e z a U).trans (ht _))

theorem InitialJets.construct (h : InitialJets S v) (hg : GaussianLaw S.c S.k)
    (hL : ResponseLaw S.c S.k) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular,
      MatchedOrbit hF ∧ ∀ e, SameTensor Cover.radius S.μ μ (v e) (F.atRatio 0 e) := by
  obtain ⟨μ,hp,hl,ha⟩ := S.make_room (p := 3/16) (by norm_num) (by norm_num)
  obtain ⟨ν,hv,ht,F,hF,_,H,he⟩ := (h.change hp hl).reach ha (by norm_num) hL 78 (by decide)
  exact ⟨ν,hv,le_trans ht hl,F,hF,H.finish hg,
    fun e => (reweight_same Cover.radius hl (v e)).trans (he e)⟩

end KS.Block
