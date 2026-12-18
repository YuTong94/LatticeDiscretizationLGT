import KSRefinement.RatioOrbit

/-!
# Lowering the weight of an entire trajectory

The Gaussian trajectory supplies the base of induction. For any orbit
one can choose a smaller weight and realize the same densities by a
regular interaction, preserving symmetry and axial normalization.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {A : Interaction S} {X Y : ℕ → Jets} {ν : ℝ}

open SlabTime

theorem Schedule.canonical_quadratic (S : Schedule) (m : ℕ) :
    Canonical (S.quadratic m) := by
  refine ⟨coefficient_symmetric S.short _ S.positive S.G.decay,?_⟩
  intro z i hi
  have hn : ¬live (z 0) (z 1) := by
    intro h
    fin_cases i
    · exact h.1 hi
    exact h.2.1 hi
  refine (coefficient_apply S.short (by positivity : 0 < 2^m) S.positive S.G.decay z).trans ?_
  rw [encode,scalar,ite_eq_right hn,mul_zero]

theorem Schedule.reweight_quadratic (S : Schedule) (hp : 0 < ν) (hl : ν ≤ S.μ) (m : ℕ) :
    reweight Cover.radius hl 2 (S.quadratic m) = (S.withWeight hp hl).quadratic m := by
  apply reweight_eq
  intro z
  rw [← probe S.positive,← probe hp]
  exact (coefficient_probe S.short (by positivity : 0 < 2^m) S.positive S.G.decay z).trans
    (coefficient_probe S.short (by positivity : 0 < 2^m) hp (hl.trans_lt S.G.decay) z).symm

structure AxialOrbit (S : Schedule) (X : ℕ → Jets) : Prop extends Orbit S X where
  canonical : ∀ m d, Canonical (X m d)
  invariant : ∀ m, ColorInvariant S.μ (X m)

theorem Schedule.axial_gaussian (S : Schedule) : AxialOrbit S S.quadraticOnly.atRatio := by
  refine ⟨Interaction.orbit S.quadratic_regular,?_,?_⟩
  · intro m d
    by_cases hd : d.Gaussian
    · rw [principal_of_gaussian d hd,principal_value]
      exact S.canonical_quadratic m
    rw [quadratic_at S.quadraticOnly m d,ite_eq_right hd]
    exact Canonical.zero
  intro m d z b U
  by_cases hd : d.Gaussian
  · rw [principal_of_gaussian d hd,principal_value]
    have h := gaussian_value S.short (by positivity : 0 < 2^m) S.positive S.G.decay z
    exact (h _).trans ((colorPower_gauge S.short (by positivity) z _ U).trans (h U).symm)
  rw [quadratic_at S.quadraticOnly m d,ite_eq_right hd,Axial.value S.positive,Axial.value S.positive,
    map_zero]
  rfl

def changeJets (hl : ν ≤ S.μ) (X : ℕ → Jets) (m : ℕ) : Jets :=
  fun d => reweight Cover.radius hl d.k (X m d)

theorem Orbit.change (h : Orbit S X) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    Orbit (S.withWeight hp hl) (changeJets hl X) := by
  refine ⟨fun i => ?_,fun d => (h.control d).reweight hp hl⟩
  change reweight Cover.radius hl 2 (X i principal) = _
  rw [h.gaussian,S.reweight_quadratic hp]

theorem AxialOrbit.change (h : AxialOrbit S X) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    AxialOrbit (S.withWeight hp hl) (changeJets hl X) := by
  refine ⟨h.toOrbit.change hp hl,fun m d => (h.canonical m d).reweight hl,?_⟩
  intro m d z b U
  have he := (reweight_same Cover.radius hl (X m d)).density S.positive hp z
  exact (he _).symm.trans ((h.invariant m d z b U).trans (he _))

def Interaction.change (A : Interaction S) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    Interaction (S.withWeight hp hl) := realization _ (changeJets hl A.atRatio)

theorem Interaction.change_regular (h : A.Regular) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    (A.change hp hl).Regular := ((Interaction.orbit h).change hp hl).regular

theorem Interaction.change_at (h : A.Regular) (hp : 0 < ν) (hl : ν ≤ S.μ) :
    (A.change hp hl).atRatio = changeJets hl A.atRatio :=
  ((Interaction.orbit h).change hp hl).realizes

theorem Interaction.change_density (h : A.Regular) (hp : 0 < ν) (hl : ν ≤ S.μ)
    (m : ℕ) (d : Degree 5) (z : Cover.Site) (U : Links) :
    Axial.density ν ((A.change hp hl).atRatio m d) z U = Axial.density S.μ (A.atRatio m d) z U := by
  rw [Interaction.change_at h]
  exact ((reweight_same Cover.radius hl (A.atRatio m d)).density S.positive hp z U).symm

end KS.Block
