import KSRefinement.OrbitCorrection

/-!
# Realizing a corrected trajectory by a regular interaction

A single new coefficient is added after lowering the spatial weight.
The update preserves canonical normalization. Its comparison bound
gives regularity before any appeal to the physical response identity.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Trial Axial Tile Filter Topology
open Cover (Component)
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S T : Schedule} {A : Interaction S} {B : Interaction T}
  {μ ν p q : ℝ} {m k n : ℕ} {d e : Degree 5} {X : ℕ → Jets} {v : Jets}

variable {hA : A.Regular} {hp : 0 < μ} {hl : μ ≤ S.μ} {y : ℕ → Space Component d}

def fillOrbit (A : Interaction S) (hl : μ ≤ S.μ) (d : Degree 5)
    (y : ℕ → Space Component d) (m : ℕ) : Jets :=
  Function.update (changeJets hl A.atRatio m) d
    (reweight Cover.radius hl d.k (A.atRatio m d) + y m)

theorem fill_same (A : Interaction S) (hl : μ ≤ S.μ) (m : ℕ) :
    fillOrbit A hl d y m d = reweight Cover.radius hl d.k (A.atRatio m d) + y m :=
  Function.update_self ..

theorem fill_other (A : Interaction S) (hl : μ ≤ S.μ) (m : ℕ) (hne : e ≠ d) :
    fillOrbit A hl d y m e = reweight Cover.radius hl e.k (A.atRatio m e) :=
  Function.update_of_ne hne _ _

theorem fill_zero (h : Correction hA hp hl q d y) (e : Degree 5) :
    SameTensor Cover.radius S.μ μ (A.atRatio 0 e) (fillOrbit A hl d y 0 e) := by
  by_cases he : e = d
  · subst e
    rw [fill_same,h.zero,add_zero]
    exact reweight_same Cover.radius hl _
  rw [fill_other _ _ _ he]
  exact reweight_same Cover.radius hl _

theorem fill_vacant (H : PartialOrbit hA p d.rank) (hl : μ ≤ S.μ)
    (hm : 0 < m) (he : d.rank < e.rank) :
    fillOrbit A hl d y m e = 0 := by
  rw [fill_other _ _ _ (ne_of_apply_ne Degree.rank he.ne'),H.vacant m hm e he.le,map_zero]

theorem fill_canonical (H : PartialOrbit hA p n) (h : Correction hA hp hl q d y)
    (m : ℕ) (e : Degree 5) : Canonical (fillOrbit A hl d y m e) := by
  by_cases he : e = d
  · subst e
    rw [fill_same]
    exact ((H.canonical m d).reweight hl).add (h.canonical m)
  rw [fill_other _ _ _ he]
  exact (H.canonical m e).reweight hl

theorem fill_compared (H : PartialOrbit hA p n) (h : Correction hA hp hl q d y)
    (hqp : q ≤ p) (e : Degree 5) :
    MeshRate (S.withWeight hp hl) q (fun m => fillOrbit A hl d y m e) := by
  have he := ((H.compared e).weaken hqp).change hp hl
  by_cases hne : e = d
  · subst e
    simp only [fill_same]
    exact he.add h.compared
  simp only [fill_other A hl _ hne]
  exact he

theorem fill_realization (H : PartialOrbit hA p n) (h : Correction hA hp hl q d y)
    (hq : 1/8 ≤ q) (hqp : q ≤ p) (hd : ¬d.Gaussian) :
    ∃ B : Interaction (S.withWeight hp hl), B.Regular ∧ B.atRatio = fillOrbit A hl d y := by
  apply orbit_iff.mp
  refine ⟨fun i => ?_,fun e => (fill_compared H h hqp e).bound hq⟩
  have he : Trial.principal ≠ d := fun he => hd (he ▸ principal_gaussian)
  rw [fill_other A hl i he,principal_value]
  exact S.reweight_quadratic hp hl i

end KS.Block
