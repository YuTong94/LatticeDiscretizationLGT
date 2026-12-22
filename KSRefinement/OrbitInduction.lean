import KSRefinement.OrbitColor

/-!
# Filling the finite set of retained degrees

The comparison exponent stays strictly above one eighth at each
successive rank. There are finitely many ranks including the gaps
between consecutive loop orders. Each update keeps a strictly positive
weight and the same microscopic coefficients as unweighted tensors.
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

theorem PartialOrbit.fill (H : PartialOrbit hA p d.rank)
    (hL : ResponseLaw S.c S.k) (hd : ¬d.Gaussian)
    (h : Correction hA hp hl q d y) (hq : 1/8 < q) (hqp : q ≤ p) :
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular,
      PartialOrbit hF q (d.rank+1) ∧
      ∀ e, SameTensor Cover.radius S.μ μ (A.atRatio 0 e) (F.atRatio 0 e) := by
  obtain ⟨F,hF,he⟩ := fill_realization H h hq.le hqp hd
  have hm := fill_matched (hF := hF) hL H h he hd
  have hq' : 0 < q := lt_trans (by norm_num) hq
  refine ⟨F,hF,⟨(H.allows.lower hq' hqp).change hp hl,hq,?_,?_,fill_color H h he hm,
    ?_,updated_matched hL H h he⟩,?_⟩
  · unfold Interaction.ComparedAt
    rw [he]
    exact fill_compared H h hqp
  · rw [he]
    exact fill_canonical H h
  · rw [he]
    exact fun _ hr _ ht => fill_vacant H hl hr ht
  rw [he]
  exact fill_zero h

theorem PartialOrbit.advance (H : PartialOrbit hA p n) (hn : 3 ≤ n)
    (hL : ResponseLaw S.c S.k) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular, ∃ q,
      PartialOrbit hF q (n+1) ∧
      ∀ e, SameTensor Cover.radius S.μ μ (A.atRatio 0 e) (F.atRatio 0 e) := by
  by_cases he : ∃ d : Degree 5, d.rank = n
  · obtain ⟨d,rfl⟩ := he
    have hd : ¬d.Gaussian := by
      intro hg
      rw [principal_of_gaussian d hg] at hn
      exact (by decide : ¬3 ≤ Trial.principal.rank) hn
    obtain ⟨q,hq,hqp⟩ := exists_between H.room
    obtain ⟨μ,hp,hl,y,h⟩ := H.correction hd (lt_trans (by norm_num) hq) hqp
    obtain ⟨F,hF,h',hz⟩ := H.fill hL hd h hq hqp.le
    exact ⟨μ,hp,hl,F,hF,q,h',hz⟩
  refine ⟨S.μ,S.positive,le_rfl,A,hA,p,⟨H.allows,H.room,H.compared,H.canonical,H.invariant,
    fun i hi e hr => H.vacant i hi e (Nat.le_of_succ_le hr),?_⟩,fun e => SameTensor.refl _ _ _⟩
  intro d hd hr
  have hne : d.rank ≠ n := fun hh => he ⟨d,hh⟩
  exact H.matched d hd (by omega)

theorem InitialJets.reach (h : InitialJets S v) (ha : S.Allows p) (hb : 1/8 < p)
    (hL : ResponseLaw S.c S.k) (n : ℕ) (hn : 3 ≤ n) :
    ∃ μ, ∃ hp : 0 < μ, ∃ hl : μ ≤ S.μ,
    ∃ F : Interaction (S.withWeight hp hl), ∃ hF : F.Regular, ∃ q,
      PartialOrbit hF q n ∧
      ∀ e, SameTensor Cover.radius S.μ μ (v e) (F.atRatio 0 e) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨A,hA,he,H⟩ := h.start ha hb
    exact ⟨S.μ,S.positive,le_rfl,A,hA,p,H,fun e => by rw [← he]; exact SameTensor.refl _ _ _⟩
  | succ n hn ih =>
    obtain ⟨μ,hp,hl,F,hF,q,H,he⟩ := ih
    obtain ⟨ν,hv,ht,G,hG,r,H',hg⟩ := H.advance hn hL
    exact ⟨ν,hv,le_trans ht hl,G,hG,r,H',fun e => (he e).trans (hg e)⟩

end KS.Block
