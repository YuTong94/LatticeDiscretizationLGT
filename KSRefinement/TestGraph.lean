import KSRefinement.SpectralExistence

/-!
# Linearity of the pointwise test domain

We only need existence of the directional derivatives here. Continuity of
the whole differential expression is sufficient for the subsequent argument.
-/

noncomputable section
namespace KS.Hamiltonian
open Wilson Energy
open Poly

variable {N : ℕ} {f g : Wave N}

namespace Domain

theorem along (h : Domain f) : Diff f := fun e j U => (h e j U).1

theorem twice (h : Domain f) (e : Link N) (j : Fin 3) (U : Config N) :
    HasDerivAt (fun t => D e j f (turn e j t U)) (D e j (D e j f) U) 0 :=
  (h e j U).2.hasDerivAt

theorem add (hf : Domain f) (hg : Domain g) : Domain (f + g) := by
  intro e j U
  refine ⟨(hf.along.add hg.along) e j U,?_⟩
  rw [hf.along.add_rule hg.along]
  exact (hf e j U).2.add (hg e j U).2

theorem smul (hf : Domain f) (c : ℂ) : Domain (c • f) := by
  intro e j U
  refine ⟨(hf.along.smul c) e j U,?_⟩
  rw [hf.along.scale c]
  exact (hf e j U).2.const_mul c

theorem D₂_add (hf : Domain f) (hg : Domain g) (e : Link N) (j : Fin 3) (U : Config N) :
    D e j (D e j (f + g)) U = D e j (D e j f) U + D e j (D e j g) U := by
  rw [hf.along.add_rule hg.along]
  exact ((hf.twice e j U).add (hg.twice e j U)).deriv

theorem D₂_smul (hf : Domain f) (c : ℂ) (e : Link N) (j : Fin 3) (U : Config N) :
    D e j (D e j (c • f)) U = c * D e j (D e j f) U := by
  rw [hf.along.scale c]
  exact ((hf.twice e j U).const_mul c).deriv

variable [NeZero N]

theorem H_add (hf : Domain f) (hg : Domain g) (G a : ℝ) :
    H G a (f + g) = H G a f + H G a g := by
  funext U
  simp only [H,casimir,hf.D₂_add hg,Finset.sum_add_distrib,neg_add,Pi.add_apply,smul_add]
  abel

theorem H_smul (hf : Domain f) (c : ℂ) (G a : ℝ) :
    H G a (c • f) = c • H G a f := by
  funext U
  simp only [H,casimir,hf.D₂_smul,← Finset.mul_sum,← mul_neg,Pi.smul_apply,
    Complex.real_smul,smul_eq_mul]
  ring

end Domain

namespace Poly
variable [NeZero N] {G a : ℝ} {f g h k : CF N}

/-- Graph of the pointwise generator on continuous test functions. -/
structure Graph (G a : ℝ) (f h : CF N) : Prop where
  domain : Domain (f : Wave N)
  eq : H G a f = (h : Wave N)

namespace Graph

theorem apply (hf : Graph G a f h) (U : Config N) : H G a f U = h U := congrFun hf.eq U

theorem unique (hf : Graph G a f h) (hg : Graph G a f k) : h = k :=
  ContinuousMap.ext fun U => (hf.apply U).symm.trans (hg.apply U)

theorem add (hf : Graph G a f h) (hg : Graph G a g k) : Graph G a (f+g) (h+k) := by
  refine ⟨hf.domain.add hg.domain,?_⟩
  change H G a ((f : Wave N) + (g : Wave N)) = _
  rw [hf.domain.H_add hg.domain,hf.eq,hg.eq]
  rfl

theorem smul (hf : Graph G a f h) (c : ℂ) : Graph G a (c • f) (c • h) := by
  refine ⟨hf.domain.smul c,?_⟩
  change H G a (c • (f : Wave N)) = _
  rw [hf.domain.H_smul,hf.eq]
  rfl

theorem sub (hf : Graph G a f h) (hg : Graph G a g k) : Graph G a (f-g) (h-k) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem zero : Graph G a (0 : CF N) 0 := by
  have h : (0 : Wave N) ∈ space N 0 := (space N 0).zero_mem
  refine ⟨Poly.domain h,?_⟩
  have hz := (Poly.domain h).H_smul 0 G a
  simpa only [zero_smul] using! hz

theorem eigen {E : ℝ} {u : SpatialL2 N} (hf : Represents G a E u f) :
    Graph G a f ((E:ℂ) • f) := ⟨hf.domain,funext hf.eigen⟩

end Graph
end Poly
end KS.Hamiltonian
