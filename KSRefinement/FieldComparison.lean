import KSRefinement.SegmentObservable

/-!
# Reduction to the Wilson comparison for the explicit physical fields

The normal law here is the full product at arbitrary microscopic
depth. No posterior kernel, selection of frames, coupling, or
construction of a tracking relation remains in the hypothesis.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {p : PhysicalParameters N} {γ : List Wilson.Rectangle} (R : p.Trajectory T)

def FieldComparison (γ : List Wilson.Rectangle) : Prop :=
  ∀ D C : ℝ, 0 < D → 0 ≤ C → ∃ B q K d : ℝ, 0 ≤ B ∧ 0 < q ∧
  ∀ n (P : Route N T n R.S.k) l, l ≤ P.J → d ≤ P.final →
    K * P.final ≤ level N (P.L l).i →
    ∃ E : Set P.Inputs, MeasurableSet E ∧ P.joint.real E ≤ B * rare q P.final ∧
      ∀ x ∉ E, ∀ u : P.Fields, P.Controlled R.evolution.regular (p.G*p.L) D C u x →
      Good B q (level N (P.L l).i) P.final
        |P.sample p.model γ 0 u - P.sample p.model γ l u|

theorem normals_of_fields (h : R.FieldComparison γ) (H : R.Bounds c) :
    R.NormalHistories H γ := by
  intro D hD
  obtain ⟨b⟩ := Route.budget_exists R.evolution.regular
    (mul_pos p.coupling_pos p.length_pos) H.cost D
  obtain ⟨B,q,K,d,hB,hq,he⟩ := h D (b.residual N) hD (b.residual_nonneg N)
  refine ⟨B,q,K,max d (b.threshold N H.d₀),hB,hq,?_⟩
  intro n i j hi hj hj' hd hK P
  have ht : P.final = level N j := Route.terminal N T (hj.le.trans hi) hj' R.S.steps
  obtain ⟨l,hl,hi'⟩ := Route.comparison_level N T hi hj hj' R.S.steps
  change l ≤ P.J at hl
  change (P.L l).i = i at hi'
  rw [← ht] at hd hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  obtain ⟨E,hE,hp,ha⟩ := he n P l hl h₁ (by rw [hi']; exact hK)
  rw [ht] at hp
  refine ⟨E,hE,hp,?_⟩
  apply Route.segment_tracking (H := H) (b := b) h₂
  intro x hx u hu V hv
  have hh := ha x hx u hu
  erw [hi',ht,← hv.discrepancy p.model γ hl hi'] at hh
  exact fun hbad => hbad hh

theorem refinement_of_fields (h : R.FieldComparison γ)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ :=
  R.refinement_of_normals zero_lt_one (R.normals_of_fields h) basis

end KS.PhysicalParameters.Trajectory
