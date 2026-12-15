import KSRefinement.SpatialComparison

/-!
# Reduction of spatial refinement to a deterministic Wilson flow estimate

The proof integrates out the reconstruction and its exceptional event.
The deterministic hypothesis contains no probability estimates or shell data.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {p : PhysicalParameters N} {γ : List Wilson.Rectangle} (R : p.Trajectory T)
open SpatialFlow Real
variable {I : Type} [Fintype I] {Q : ∀ i : ℕ, Stencil (N*2^i) I} {A B : ℝ}

theorem fields_of_spatial (h : Comparison p.model γ Q A c) (hc : 0 < c)
    (hB : 0 ≤ B) (hQ : ∀ i, (Q i).Bounded B) : R.FieldComparison γ := by
  intro D C hD hC
  obtain ⟨H⟩ := Route.kernels_exist R.evolution.regular (mul_pos p.coupling_pos p.length_pos)
  let F := H.dataCost D C B
  let W := max (max F A) (Route.dataFailure I)
  have hf : 0 ≤ F := zero_le_one.trans (H.dataCost_one hD.le hC hB)
  have h₁ : F ≤ W := (le_max_left ..).trans (le_max_left ..)
  have h₂ : A ≤ W := (le_max_right ..).trans (le_max_left ..)
  have h₃ : Route.dataFailure I ≤ W := le_max_right ..
  let q := min c 1
  refine ⟨W,q,3,Reconstruction.threshold (18*T/N) (1/2) 1,hf.trans h₁,
    lt_min hc zero_lt_one,?_⟩
  intro n P l hl hd hy
  have ht := Route.pair_data_uniform H R.evolution.matched.invariant (Nat.zero_le l)
    hl hy hd hD.le hC hB (hQ (P.L 0).i) (hQ (P.L l).i)
  obtain ⟨E,hE,hp,he⟩ := ht
  refine ⟨E,hE,hp.trans (mul_le_mul h₃ (rare_smaller (min_le_right c 1) P.final)
    (exp_pos _).le (hf.trans h₁)),?_⟩
  intro x hx w hw
  have hl' : F * P.amplitude ≤ W * exp (10*P.final) := by
    refine mul_le_mul h₁ (exp_le_exp.mpr ?_) P.amplitude_pos.le (hf.trans h₁)
    have hz : 0 ≤ P.final := Trial.nonneg _ _
    linarith only [hz]
  rw [Route.sample_links,Route.sample_links]
  exact (h.good (P.span (Nat.zero_le l) hl).1 (he x hx w hw) hl' h₂).enlarge
    (abs_nonneg _) le_rfl (min_le_left ..)

include R in
theorem refinement_of_spatial (h : Comparison p.model γ Q A c) (hc : 0 < c)
    (hB : 0 ≤ B) (hQ : ∀ i, (Q i).Bounded B)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ :=
  R.refinement_of_fields (R.fields_of_spatial h hc hB hQ) basis

end KS.PhysicalParameters.Trajectory

namespace KS.PhysicalParameters
open SpatialFlow
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {p : PhysicalParameters N}
  {I : Type} [Fintype I] {Q : ∀ i : ℕ, Stencil (N*2^i) I} {γ : List Wilson.Rectangle} {A B c : ℝ}

theorem refinement_of_spatial (h : Comparison p.model γ Q A c) (hc : 0 < c)
    (hB : 0 ≤ B) (hQ : ∀ i, (Q i).Bounded B)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨T,hT,ht⟩ := p.short_eventually.exists
  letI : NeZero T := ⟨hT.ne'⟩
  obtain ⟨R,_⟩ := p.trajectory_exists ht 0
  exact R.refinement_of_spatial h hc hB hQ basis

end KS.PhysicalParameters
