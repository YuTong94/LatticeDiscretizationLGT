import KSRefinement.RealTime.Readout

/-!
# Nonlinear flowed loops on two slices of a single history

The time offset may vary with the microscopic grid. All constants are
independent of it. The exceptional set is needed only for the chosen offset.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction RealTime Real
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T : ℕ} [NeZero N] [NeZero T] {p : PhysicalParameters N}
  (R : p.Trajectory T) (γ : List Wilson.Rectangle)
open SpatialFlow

def OffsetFields (γ : List Wilson.Rectangle) : Prop :=
  ∀ D C : ℝ, 0 < D → 0 ≤ C → ∃ B q K d : ℝ, 0 ≤ B ∧ 0 < q ∧
  ∀ n (P : Route N T n R.S.k) l, l ≤ P.J → d ≤ P.final →
    K * P.final ≤ level N (P.L l).i → ∀ s ≤ P.meshRatio 0 l,
    ∃ E : Set P.Inputs, MeasurableSet E ∧ P.joint.real E ≤ B * rare q P.final ∧
      ∀ x ∉ E, ∀ w : P.Fields, P.Controlled R.evolution.regular (p.G*p.L) D C w x →
      Good B q (level N (P.L l).i) P.final
        |P.timeSample p.model γ 0 s w - P.sample p.model γ l w|

theorem offset_fields {I : Type} [Fintype I] {Q : ∀ i, Stencil (N*2^i) I} {A B c : ℝ}
    (h : SpatialFlow.Comparison p.model γ Q A c) (hc : 0 < c)
    (hB : 0 ≤ B) (hQ : ∀ i, (Q i).Bounded B) : R.OffsetFields γ := by
  intro D C hD hC
  obtain ⟨H⟩ := Route.kernels_exist R.evolution.regular (mul_pos p.coupling_pos p.length_pos)
  let F := H.dataCost D C B
  let W := max (max F A) (Route.dataFailure I + 121)
  have hf : 0 ≤ F := zero_le_one.trans (H.dataCost_one hD.le hC hB)
  have h₁ : F ≤ W := (le_max_left ..).trans (le_max_left ..)
  have h₂ : A ≤ W := (le_max_right ..).trans (le_max_left ..)
  have h₃ : Route.dataFailure I + 121 ≤ W := le_max_right ..
  refine ⟨W,min c 1,3,Reconstruction.threshold (18*T/N) (1/2) 1,hf.trans h₁,
    lt_min hc zero_lt_one,?_⟩
  intro n P l hl hd hy s hs
  have ht := Route.time_pair_data H R.evolution.matched.invariant (Nat.zero_le l)
    hl hs hy hd hD.le hC hB (hQ (P.L 0).i) (hQ (P.L l).i)
  obtain ⟨E,hE,hp,he⟩ := ht
  refine ⟨E,hE,hp.trans (mul_le_mul h₃ (rare_smaller (min_le_right c 1) P.final)
    (exp_pos _).le (hf.trans h₁)),?_⟩
  intro x hx w hw
  have hl' : F * P.amplitude ≤ W * exp (10*P.final) := by
    refine mul_le_mul h₁ (exp_le_exp.mpr ?_) P.amplitude_pos.le (hf.trans h₁)
    have hz : 0 ≤ P.final := Trial.nonneg _ _
    linarith only [hz]
  rw [Route.timeSample,Route.sample_links]
  exact (h.good (P.span (Nat.zero_le l) hl).1 (he x hx w hw) hl' h₂).enlarge
    (abs_nonneg _) le_rfl (min_le_left ..)

theorem offset_histories :
    ∃ B q K d : ℝ, 2 ≤ B ∧ 0 < q ∧
    ∀ n i j (hi : i ≤ n) (hj : Grouped R.S.k i j) (hj' : 5 ≤ j),
      d ≤ level N j → K * level N j ≤ level N i → ∀ s ≤ 2^(n-i),
      ∃ E : Set (States N T n), MeasurableSet E ∧
        (R.replayLaw 1 (hj.le.trans hi) hj').real Eᶜ ≤ B * rare q (level N j) ∧
        ∀ U ∈ E, Good B q (level N i) (level N j) (offsetError p.model T γ n i s U) := by
  obtain ⟨A,c,hc,h⟩ := Local.spatial_estimate p.model γ
  have hf := R.offset_fields γ h hc Local.mass_nonneg (fun _ => Local.stencil_bounded _)
  obtain ⟨H⟩ := recovery_bounds N R.evolution.regular R.evolution.matched.invariant
    R.sufficient (mul_pos p.coupling_pos p.length_pos) zero_lt_one
  obtain ⟨D,hD,htrack⟩ := R.tracking_bound zero_lt_one H
  obtain ⟨b⟩ := Route.budget_exists R.evolution.regular
    (mul_pos p.coupling_pos p.length_pos) H.cost D
  obtain ⟨B,q,K,d,hB,hq,he⟩ := hf D (b.residual N) hD (b.residual_nonneg N)
  obtain ⟨d',htrack'⟩ := htrack q
  refine ⟨B+2,q,K,max (max d (b.threshold N H.d₀)) d',by linarith,hq,?_⟩
  intro n i j hi hj hj' hd hK s hs
  let P := R.canonical (hj.le.trans hi) hj'
  have ht : P.final = level N j := Route.terminal N T (hj.le.trans hi) hj' R.S.steps
  obtain ⟨l,hl,hi'⟩ := Route.comparison_level N T hi hj hj' R.S.steps
  change l ≤ P.J at hl
  change (P.L l).i = i at hi'
  obtain ⟨h₀,h₃⟩ := max_le_iff.mp hd
  rw [← ht] at h₀ hK
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₀
  have hs' : s ≤ P.meshRatio 0 l := by rw [Route.meshRatio,P.start,hi']; exact hs
  obtain ⟨E,hE,hp,ha⟩ := he n P l hl h₁ (by rw [hi']; exact hK) s hs'
  rw [ht] at hp
  let F := {U | ¬Good B q (level N i) (level N j) (offsetError p.model T γ n i s U)}
  have hF : MeasurableSet F :=
    ((offset_measurable p.model T γ n i s) (Good.measurable _ _ _ _)).compl
  have ht' : ∃ J : R.Tracks H (hj.le.trans hi) hj' E F, J.starts D := by
    apply Route.segment_tracking (H := H) (b := b) h₂
    intro x hx w hw V hv
    have hh := ha x hx w hw
    erw [hi',ht,← hv.offset_error p.model γ s hl hi'] at hh
    exact fun hbad => hbad hh
  obtain ⟨J,hJ⟩ := ht'
  refine ⟨Fᶜ,hF.compl,?_,?_⟩
  · rw [compl_compl,add_mul]
    exact (htrack' _ _ _ _ h₃ E F hE hF J hJ).trans (add_le_add hp le_rfl)
  intro U hU
  have hu : Good B q (level N i) (level N j) (offsetError p.model T γ n i s U) := not_not.mp hU
  exact hu.enlarge (abs_nonneg _) (by linarith) le_rfl

end KS.PhysicalParameters.Trajectory
