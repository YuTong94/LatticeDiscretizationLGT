import KSRefinement.PhysicalSpatialRefinement

/-!
# The two errors in the physical common-grid comparison

The first bound is for total variation of the two blocked laws. The
second is for the mean absolute error between each Wilson observable
and its own blocked image under the original, unrestricted law.
-/
noncomputable section
namespace KS
open MeasureTheory Filter Real
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T : ℕ} [NeZero N] [NeZero T]

/-- The error of an individual term in the sum in (A). -/
def Model.meanDiscrepancy (M : Model N) (T : ℕ) [NeZero T] (γ : List Wilson.Rectangle)
    (n i : ℕ) : ℝ :=
  ∫ U, M.discrepancy T γ n i U ∂((M.lattice T).laws n).μ

namespace PhysicalParameters
namespace Trajectory
open Tile Trial Block SpatialFlow.Local
variable {p : PhysicalParameters N} (R : p.Trajectory T) (γ : List Wilson.Rectangle)

/-- The actual spatial Wilson flow satisfies the successful-history test. -/
theorem histories : R.Histories γ := by
  obtain ⟨A,c,hc,h⟩ := spatial_estimate p.model γ
  have hf := R.fields_of_spatial h hc mass_nonneg (fun _ => stencil_bounded _)
  obtain ⟨H⟩ := recovery_bounds N R.evolution.regular R.evolution.matched.invariant
    R.sufficient (mul_pos p.coupling_pos p.length_pos) zero_lt_one
  exact R.histories_of_normals zero_lt_one (R.normals_of_fields hf H)

/-- The exceptional event used in (L2) concerns the loop discrepancy itself.
The threshold and trial and physical probability bounds have one choice
of constants, independently of all three levels. -/
theorem observable_tail :
    ∃ c A q K D : ℝ, 0 < c ∧ 2 ≤ A ∧ 0 < q ∧ 1 ≤ K ∧
      ∀ m i j (hi : i ≤ m) (hj : Grouped R.S.k i j), D ≤ level N j → K * level N j ≤ level N i →
        TimeWindow A q (level N i) (level N j) 1000000 →
        ∃ hj' : 5 ≤ j,
        let y := level N i
        let z := level N j
        let bad := {U | (A+3) * growth (Stability.amplitude A) y z <
          p.model.discrepancy T γ m i U}
        MeasurableSet bad ∧
        (R.replayLaw c (hj.le.trans hi) hj').real bad ≤ A * rare q z ∧
        ((p.model.lattice T).laws m).μ.real bad ≤ rare q z + A * (A * rare q z) ∧
        p.model.meanDiscrepancy T γ m i ≤
          obsCost A (Stability.amplitude A) q (level N i) (level N j) := by
  obtain ⟨c,B,q,K,D,hc,hB,hq,hw⟩ := R.histories γ
  obtain ⟨i₀,a,ha,h⟩ := R.rules hc
  obtain ⟨r,y,hr,hy⟩ := h.failure R.evolution.regular R.S.steps
    (mul_pos p.coupling_pos p.length_pos) hc (R.width_ge hc) ha
  let A := max 2 B
  let δ := min q r
  have hA : 2 ≤ A := le_max_left ..
  have hδ : 0 < δ := lt_min hq hr
  have he := hw.enlarge hB (le_max_right 2 B) (min_le_left q r)
  refine ⟨c,A,δ,max 1 K,max (level N (max 5 i₀)) (max y (max D (1+a))),
    hc,hA,hδ,le_max_left ..,?_⟩
  intro m i j hi hj hd hk ht
  obtain ⟨hs,hu⟩ := max_le_iff.mp hd
  obtain ⟨hj',h₀⟩ := max_le_iff.mp (level_reflect hs)
  obtain ⟨hy',hv⟩ := max_le_iff.mp hu
  obtain ⟨hD,ha'⟩ := max_le_iff.mp hv
  have hf := hy j m (hj.le.trans hi) hj' h₀ hy'
  have hk' := (mul_le_mul_of_nonneg_right (le_max_right 1 K) (Trial.nonneg N j)).trans hk
  have hf' := hf.trans (rare_smaller (min_le_right q r) _)
  refine ⟨hj', ?_⟩
  let L := (p.model.lattice T).family γ
  let ζ := R.replayLaw c (hj.le.trans hi) hj'
  let threshold := (A+3) * growth (Stability.amplitude A) (level N i) (level N j)
  let bad := {U | threshold < p.model.discrepancy T γ m i U}
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((L.measurable m).sub ((L.measurable i).comp (Binary.measurable_endpoint N T m i))))
  let := ((p.model.lattice T).laws m).prob
  have hE := kept_measurable N T (hj.le.trans hi) hj' R.S.steps c (R.width c)
  have hp := mass_of_rare hδ hE hf'
  let : IsProbabilityMeasure ζ := Model.replay_prob _ _ hp
  obtain ⟨s,_,hs,hs'⟩ := he m i j hi hj hj' hD hk'
  have htail : ζ.real bad ≤ A * rare δ (level N j) := by
    have hsub : bad ⊆ sᶜ := by
      intro U hu hu'
      exact (not_lt_of_ge ((hs' U hu').bound (one_le_two.trans hA) ht
        (Trial.nonneg _ _) (Trial.nonneg _ _))) hu
    exact (measureReal_mono (μ := ζ) hsub).trans hs
  refine ⟨hbad,htail,?_,he.observation h ha hA hδ hi hj hj' h₀ hD hk' ha' ht hf'⟩
  let := ProbabilityTheory.cond_isProbabilityMeasure hp
  have hcond := Comparison.conditional_event_le hE
    (fun t _ => Transport.conditional_real hp hE t) hbad
  have hr := Model.replay_event (F := R.evolution.F) (ρ := p.G*p.L) h ha hA _ _ h₀ ha' hp bad
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hcond)).trans
    (add_le_add hf' (hr.trans (mul_le_mul_of_nonneg_left htail (by linarith only [hA]))))

/-- (L2) before the final choice of scales. There is no upper bound on
the depth of the microscopic grid above the selected intermediate level. -/
theorem observable_cost :
    ∃ A q K D : ℝ, 2 ≤ A ∧ 0 < q ∧ 1 ≤ K ∧
      ∀ m i j, i ≤ m → Grouped R.S.k i j → D ≤ level N j → K * level N j ≤ level N i →
        TimeWindow A q (level N i) (level N j) 1000000 →
        p.model.meanDiscrepancy T γ m i ≤
          obsCost A (Stability.amplitude A) q (level N i) (level N j) := by
  obtain ⟨_,A,q,K,D,_,hA,hq,hK,h⟩ := R.observable_tail γ
  refine ⟨A,q,K,D,hA,hq,hK,?_⟩
  intro m i j hi hj hd hk ht
  obtain ⟨_,_,_,_,hobs⟩ := h m i j hi hj hd hk ht
  exact hobs

end Trajectory

/-- The same cutoff-dependent pair of levels works for (L1) and (L2)
at *all* finer cutoffs, including the starting one. -/
theorem comparison_bounds (p : PhysicalParameters N) (γ : List Wilson.Rectangle) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T], ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ 0 < k ∧
      ∃ B A q K D : ℝ, 0 < B ∧ 2 ≤ A ∧ 0 < q ∧ 1 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, ∃ i j, Grouped k n i ∧ Grouped k i j ∧
        Scales (level N n) (level N i) (level N j) K D ∧
        ∀ m ≥ n, Comparison.tv (p.model.blocked T n i) (p.model.blocked T m i) ≤
          B * exp (-level N n / 32) ∧
          p.model.meanDiscrepancy T γ m i ≤
            obsCost A (Stability.amplitude A) q (level N i) (level N j) := by
  filter_upwards [p.short_eventually] with T hT
  intro _ k₀
  obtain ⟨R,hk⟩ := p.trajectory_exists hT.2 k₀
  obtain ⟨A,q,K,D,hA,hq,hK,hobs⟩ := R.observable_cost γ
  obtain ⟨B,hB,hlaw⟩ := R.grid K D hK
  refine ⟨R.S.k,hk,R.S.steps,B,A,q,K,D,hB,hA,hq,hK,?_⟩
  filter_upwards [hlaw,(level_top N).eventually
    (time_window (K := K) (T := D) (one_le_two.trans hA) hq 1000000)] with n hn ht
  obtain ⟨i,j,hi,hj,hs,hl⟩ := hn
  exact ⟨i,j,hi,hj,hs,fun m hm =>
    ⟨hl m hm,hobs m i j (hi.le.trans hm) hj hs.large hs.separated (ht _ _ hs)⟩⟩

end PhysicalParameters
end KS
