import KSRefinement.RecoveryRoute

/-!
# Physical replay with the initial frame and every conditional draw

One terminal selection works for all finer cutoffs. Every grouped
step admits the distributional comparison under all admissible
changes of the instantaneous coarse frame.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {p : PhysicalParameters N} (R : p.Trajectory T)

abbrev Bounds (c : ℝ) :=
  RecoveryBounds N R.evolution.F R.evolution.regular (p.G*p.L) c

theorem replay_draws (hc : 0 < c) :
    ∃ H : R.Bounds c, ∃ C D : ℝ, 0 < C ∧ ∀ i, D ≤ level N i →
      ∃ G : Selection (N*2^i) (T*2^i), ∀ n (hi : i ≤ n) (hi' : 5 ≤ i),
        let P := Route.canonical N T hi hi' R.S.steps
        IsProbabilityMeasure (R.replayLaw c hi hi') ∧
          ∀ᵐ U ∂R.replayLaw c hi hi',
            G.Valid (Binary.endpoint N T n i U) C (level N i) ∧
            ∀ j, ∀ hj : j+1 ≤ P.J, P.Recovered (S := R.S.withWeight R.evolution.positive R.evolution.smaller)
              (A := R.evolution.F) H j hj (P.projectTo (j+1) U) := by
  obtain ⟨H⟩ := recovery_bounds N R.evolution.regular R.evolution.matched.invariant
    R.sufficient (mul_pos p.coupling_pos p.length_pos) hc
  obtain ⟨C,D,hC,hd⟩ := R.replay_initial hc
  obtain ⟨i₀,A,ha,h⟩ := R.rules hc
  refine ⟨H,C,max D (level N (max H.first i₀)),hC,?_⟩
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := max_le_iff.mp hi
  obtain ⟨he,h₀⟩ := max_le_iff.mp (level_reflect hi₂)
  obtain ⟨G,hG⟩ := hd i hi₁
  refine ⟨G,?_⟩
  intro n hin hi' P
  letI := ((p.model.lattice T).laws n).prob
  have ht : (P.L P.J).i = i := Route.last_level hin R.S.steps
  have hf := Route.canonical_full N T hin hi' R.S.steps
  have hs := h.steps P hf (h₀.trans_eq ht.symm)
  obtain ⟨hp,hu⟩ := hG n hin hi'
  exact ⟨hp,hu.and (Route.Steps.recovered H hs ha hf (he.trans_eq ht.symm))⟩

end KS.PhysicalParameters.Trajectory
