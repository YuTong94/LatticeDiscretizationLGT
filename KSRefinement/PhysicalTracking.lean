import KSRefinement.TrackingTail

/-!
# Charging all conditional and coordinate tails on a physical replay

The remaining comparison uses only a measurable event of a product
of unrestricted normals and deterministic implications.
-/
noncomputable section
namespace KS.PhysicalParameters.Trajectory
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c : ℝ}
  {p : PhysicalParameters N} (R : p.Trajectory T)

def canonical (R : p.Trajectory T) (hi : i ≤ n) (hi' : 5 ≤ i) :=
  Route.canonical N T hi hi' R.S.steps

abbrev Tracks (H : R.Bounds c) (hi : i ≤ n) (hi' : 5 ≤ i)
    (E : Set (R.canonical hi hi').Inputs) (D : Set (States N T n)) :=
  Route.Tracking (S := R.S.withWeight R.evolution.positive R.evolution.smaller)
    (A := R.evolution.F) (R.canonical hi hi') H (E ∪ (R.canonical hi hi').overflow) D

theorem tracking_bound (hc : 0 < c) (H : R.Bounds c) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ D : ℝ, ∀ n i (hi : i ≤ n) (hi' : 5 ≤ i), D ≤ level N i →
      let P := R.canonical hi hi'
      ∀ (E : Set P.Inputs) (F : Set (States N T n)), MeasurableSet E → MeasurableSet F →
      ∀ A : R.Tracks H hi hi' E F, A.starts C →
        (R.replayLaw c hi hi').real F ≤ P.joint.real E + 2*rare q (level N i) := by
  obtain ⟨C,D,hC,hG⟩ := initial_connection N hc
  obtain ⟨i₀,A,ha,h⟩ := R.rules hc
  obtain ⟨j,q₀,y,hq₀,hf⟩ := R.failure hc
  refine ⟨C,hC,fun q => ⟨max (max D y) (max (level N (max j (max i₀ H.first)))
    (Route.lossThreshold N T (p.G*p.L) H.z q)),?_⟩⟩
  intro n i hi hi' hd P E F hE hF B hB
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  obtain ⟨hD,hy⟩ := max_le_iff.mp h₁
  obtain ⟨hl,hz⟩ := max_le_iff.mp h₂
  obtain ⟨hj,hl'⟩ := max_le_iff.mp (level_reflect hl)
  obtain ⟨h₀,hi₁⟩ := max_le_iff.mp hl'
  letI := ((p.model.lattice T).laws n).prob
  have ht : (P.L P.J).i = i := Route.last_level hi R.S.steps
  have he : P.final = level N i := congrArg (level N) ht
  have hm := Route.canonical_full N T hi hi' R.S.steps
  have hs := h.steps P hm (h₀.trans_eq ht.symm)
  have hp := mass_of_rare hq₀ (kept_measurable _ _ _ _ _ _ _) (hf i n hi hi' hj hy)
  obtain ⟨G,hg⟩ := hG T (P.L P.J).i (hD.trans_eq he.symm)
  rw [← he]
  exact B.tail hs ha hm (hi₁.trans_eq ht.symm) hF hE hp hB
    (fun U hU => ⟨G,hg U hU⟩) (mul_pos p.coupling_pos p.length_pos) (hz.trans_eq he.symm)

end KS.PhysicalParameters.Trajectory
