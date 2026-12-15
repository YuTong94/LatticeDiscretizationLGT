import KSRefinement.InitialConnection
import KSRefinement.PhysicalTrajectory

/-!
# Small initial connections on the physical replay

The replayed path is supported on the entire retained history.
A single choice of frame at its last grid therefore supplies the
initial connection for all microscopic cutoffs above it.
-/
noncomputable section
namespace KS
open Tile Trial Block MeasureTheory ProbabilityTheory Reconstruction
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k i₀ : ℕ} [NeZero N] [NeZero T]
  {c b C A ρ D q K : ℝ} {M : Model N} {S : Schedule} {F : Interaction S}
  {p : PhysicalParameters N}

omit [NeZero N] [NeZero T] in
theorem Tile.Route.past_support {R : Route N T n k} {d : ℕ → ℝ} {U : States N T n}
    (h : U ∈ R.past d) (hj : j ≤ R.J) :
    R.projectTo j U ∈ support _ _ (d j) := by
  simp only [Route.past,Route.passes,Set.mem_iInter,Finset.mem_range] at h
  exact h j (Nat.lt_succ_of_le hj)

theorem Tile.kept_support {U : States N T n}
    (hi : i ≤ n) (hi' : 5 ≤ i) (hk : 0 < k)
    (h : U ∈ kept N T hi hi' hk c b) :
    Binary.endpoint N T n i U ∈ support _ _ (Tile.width N i c) := by
  let R := Route.canonical N T hi hi' hk
  have ht : (R.L R.J).i = i := Route.last_level hi hk
  have he := Route.past_support (R := R) (d := R.cuts c b) h (le_refl R.J)
  rwa [Route.projectTo,R.cuts_last,ht] at he

theorem Model.replay_kept (h : Rules M T S.k i₀ S.μ ρ F.atRatio c b A)
    (ha : 0 ≤ A) (hi : i ≤ n) (hi' : 5 ≤ i) (h₀ : i₀ ≤ i) :
    ∀ᵐ U ∂M.replay T F ρ c b hi hi', U ∈ kept N T hi hi' S.steps c b := by
  apply (Model.replay_comparison h ha hi hi' h₀).right.ac.ae_le
  change (cond ((M.lattice T).laws n).μ (kept N T hi hi' S.steps c b))
    (kept N T hi hi' S.steps c b)ᶜ = 0
  rw [cond_apply (kept_measurable _ _ _ _ _ _ _),Set.inter_compl_self,measure_empty,mul_zero]

namespace PhysicalParameters.Trajectory
variable (R : p.Trajectory T)

def replayLaw (R : p.Trajectory T) (c : ℝ) (hi : i ≤ n) (hi' : 5 ≤ i) :=
  p.model.replay T R.evolution.F (p.G*p.L) c (R.width c) hi hi'

theorem replay_support (hc : 0 < c) :
    ∃ D : ℝ, ∀ i, D ≤ level N i → ∀ n (hi : i ≤ n) (hi' : 5 ≤ i),
      IsProbabilityMeasure (R.replayLaw c hi hi') ∧
        ∀ᵐ U ∂R.replayLaw c hi hi', U ∈ kept N T hi hi' R.S.steps c (R.width c) := by
  obtain ⟨i₀,A,ha,h⟩ := R.rules hc
  obtain ⟨j,q,y,hq,hf⟩ := R.failure hc
  refine ⟨max y (max (level N j) (level N i₀)),fun i hd n hi hi' => ?_⟩
  obtain ⟨hy,hj,h₀⟩ := (max_le_iff.mp hd).imp id max_le_iff.mp
  have hb := hf i n hi hi' (level_reflect hj) hy
  letI := ((p.model.lattice T).laws n).prob
  have hp := mass_of_rare hq (kept_measurable _ _ _ _ _ _ _) hb
  unfold replayLaw
  exact ⟨Model.replay_prob (M := p.model) (F := R.evolution.F) (ρ := p.G*p.L) hi hi' hp,
    Model.replay_kept (F := R.evolution.F) h ha hi hi' (level_reflect h₀)⟩

theorem replay_initial (hc : 0 < c) :
    ∃ C D : ℝ, 0 < C ∧ ∀ i, D ≤ level N i →
      ∃ G : Selection (N*2^i) (T*2^i), ∀ n (hi : i ≤ n) (hi' : 5 ≤ i),
        IsProbabilityMeasure (R.replayLaw c hi hi') ∧
          ∀ᵐ U ∂R.replayLaw c hi hi', G.Valid (Binary.endpoint N T n i U) C (level N i) := by
  obtain ⟨D,hD⟩ := R.replay_support hc
  obtain ⟨C,d,hC,h⟩ := initial_connection N hc
  refine ⟨C,max D d,hC,fun i hd => ?_⟩
  obtain ⟨hi,hj⟩ := max_le_iff.mp hd
  obtain ⟨G,hG⟩ := h T i hj
  refine ⟨G,fun n hin hi' => ?_⟩
  obtain ⟨hp,hp'⟩ := hD i hi n hin hi'
  exact ⟨hp,hp'.mono (fun _ hu => hG _ (Tile.kept_support hin hi' R.S.steps hu))⟩

end PhysicalParameters.Trajectory
end KS
