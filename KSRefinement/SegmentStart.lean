import KSRefinement.SegmentExtension

/-!
# Starting the deterministic path at the selected gauge
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
variable {C B K D s μ L : ℝ} {x : R.Inputs}

open ScalePair
variable {d : ℝ} {u : R.Fields}
variable {b : Budget hA k ρ L D}
open Box Transport
variable {E : Set R.Inputs} {V : States N T (R.L j).i} {U : States N T (R.L (j+1)).i}
  {w z : R.Axes j → ℝ}

theorem selection_represents (V : States N T (R.L j).i)
    (G : Selection (N*2^(R.L j).i) (T*2^(R.L j).i)) (h : G.Valid V D s) :
    R.represents j V (G.connection V) := by
  have he : R.spacing j • G.connection V = G.logs V := by
    rw [Selection.connection,smul_smul,spacing]
    change ((R.side j)⁻¹ * R.side j) • G.logs V = _
    rw [inv_mul_cancel₀ (R.side_pos _).ne',one_smul]
  have hg : fromAngles (G.logs V) = spacetimeGauge (G.pick V) V := fromAngles_read h.1
  rw [represents,he,RepresentsAngles,hg]
  exact ⟨⟨KS.Grid.extend (G.pick V),extend_period _,lift_gauge _ _⟩,rfl⟩

theorem initial_segment (hA : A.Regular) (ρ L : ℝ)
    {V : States N T (R.L R.J).i} (h : R.Initial D V) (x : R.Inputs) :
    R.segmentPath hA ρ L D R.J V x := by
  obtain ⟨G,hG⟩ := h
  let u : R.Fields := Function.update (0 : R.Fields) R.J (G.connection V)
  have hv : u R.J = G.connection V := Function.update_self ..
  refine ⟨u,⟨?_,fun i hi => (not_le.mpr i.isLt hi).elim,
    fun _ hl hi => (not_le.mpr hl hi).elim⟩,?_⟩
  · rw [hv,R.initial_power]
    exact hG.2.2
  intro l hi hl
  have he := le_antisymm hl hi
  subst l
  rw [hv,Binary.endpoint_refl]
  exact selection_represents V G hG

end KS.Tile.Route
