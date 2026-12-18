import KSRefinement.SelectedLawGauge

/-!
# A draw in the newly chosen coarse frame

The cost stays unchanged under reinsertion of tree links. The output
of the measured kernel is changed by a gauge at fine resolution.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube Wilson MeasureTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}
  {b c ε t : ℝ}
local notation "Φ" => sourceSpin N T k g

open ProbabilityTheory Set Reconstruction Shell
variable {z Δ : ℝ}

theorem tv_image {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : X → Y} (hf : Measurable f) :
    Comparison.tv (μ.map f) (ν.map f) ≤ Comparison.tv μ ν := by
  apply Comparison.tv_le
  intro E he
  rw [measureReal_def,measureReal_def,Measure.map_apply hf he,Measure.map_apply hf he]
  exact Comparison.event_le_tv _ _ (hf he)

def restoration (Q : ShellChart A k) (m : ℕ) (U : SpaceTime N T) :=
  inserted N T k ∘ Q.reconstruct m U

def Restored (Q : ShellChart A k) (m : ℕ) (W : SpaceTime N T) (t z Δ : ℝ)
    (ν : Measure (SpaceTime (N*2^k) (T*2^k))) :=
  ∃ F : Row (Source N T k) → Row (Source N T k), Measurable F ∧
    Comparison.tv ν ((normals _).map (Q.restoration m W ∘ F)) ≤ clipFee (Source N T k) z t ∧
    (∀ x, ‖F x - √t • x‖ ≤ Δ) ∧
    ∀ x ∈ Shell.box _ (Shell.cutoff z t), F x ∈ Shell.box _ (Shell.radius z t)

theorem reconstruct_measurable (h : Q.near U) (m : ℕ) :
    Measurable (Q.reconstruct m U) :=
  ((linksAt_continuous _).comp (Q.free_smooth h m 1).continuous).measurable

theorem restoration_measurable (h : Q.near U) (m : ℕ) :
    Measurable (Q.restoration m U) :=
  inserted_measurable.comp (reconstruct_measurable h m)

theorem GaugePair.transfer (h : Q.GaugePair m U W g b c ε)
    {X : Type} [MeasurableSpace X] {ν : Measure X} {r : X → Fine N T k → SU2}
    (hr : Measurable r) (hv : 0 < (Q.freeLaw m U b t).real univ →
      ν.map r = cond (Q.freeLaw m U b t) univ)
    (hd : Q.Draw m W b t z Δ) :
    Q.Restored m W t z Δ (ν.map (carried N T k g ∘ r)) := by
  obtain ⟨hp,F,hF,hv',h₁,h₂⟩ := hd
  have hu : 0 < (Q.freeLaw m U b t).real univ := by
    rwa [measureReal_def,← h.total]
  have hm := ENNReal.toReal_pos_iff.mp hp
  let : IsFiniteMeasure (Q.freeLaw m W b t) := ⟨hm.2⟩
  let := cond_isProbabilityMeasure hm.1.ne'
  have hf := (reconstruct_measurable h.left.right m).comp hF
  let := (Measure.isProbabilityMeasure_map_iff (μ := normals _) hf.aemeasurable).2 inferInstance
  refine ⟨F,hF,?_,h₁,h₂⟩
  rw [← Measure.map_map carried_measurable hr,hv hu,← h.normalized,restoration,
    Function.comp_assoc,← Measure.map_map inserted_measurable hf]
  exact (tv_image inserted_measurable).trans hv'

end KS.Tile.ShellChart
