import KSRefinement.GaugeAngle
import KSRefinement.LinkJacobian

/-!
# A measurable choice of a small representative

On a finite torus the strict link inequalities specify an open set
of gauges. Select the first member of a dense sequence that satisfies
them. No measurability of the earlier cell-by-cell construction is needed.
-/
noncomputable section
namespace KS.Reconstruction
open Wilson Cover Axial KS.Grid MeasureTheory Real Filter Topology
open scoped Classical
set_option synthInstance.maxSize 2048
variable {N T n i j k : ℕ} [NeZero N] [NeZero T] {c b C B A d δ r z : ℝ}

open TopologicalSpace

theorem open_selection {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [SeparableSpace Y] [Nonempty Y]
    (p : X → Y → Prop) (hm : ∀ y, MeasurableSet {x | p x y})
    (ho : ∀ x, IsOpen {y | p x y}) {s : Set X} (hs : MeasurableSet s)
    (hp : ∀ x ∈ s, ∃ y, p x y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x ∈ s, p x (f x) := by
  let q := fun x n => x ∉ s ∨ p x (denseSeq Y n)
  have hq (x : X) : ∃ n, q x n := by
    by_cases hx : x ∈ s
    · obtain ⟨i,hi⟩ := (denseRange_denseSeq Y).exists_mem_open (ho x) (hp x hx)
      exact ⟨i,Or.inr hi⟩
    exact ⟨0,Or.inl hx⟩
  have hh (n : ℕ) : MeasurableSet {x | q x n} := hs.compl.union (hm _)
  exact ⟨fun x => denseSeq Y (Nat.find (hq x)),
    (measurable_of_countable _).comp (measurable_find hq hh),
    fun x hx => (Nat.find_spec (hq x)).resolve_left (not_not.mpr hx)⟩

omit [NeZero N] [NeZero T] in
theorem continuous_frames :
    Continuous (fun p : Frames N T × SpaceTime N T => spacetimeGauge p.1 p.2) := by
  unfold spacetimeGauge Wilson.gauge
  fun_prop

def within (r : ℝ) (U : SpaceTime N T) : Prop :=
  ∀ x : Point N T, ∀ i, gap (oriented U x i) < r

theorem open_within (r : ℝ) :
    IsOpen {U : SpaceTime N T | within r U} := by
  simp only [within,Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun i => ?_
  exact isOpen_lt (Cube.continuous_gap.comp
    ((continuous_apply i).comp ((continuous_apply x).comp continuous_oriented))) continuous_const

theorem within_iff {U : SpaceTime N T} : within r U ↔ ∀ e, gap (lift U e) < r := by
  refine ⟨fun h e => h _ _,fun h x i => ?_⟩
  simpa only [lift,project_site] using h (site x,i)

theorem choose_frame {s : Set (SpaceTime N T)} (hs : MeasurableSet s)
    (h : ∀ U ∈ s, ∃ g, Period N T g ∧ ∀ e, gap (Axial.gauge g (lift U) e) < r) :
    ∃ G : SpaceTime N T → Frames N T, Measurable G ∧
      ∀ U ∈ s, ∀ e, gap (lift (spacetimeGauge (G U) U) e) < r := by
  let p (U : SpaceTime N T) (g : Frames N T) := within r (spacetimeGauge g U)
  have hm (g) : MeasurableSet {U | p U g} := by
    exact ((open_within r).preimage (continuous_frames.comp
      (continuous_const.prodMk continuous_id'))).measurableSet
  have ho (U) : IsOpen {g | p U g} :=
    (open_within r).preimage (continuous_frames.comp (continuous_id'.prodMk continuous_const))
  have hp (U) (hu : U ∈ s) : ∃ g, p U g := by
    obtain ⟨g,hg,hg'⟩ := h U hu
    refine ⟨KS.Grid.restrict N T g,within_iff.mpr ?_⟩
    rwa [lift_gauge,extend_restrict hg]
  obtain ⟨G,hG,h₁⟩ := open_selection p hm ho hs hp
  exact ⟨G,hG,fun U hU => within_iff.mp (h₁ U hU)⟩

end KS.Reconstruction
