import KSRefinement.SegmentStart

/-!
# Deterministic tracking of every coupled draw

The frame and the permissible parent gap depend only on the already
constructed segment. The extension works simultaneously for every
draw and every fine representative meeting the replay identities.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
open Box Transport
variable {N T n i j l : ℕ} [NeZero N] [NeZero T]
    {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
    {R : Route N T n S.k} {c ρ D C : ℝ} {H : RecoveryBounds N A hA ρ c}
    {b : Budget hA S.k ρ H.L D} {x : R.Inputs} {E : Set R.Inputs}
    {F : Set (States N T n)} {U : States N T (R.L (j+1)).i}

theorem segment_advance (hj : j < R.J) (hD : b.threshold N H.d₀ ≤ R.final)
    (hp : R.segmentPath hA ρ H.L D (j+1) U x) (E : Set R.Inputs) :
    R.Advance H (E ∪ R.overflow) (R.segmentPath hA ρ H.L D) j hj U x := by
  obtain ⟨u,a,hv⟩ := hp
  obtain ⟨⟨g,hg,he⟩,_⟩ := hv.current hj
  obtain ⟨hb,hd⟩ := b.ready hD
  have ha := a.parent hj hb
  let v := R.spacing (j+1) • u (j+1)
  have hv' : ‖v‖ < H.d₀/3 := scaled_small (scales hj.le) (parentCost_nonneg _ b.nonneg)
    (div_pos H.small (by norm_num)) hd (by rw [R.limit_power]; exact (ha.rescale hj).1)
  refine ⟨g,hg,fromAngles v,he,3*‖v‖,by positivity,by linarith only [hv'],fromAngles_gap v,?_⟩
  intro _ z x' hx w hw _ V hf hW
  have hl : R.Limited j (Function.update x ⟨j,hj⟩ z) := limited_of_viable hx
  have hw' : R.Coupled H.L ρ j (u (j+1)) z w := hw
  have hc := ha.joint hj b.cost b.positive (limited_update hj hl) hw'
  have hs := hc.small hj.le (lt_min b.control.radius zero_lt_one) hb.chart
  have hV := successor_represents (V := V) hj (b.control.step hj)
    (hs.trans_le (min_le_left ..)) hg hW
  exact ⟨_,a.extend hj hl hw',hv.extend hj hf hV⟩

/-- Deterministic comparison on paths with the T3 estimate. -/
def Tests {k : ℕ} (P : Route N T n k) (hA : A.Regular) (ρ D C : ℝ)
    (E : Set P.Inputs) (F : Set (States N T n)) : Prop :=
  ∀ x ∉ E, ∀ u : P.Fields, P.Controlled hA ρ D C u x →
    ∀ V : States N T (P.L 0).i, P.RepresentsSegment 0 V u → P.home V ∉ F

theorem segment_tracking (hD : b.threshold N H.d₀ ≤ R.final)
    (h : R.Tests hA ρ D (b.residual N) E F) :
    ∃ B : R.Tracking H (E ∪ R.overflow) F, B.starts D := by
  refine ⟨⟨R.segmentPath hA ρ H.L D,fun _ hj _ _ _ hp _ => segment_advance hj hD hp E,?_⟩,
    fun _ hV x _ => initial_segment hA ρ H.L hV x⟩
  rintro V x ⟨u,a,hv⟩ hx
  exact h x (fun he => hx (Or.inl he)) u (a.controlled (b.ready hD).1) V hv

end KS.Tile.Route
