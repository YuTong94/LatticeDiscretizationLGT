import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Evaluating a local density at a moving center

Each calculation uses fixed coordinates on an open neighborhood.
Continuity and positivity of the reference measure give equality
at every point of an overlap. A countable subcover then gives a
single measure identity. No measurable selection of chart data is
required.
-/
noncomputable section
namespace KS
open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ ν : Measure Y} {s u : Set Y} {f g : Y → ℝ≥0∞}

structure PatchDensity (μ ν : Measure Y) (s : Set Y) (f : Y → ℝ≥0∞) : Prop where
  domain : IsOpen s
  continuous : ContinuousOn f s
  event : ∀ e, MeasurableSet e → e ⊆ s → μ e = ∫⁻ y in e, f y ∂ν

namespace PatchDensity

theorem restrict (h : PatchDensity μ ν s f) :
    μ.restrict s = (ν.withDensity f).restrict s := by
  ext1 e he
  rw [Measure.restrict_apply he,Measure.restrict_apply he,
    withDensity_apply _ (he.inter h.domain.measurableSet)]
  exact h.event _ (he.inter h.domain.measurableSet) inter_subset_right

omit [BorelSpace Y] in
theorem agree (h : PatchDensity μ ν s f) (he : EqOn g f s) : PatchDensity μ ν s g := by
  refine ⟨h.domain,h.continuous.congr he,fun e hm hs => ?_⟩
  rw [h.event e hm hs]
  exact setLIntegral_congr_fun hm (Filter.Eventually.of_forall fun _ hy => (he (hs hy)).symm)

variable [ν.IsOpenPosMeasure] [SigmaFinite ν]

theorem overlap (h : PatchDensity μ ν s f) (k : PatchDensity μ ν u g) : EqOn f g (s ∩ u) := by
  have ho := h.domain.inter k.domain
  have hf := h.continuous.mono (inter_subset_left (s := s) (t := u))
  have hg := k.continuous.mono (inter_subset_right (s := s) (t := u))
  refine Measure.eqOn_open_of_ae_eq (μ := ν) ?_ ho hf hg
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hf.aemeasurable ho.measurableSet) (hg.aemeasurable ho.measurableSet) ?_
  intro e he _
  rw [Measure.restrict_restrict he]
  exact (h.event _ (he.inter ho.measurableSet) (fun _ hx => hx.2.1)).symm.trans
    (k.event _ (he.inter ho.measurableSet) (fun _ hx => hx.2.2))

theorem glue [SecondCountableTopology Y] (hs : IsOpen s)
    (h : ∀ y ∈ s, ∃ u g, y ∈ u ∧ PatchDensity μ ν u g ∧ f y = g y) :
    PatchDensity μ ν s f := by
  choose U G hU hP he using fun i : s => h i i.2
  have heq (i : s) : EqOn f (G i) (s ∩ U i) := by
    intro y hy
    exact (he ⟨y,hy.1⟩).trans
      (((hP ⟨y,hy.1⟩).overlap (hP i)) ⟨hU ⟨y,hy.1⟩,hy.2⟩)
  have hcon : ContinuousOn f s := by
    apply continuousOn_of_locally_continuousOn
    intro y hy
    let i : s := ⟨y,hy⟩
    exact ⟨U i,(hP i).domain,hU i,(hP i).continuous.congr_mono (heq i) inter_subset_right⟩
  let A (i : s) := s ∩ U i
  have hm (i : s) : PatchDensity μ ν (A i) f := by
    refine PatchDensity.agree (f := G i) ?_ (heq i)
    exact ⟨hs.inter (hP i).domain,(hP i).continuous.mono inter_subset_right,
      fun e he' hin => (hP i).event e he' (hin.trans inter_subset_right)⟩
  have hc : ⋃ i, A i = s := by
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) fun y hy => ?_
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hy,hU ⟨y,hy⟩⟩
  obtain ⟨J,hJ,hj⟩ := isOpen_iUnion_countable A fun i => (hm i).domain
  have hr : μ.restrict s = (ν.withDensity f).restrict s := by
    rw [← hj.trans hc]
    exact (Measure.restrict_biUnion_congr hJ).mpr fun i _ => (hm i).restrict
  refine ⟨hs,hcon,fun e ht hin => ?_⟩
  rw [← μ.restrict_eq_self hin,hr,Measure.restrict_eq_self _ hin,withDensity_apply _ ht]

end PatchDensity
end KS
