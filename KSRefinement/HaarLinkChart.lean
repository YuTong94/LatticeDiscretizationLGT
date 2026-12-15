import KSRefinement.LocalHaarVolume

/-!
# The exponential link chart with its normalized Haar density

Translations of a reference link have the same smooth density.
We specify equality of measures, so the formula holds for all events.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric
open scoped ENNReal

def linkScale (d : ℝ) := (linkHaar (patch d) / linkMass d (patch d)).toReal

def haarJac (d : ℝ) (x : Color) := linkScale d * linkJac x

def linkMeasure (d : ℝ) :=
  (volume.restrict (ball (0 : Color) d)).withDensity fun x => ENNReal.ofReal (haarJac d x)

def linkPatch (d : ℝ) (g : SU2) := (fun u => u * g⁻¹) ⁻¹' patch d

theorem linkPatch_open (d : ℝ) (g : SU2) : IsOpen (linkPatch d g) :=
  (open_patch d).preimage (continuous_id.mul continuous_const)

theorem haarJac_smooth (d : ℝ) (n : ℕ) : ContDiff ℝ n (haarJac d) :=
  contDiff_const.mul (linkJac_smooth n)

@[simp] theorem haarJac_zero (d : ℝ) : haarJac d 0 = linkScale d := by simp [haarJac]

variable {d : ℝ} {A : Set SU2}

namespace LinkBox
variable (h : LinkBox d)
include h

theorem scale_pos : 0 < linkScale d :=
  ENNReal.toReal_pos (ENNReal.div_pos h.patch_pos.ne' h.mass_finite.ne).ne'
    (ENNReal.div_lt_top (measure_ne_top _ _) h.mass_positive.ne').ne

theorem jac_pos {x : Color} (hx : ‖x‖ < d) : 0 < haarJac d x :=
  mul_pos h.scale_pos (h.positive hx)

theorem log_smooth {x : Color} (hx : ‖x‖ < d) (n : ℕ) :
    ContDiffAt ℝ n (fun y => -Real.log (haarJac d y)) x :=
  ((haarJac_smooth d n).contDiffAt.log (h.jac_pos hx).ne').neg

theorem mass_eq (ha : MeasurableSet A) (ha' : A ⊆ patch d) :
    ENNReal.ofReal (linkScale d) * linkMass d A = linkHaar A := by
  have hm := h.mass_positive.ne'
  have hf := h.mass_finite.ne
  rw [linkScale,ENNReal.ofReal_toReal (ENNReal.div_lt_top (measure_ne_top _ _) hm).ne]
  apply (ENNReal.mul_right_inj hm hf).mp
  rw [← mul_assoc,ENNReal.mul_div_cancel hm hf,mul_comm]
  exact h.ratio ha (open_patch d).measurableSet ha' (Subset.refl _)

theorem local_measure (ha : MeasurableSet A) :
    linkMeasure d (rotate ⁻¹' A) = linkHaar (A ∩ patch d) := by
  have he : pullSet d (A ∩ patch d) = rotate ⁻¹' A ∩ ball 0 d := by
    ext x
    exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx =>
      ⟨hx.2,hx.1,h.mem_patch (mem_ball_zero_iff.mp hx.2)⟩⟩
  rw [← h.mass_eq (ha.inter (open_patch d).measurableSet) inter_subset_right,
    linkMeasure,withDensity_apply _ (continuous_rotate.measurable ha),
    Measure.restrict_restrict (continuous_rotate.measurable ha),linkMass,he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul h.scale_pos.le

theorem haar : MeasurePreserving rotate (linkMeasure d) (linkHaar.restrict (patch d)) := by
  refine ⟨continuous_rotate.measurable,Measure.ext fun A ha => ?_⟩
  rw [Measure.map_apply continuous_rotate.measurable ha,Measure.restrict_apply ha]
  exact h.local_measure ha

theorem translated (g : SU2) : MeasurePreserving (fun x => rotate x * g)
    (linkMeasure d) (linkHaar.restrict (linkPatch d g)) := by
  have hg : Measurable (fun x : SU2 => x * g) := measurable_mul_const g
  have he : (fun x : SU2 => x * g) ⁻¹' linkPatch d g = patch d := by
    ext x
    simp only [linkPatch,mem_preimage,mul_inv_cancel_right]
  refine MeasurePreserving.comp (g := fun x : SU2 => x * g) ⟨hg,?_⟩ h.haar
  rw [← he,← Measure.restrict_map hg (linkPatch_open d g).measurableSet,
    (measurePreserving_mul_right linkHaar g).map_eq]

theorem finite : IsFiniteMeasure (linkMeasure d) := by
  constructor
  have he := h.haar.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  rw [preimage_univ] at he
  exact he.trans_lt (measure_lt_top _ _)

end LinkBox
end KS.Cube
