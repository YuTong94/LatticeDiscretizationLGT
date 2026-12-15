import KSRefinement.ColorVolume
import KSRefinement.YMProductDensity
import KSRefinement.LinkReflection

/-!
# A product of translated exponential charts

The link density is the one computed from normalized Haar measure.
The product identity uses the finite product-density proof adapted in
YMProductDensity. The radius is independent of the size of the array.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric
open scoped ENNReal

variable {I : Type} [Fintype I] {d : ℝ}

def arrayPatch (d : ℝ) (B : I → SU2) := univ.pi (fun i => linkPatch d (B i))

def linksAt (B : I → SU2) (x : I × Fin 3 → ℝ) : I → SU2 :=
  fun i => rotate (colors x i) * B i

def arrayJac (d : ℝ) (x : I × Fin 3 → ℝ) := ∏ i, haarJac d (colors x i)

theorem arrayPatch_open (d : ℝ) (B : I → SU2) : IsOpen (arrayPatch d B) :=
  isOpen_set_pi Set.finite_univ fun i _ => linkPatch_open d (B i)

omit [Fintype I] in
theorem linksAt_continuous (B : I → SU2) : Continuous (linksAt B) :=
  continuous_pi fun i => (continuous_rotate.comp
    ((continuous_apply i).comp (colors_continuous I))).mul continuous_const

theorem arrayJac_smooth (d : ℝ) (n : ℕ) : ContDiff ℝ n (arrayJac (I := I) d) :=
  contDiff_prod fun i _ => (haarJac_smooth d n).comp (colors_smooth n i)

theorem arrayJac_zero (d : ℝ) : arrayJac d (0 : I × Fin 3 → ℝ) =
    linkScale d ^ Fintype.card I := by
  simp [arrayJac,show colors (0 : I × Fin 3 → ℝ) = 0 from rfl]

namespace LinkBox
variable (h : LinkBox d)
include h

theorem array_pos {x : I × Fin 3 → ℝ} (hx : ‖x‖ < d) : 0 < arrayJac d x :=
  Finset.prod_pos fun i _ => h.jac_pos ((colors_norm_lt h.pos).mp hx i)

theorem array_log {x : I × Fin 3 → ℝ} (hx : ‖x‖ < d) (n : ℕ) :
    ContDiffAt ℝ n (fun y : I × Fin 3 → ℝ => -Real.log (arrayJac d y)) x :=
  ((arrayJac_smooth d n).contDiffAt.log (h.array_pos hx).ne').neg

theorem links_mem (B : I → SU2) {x : I × Fin 3 → ℝ} (hx : ‖x‖ < d) :
    linksAt B x ∈ arrayPatch d B := by
  intro i _
  change rotate (colors x i) * B i * (B i)⁻¹ ∈ patch d
  rw [mul_inv_cancel_right]
  exact h.mem_patch ((colors_norm_lt h.pos).mp hx i)

theorem product_measure (B : I → SU2) :
    MeasurePreserving (fun x : I → Color => fun i => rotate (x i) * B i)
      (Measure.pi fun _ => linkMeasure d)
      ((RP.Cut.law I).restrict (arrayPatch d B)) := by
  rw [RP.Cut.law,arrayPatch,Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (f := fun i x => rotate x * B i) (fun i => h.translated (B i))

omit h in
theorem product_density (I : Type) [Fintype I] :
    Measure.pi (fun _ : I => linkMeasure d) =
      (Measure.pi (fun _ => volume.restrict (ball 0 d))).withDensity
        (fun x : I → Color => ∏ i, ENNReal.ofReal (haarJac d (x i))) := by
  exact (ProductLaw.piDensity (fun _ : I => volume.restrict (ball (0 : Color) d))
    (fun _ x => ENNReal.ofReal (haarJac d x))
    (fun _ => (haarJac_smooth d 0).continuous.measurable.ennreal_ofReal)).symm

theorem array_integral (B : I → SU2) {U : (I → SU2) → ℝ≥0∞} (hu : Measurable U) :
    (∫⁻ u in arrayPatch d B, U u ∂RP.Cut.law I) =
      ∫⁻ x in ball 0 d, ENNReal.ofReal (arrayJac d x) * U (linksAt B x) := by
  have hp := h.product_measure B
  let j (x : I → Color) := ∏ i, ENNReal.ofReal (haarJac d (x i))
  have hj : Measurable j := by
    exact Finset.measurable_prod _ fun i _ =>
      ((haarJac_smooth d 0).continuous.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  have hc := colors_volume (I := I) h.pos
  let V : (I → Color) → ℝ≥0∞ := fun x => U (fun i => rotate (x i) * B i)
  have hv : Measurable V := hu.comp hp.measurable
  rw [← hp.lintegral_comp hu,product_density,
    lintegral_withDensity_eq_lintegral_mul _ hj hv]
  simp only [Pi.mul_apply]
  rw [← hc.lintegral_comp (hj.mul hv)]
  refine setLIntegral_congr_fun measurableSet_ball (Filter.Eventually.of_forall fun x hx => ?_)
  have ha := (colors_norm_lt h.pos).mp (mem_ball_zero_iff.mp hx)
  rw [arrayJac,ENNReal.ofReal_prod_of_nonneg (fun i _ => (h.jac_pos (ha i)).le)]
  rfl

end LinkBox
end KS.Cube
