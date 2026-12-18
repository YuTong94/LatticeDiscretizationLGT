import KSRefinement.LinkOverlap

/-!
# Normalizing the invariant link volume

Averaging an overlap over right translations compares its coordinate
volume with normalized Haar measure. The normalization is one positive
real constant independent of the translated patch.
-/
noncomputable section
namespace KS.Cube
open Wilson MeasureTheory Set Metric
open scoped ENNReal

def linkMass (d : ℝ) (A : Set SU2) :=
  ∫⁻ x in pullSet d A, ENNReal.ofReal (linkJac x)

variable {d : ℝ} {A B : Set SU2}

theorem average_overlap (d : ℝ) (A : Set SU2) (hb : MeasurableSet B) :
    (∫⁻ g, ∫⁻ x in overlap d A B g, ENNReal.ofReal (linkJac x) ∂volume ∂linkHaar) =
      linkMass d A * linkHaar B := by
  let F (g : SU2) (x : Color) := ((fun y => rotate y * g) ⁻¹' B).indicator
    (fun y => ENNReal.ofReal (linkJac y)) x
  have hf : Measurable (Function.uncurry F) := by
    let S := (fun p : SU2 × Color => rotate p.2 * p.1) ⁻¹' B
    have hm : MeasurableSet S :=
      ((continuous_rotate.comp continuous_snd).mul continuous_fst).measurable hb
    have he : Function.uncurry F =
        S.indicator (fun p => ENNReal.ofReal (linkJac p.2)) := by
      funext p
      by_cases hp : rotate p.2 * p.1 ∈ B <;> simp [Function.uncurry,F,S,hp]
    rw [he]
    exact (((linkJac_smooth 0).continuous.measurable.comp measurable_snd).ennreal_ofReal).indicator hm
  have he (g : SU2) :
      (∫⁻ x in overlap d A B g, ENNReal.ofReal (linkJac x)) = ∫⁻ x in pullSet d A, F g x := by
    unfold F overlap
    rw [setLIntegral_indicator ((continuous_rotate.fun_mul continuous_const).measurable hb),inter_comm]
  simp_rw [he]
  rw [lintegral_lintegral_swap hf.aemeasurable,linkMass,← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  apply lintegral_congr
  intro x
  have he' : (fun g => F g x) =
      ((fun g => rotate x * g) ⁻¹' B).indicator (fun _ => ENNReal.ofReal (linkJac x)) := by
    funext g
    by_cases he : rotate x * g ∈ B <;> simp [F,he]
  rw [he',lintegral_indicator_const (measurable_const_mul _ hb),
    measure_preimage_mul]

namespace LinkBox
variable (h : LinkBox d)
include h

theorem ratio (ha : MeasurableSet A) (hb : MeasurableSet B)
    (ha' : A ⊆ patch d) (hb' : B ⊆ patch d) :
    linkMass d A * linkHaar B = linkMass d B * linkHaar A := by
  rw [← average_overlap d A hb,← average_overlap d B ha]
  simp_rw [h.invariant ha hb ha' hb']
  exact lintegral_inv_eq_self (μ := linkHaar) (fun g =>
    ∫⁻ x in overlap d B A g, ENNReal.ofReal (linkJac x))

theorem pull_patch : pullSet d (patch d) = ball 0 d :=
  inter_eq_self_of_subset_left fun _ hx => h.mem_patch (mem_ball_zero_iff.mp hx)

theorem mass_positive : 0 < linkMass d (patch d) := by
  rw [linkMass,h.pull_patch]
  have he : 0 < (∫⁻ _ : Color in ball 0 d, ENNReal.ofReal (1/2)) := by
    rw [setLIntegral_const]
    exact ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))
      (Metric.measure_ball_pos volume _ h.pos).ne'
  exact he.trans_le (setLIntegral_mono' measurableSet_ball fun _ hx =>
    ENNReal.ofReal_le_ofReal (h.lower _ (mem_ball_zero_iff.mp hx)).le)

theorem mass_finite : linkMass d (patch d) < ⊤ := by
  rw [linkMass,h.pull_patch]
  have he : (∫⁻ _ : Color in ball 0 d, ENNReal.ofReal 2) < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun _ hx =>
    ENNReal.ofReal_le_ofReal (h.upper _ (mem_ball_zero_iff.mp hx)).le) he

theorem patch_pos : 0 < linkHaar (patch d) := by
  let := probability_haar linkHaar
  exact (open_patch d).measure_pos linkHaar ⟨1,h.one_mem⟩

end LinkBox
end KS.Cube
