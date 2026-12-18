import KSRefinement.HaarAnnulus

/-!
# Agreement of the two polar densities on small boxes

Compute the volume of the same set by Euclidean change of variables
and by averaging directions. The angular radius can tend to zero while
the density in the original chart of radius d remains fixed.
-/
noncomputable section
namespace KS.Cube.Polar
open Wilson Axial Hamiltonian MeasureTheory Set Metric
open scoped Classical ENNReal
set_option synthInstance.maxSize 2048

local instance boxMeasurable : MeasurableSpace Q := borel Q
local instance boxBorel : BorelSpace Q := ⟨rfl⟩

open Real

variable {d ρ a b : ℝ} {I : Set ℝ}

theorem injective (h : LinkBox ρ) (hI : I ⊆ Ioi 0) :
    InjOn chart (I ×ˢ ball 0 ρ) := by
  intro z hz w hw he
  have hp : z.1 • (rotate z.2 : Q) = w.1 • (rotate w.2 : Q) := coord_injective he
  have hr : z.1 = w.1 := by
    rw [← radial_norm (hI hz.1) (rotate z.2),hp,radial_norm (hI hw.1)]
  refine Prod.ext hr ?_
  rw [hr] at hp
  have hu : rotate z.2 = rotate w.2 :=
    Subtype.ext (smul_right_injective Q (ne_of_gt (hI hw.1)) hp)
  rw [← h.inverse _ (mem_ball_zero_iff.mp hz.2),hu,h.inverse _ (mem_ball_zero_iff.mp hw.2)]

theorem preimage_box (h : LinkBox ρ) (I : Set ℝ) :
    coords ⁻¹' (chart '' (I ×ˢ ball 0 ρ)) = wedge I (patch ρ) := by
  rw [h.patch_eq]
  ext q
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z.1,hz.1,rotate z.2,⟨_,hz.2,rfl⟩,coord_injective he⟩
  rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨(r,x),⟨hr,hx⟩,rfl⟩

theorem box_volume (h : LinkBox ρ) (hI : I ⊆ Ioi 0) (hm : MeasurableSet I) :
    (∫ z in I ×ˢ ball 0 ρ, jac z) = linkHaar.real (patch ρ) * volume.real (shell I) := by
  have hs := hm.prod (measurableSet_ball (x := (0 : Color)) (ε := ρ))
  have hd : ∀ z ∈ I ×ˢ ball (0 : Color) ρ,
      HasFDerivWithinAt chart (fderiv ℝ chart z) (I ×ˢ ball 0 ρ) z :=
    fun z _ => (smooth.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have he := injective h hI
  have hp := measurable_image_of_fderivWithin hs hd he
  have hw : MeasurableSet (wedge I (patch ρ)) := by
    rw [← preimage_box h]
    exact coords.continuous.measurable hp
  have hv := coord_volume.measure_preimage hp.nullMeasurableSet
  rw [preimage_box h,wedge_volume hI hm hw] at hv
  have : (volume : Measure Space).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Color)).IsAddHaarMeasure)
  have ht := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd he (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at ht
  rw [← show volume.real (chart '' (I ×ˢ ball 0 ρ)) = ∫ z in I ×ˢ ball 0 ρ, jac z from ht,
    Measure.real_def,← hv,ENNReal.toReal_mul]
  rfl

def density (d : ℝ) (z : Space) := 2*π^2*z.1^3 * haarJac d z.2

theorem continuous_density (d : ℝ) : Continuous (density d) :=
  (continuous_const.mul (continuous_fst.pow 3)).mul
    ((haarJac_smooth d 0).continuous.comp continuous_snd)

theorem box_integrals (h : LinkBox d) (hr : 0 < ρ) (hle : ρ ≤ d) (ha : 0 < a) (hab : a ≤ b) :
    (∫ z in Ioc a b ×ˢ ball 0 ρ, jac z) = ∫ z in Ioc a b ×ˢ ball 0 ρ, density d z := by
  have hi : Ioc a b ⊆ Ioi 0 := fun _ hx => ha.trans hx.1
  rw [box_volume (subbox h hr hle) hi measurableSet_Ioc,angular_mass h hle,shell_mass ha hab,mul_comm]
  exact (setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun r => 2*π^2*r^3) (haarJac d) (Ioc a b) (ball 0 ρ)).symm

end KS.Cube.Polar
