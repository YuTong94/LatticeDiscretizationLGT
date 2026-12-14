import KSRefinement.EnergyDensity

/-!
# Time integration by parts and kinetic coercivity

Curves are continuous on the closed interval. Their primitives have
the prescribed endpoint derivatives from within the interval.
-/

noncomputable section
namespace KS.SlabTime
open Set MeasureTheory Real

def pairing (f g : Curve) := mean (f*g)
def kinetic (f : Curve) := pairing f f

theorem kinetic_nonneg (f : Curve) : 0 ≤ kinetic f := mean_square _

theorem mean_eq (f : Curve) : mean f = ∫ t in (0:ℝ)..1, extend f t := rfl

theorem kinetic_pos {f : Curve} (hf : f ≠ 0) : 0 < kinetic f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (f : Time → ℝ) ≠ (fun _ => 0) by
    intro he
    exact hf (ContinuousMap.ext fun t => congrFun he t))
  rw [kinetic,pairing,mean_eq]
  refine intervalIntegral.integral_pos zero_lt_one (continuous_extend _).continuousOn
    (fun _ _ => mul_self_nonneg _) ⟨x.val,x.property,?_⟩
  rw [extend_mem,ContinuousMap.mul_apply]
  exact mul_self_pos.mpr hx

theorem pairing_comm (f g : Curve) : pairing f g = pairing g f := by rw [pairing,pairing,mul_comm]

theorem pairing_add (f g h : Curve) : pairing (f+g) h = pairing f h + pairing g h := by
  rw [pairing,pairing,pairing,add_mul,mean_add]

theorem pairing_sub (f g h : Curve) : pairing (f-g) h = pairing f h - pairing g h := by
  rw [pairing,pairing,pairing,sub_mul,mean_sub]

theorem pairing_add_right (f g h : Curve) : pairing f (g+h) = pairing f g + pairing f h := by
  rw [pairing,pairing,pairing,mul_add,mean_add]

theorem pairing_sub_right (f g h : Curve) : pairing f (g-h) = pairing f g - pairing f h := by
  rw [pairing,pairing,pairing,mul_sub,mean_sub]

theorem pairing_smul (a : ℝ) (f g : Curve) : pairing (a • f) g = a * pairing f g := by
  rw [pairing,pairing,smul_mul_assoc,mean_smul]

theorem pairing_constant (a : ℝ) (f : Curve) : pairing (constant a) f = a * mean f := by
  rw [pairing,show constant a * f = a • f from rfl,mean_smul]

theorem kinetic_add (f g : Curve) :
    kinetic (f+g) = kinetic f + 2*pairing f g + kinetic g := by
  rw [kinetic,kinetic,kinetic,pairing_add,pairing_add_right,pairing_add_right,pairing_comm g f]
  ring

theorem kinetic_sub (f g : Curve) :
    kinetic (f-g) = kinetic f - 2*pairing f g + kinetic g := by
  rw [kinetic,kinetic,kinetic,pairing_sub,pairing_sub_right,pairing_sub_right,pairing_comm g f]
  ring

theorem pairing_le (f g : Curve) : 2*|pairing f g| ≤ kinetic f + kinetic g := by
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul]
  have ha := kinetic_nonneg (f+g)
  have hs := kinetic_nonneg (f-g)
  rw [kinetic_add] at ha
  rw [kinetic_sub] at hs
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hs]⟩

theorem integral_J (f : Curve) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extend (J f) t = ∫ u in (0:ℝ)..t, extend f u := by
  rw [extend,projIcc_of_mem zero_le_one ht,J_apply]

theorem pairing_J (f g : Curve) :
    pairing (J f) g = mean f * mean g - pairing f (J g) := by
  let F := fun t : ℝ => ∫ s in (0:ℝ)..t, extend f s
  let G := fun t : ℝ => ∫ s in (0:ℝ)..t, extend g s
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := F) (v := G) (u' := extend f) (v' := extend g) (a := 0) (b := 1)
    (fun t _ => integral_deriv f t) (fun t _ => integral_deriv g t)
    ((continuous_extend f).intervalIntegrable _ _) ((continuous_extend g).intervalIntegrable _ _)
  have hu : pairing (J f) g = ∫ t in (0:ℝ)..1, F t * extend g t := by
    rw [pairing,mean_eq]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change extend (J f) t * _ = _
    rw [integral_J f ht]
    rfl
  have hv : pairing f (J g) = ∫ t in (0:ℝ)..1, extend f t * G t := by
    rw [pairing,mean_eq]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change _ * extend (J g) t = _
    rw [integral_J g ht]
    rfl
  rw [hu,hv,hh,show F 0 = 0 by simp [F],zero_mul,sub_zero]
  rfl

theorem pin_pair (f g : Curve) (hg : mean g = 0) :
    pairing (pin f) g = -pairing f (J g) := by
  rw [pin,pairing_sub,pairing_constant,pairing_J,hg,mul_zero,mul_zero,zero_sub,sub_zero]

theorem point_square (f : Curve) (t : Time) : (J f t)^2 ≤ kinetic f := by
  let z := J f t
  have ha : (0:ℝ) ≤ J ((f-constant z)*(f-constant z)) t := by
    rw [J_apply]
    exact intervalIntegral.integral_nonneg t.property.1 fun _ _ => mul_self_nonneg _
  have he : (f-constant z)*(f-constant z) = f*f - (2*z) • f + constant (z^2) := by
    ext u
    simp
    ring
  rw [he,map_add,map_sub,map_smul,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,J_constant] at ha
  have hh : J (f*f) t ≤ kinetic f := by
    rw [J_apply,kinetic,pairing,mean_eq]
    exact intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Filter.Eventually.of_forall fun _ => mul_self_nonneg _)
      ((continuous_extend _).intervalIntegrable _ _)
  change z^2 ≤ _
  change 0 ≤ J (f*f) t - 2*z*z + _ at ha
  linarith only [hh,ha,mul_le_of_le_one_left (sq_nonneg z) t.property.2]

theorem kinetic_J (f : Curve) : kinetic (J f) ≤ kinetic f := by
  have hu : 0 ≤ mean (constant (kinetic f) - (J f)*(J f)) := by
    rw [mean_eq]
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    change 0 ≤ kinetic f - J f _ * J f _
    rw [sub_nonneg,← sq]
    exact point_square _ _
  rwa [mean_sub,mean_constant,sub_nonneg] at hu

end KS.SlabTime
