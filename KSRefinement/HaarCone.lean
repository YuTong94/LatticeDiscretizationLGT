import KSRefinement.HaarPolar

/-!
# Volume of a quaternion cone

Right multiplication by a unit quaternion preserves four-dimensional
Lebesgue measure. Average it over Haar probability to separate the
direction and the radius. This avoids presupposing an area formula on
the group.
-/
noncomputable section
namespace KS.Cube.Polar
open Wilson Axial Hamiltonian MeasureTheory Set Metric
open scoped Classical ENNReal
set_option synthInstance.maxSize 2048

local instance localMeasurable : MeasurableSpace Q := borel Q
local instance localBorel : BorelSpace Q := ⟨rfl⟩

def right (g : SU2) : Q ≃ₗᵢ[ℝ] Q where
  toFun q := q * (g : Q)
  invFun q := q * ((↑(g⁻¹)) : Q)
  left_inv q := by
    change q * (g : Q) * ((↑(g⁻¹)) : Q) = _
    rw [mul_assoc,show (g : Q) * ((↑(g⁻¹)) : Q) = 1 from
      congrArg (fun u : SU2 => (u : Q)) (mul_inv_cancel g),mul_one]
  right_inv q := by
    change q * ((↑(g⁻¹)) : Q) * (g : Q) = _
    rw [mul_assoc,show ((↑(g⁻¹)) : Q) * (g : Q) = 1 from
      congrArg (fun u : SU2 => (u : Q)) (inv_mul_cancel g),mul_one]
  map_add' p q := add_mul p q _
  map_smul' t q := smul_mul_assoc t q _
  norm_map' q := by simp [norm_mul,unit_norm]

def wedge (I : Set ℝ) (A : Set SU2) : Set Q :=
  {q | ∃ r ∈ I, ∃ u ∈ A, r • (u : Q) = q}

def shell (I : Set ℝ) : Set Q := {q | ‖q‖ ∈ I}

variable {I : Set ℝ} {A : Set SU2} {q : Q}

theorem radial_norm {r : ℝ} (hr : 0 < r) (u : SU2) : ‖r • (u : Q)‖ = r := by
  rw [norm_smul,unit_norm,Real.norm_eq_abs,abs_of_pos hr,mul_one]

theorem unit_direction (hq : 0 < ‖q‖) : ∃ u : SU2, ‖q‖ • (u : Q) = q := by
  have h : Quaternion.normSq (‖q‖⁻¹ • q) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hq.ne',mul_one]
  refine ⟨⟨‖q‖⁻¹ • q,?_⟩,smul_inv_smul₀ hq.ne' q⟩
  constructor <;> simp only [Quaternion.star_mul_self,Quaternion.self_mul_star,h,Quaternion.coe_one]

private theorem directions (hI : I ⊆ Ioi 0) (q : Q) :
    linkHaar ((fun g : SU2 => q * (g : Q)) ⁻¹' wedge I A) =
      (shell I).indicator (fun _ => linkHaar A) q := by
  by_cases h : q ∈ shell I
  · have hr : 0 < ‖q‖ := hI h
    obtain ⟨u,hu⟩ := unit_direction hr
    have he : (fun g : SU2 => q * (g : Q)) ⁻¹' wedge I A = (u * ·) ⁻¹' A := by
      ext g
      have he : ‖q‖ • ((↑(u*g)) : Q) = q * (g : Q) := by
        change ‖q‖ • ((u : Q) * (g : Q)) = _
        rw [← smul_mul_assoc,hu]
      constructor
      · rintro ⟨r,hr',v,hv,hv'⟩
        have h₁ : r = ‖q‖ := by
          rw [← radial_norm (hI hr') v,hv',norm_mul,unit_norm,mul_one]
        subst r
        have hh : v = u*g :=
          Subtype.ext (smul_right_injective Q hr.ne' (hv'.trans he.symm))
        change u*g ∈ A
        rw [← hh]; exact hv
      intro hg
      exact ⟨_,h,_,hg,he⟩
    rw [he,indicator_of_mem h,measure_preimage_mul]
  have he : (fun g : SU2 => q * (g : Q)) ⁻¹' wedge I A = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    rintro g ⟨r,hr,v,_,hv⟩
    apply h
    have h₁ : r = ‖q‖ := by
      rw [← radial_norm (hI hr) v,hv,norm_mul,unit_norm,mul_one]
    change ‖q‖ ∈ I
    rw [← h₁]; exact hr
  rw [he,measure_empty,indicator_of_not_mem h]

theorem wedge_volume (hI : I ⊆ Ioi 0) (hm : MeasurableSet I)
    (hw : MeasurableSet (wedge I A)) :
    volume (wedge I A) = linkHaar A * volume (shell I) := by
  let f := (wedge I A).indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hw
  let F (g : SU2) (q : Q) := f (q * (g : Q))
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst)).measurable
  have h₁ (g : SU2) : (∫⁻ q, F g q) = volume (wedge I A) := by
    have he : F g = ((right g) ⁻¹' (wedge I A)).indicator (fun _ => 1) := rfl
    rw [he,lintegral_indicator_const ((right g).continuous.measurable hw),one_mul]
    exact (right g).measurePreserving.measure_preimage hw.nullMeasurableSet
  have h₂ (q : Q) : (∫⁻ g, F g q ∂linkHaar) =
      (shell I).indicator (fun _ => linkHaar A) q := by
    have he : (fun g => F g q) =
        ((fun g : SU2 => q * (g : Q)) ⁻¹' wedge I A).indicator (fun _ => 1) := rfl
    rw [he,lintegral_indicator_const
      ((continuous_const.mul continuous_subtype_val).measurable hw),one_mul,directions hI]
  have h := lintegral_lintegral_swap (μ := linkHaar) (ν := volume) hF.aemeasurable
  simp_rw [h₁,h₂] at h
  rwa [lintegral_const,measure_univ,mul_one,lintegral_indicator_const
    (show MeasurableSet (shell I) from continuous_norm.measurable hm)] at h

end KS.Cube.Polar
