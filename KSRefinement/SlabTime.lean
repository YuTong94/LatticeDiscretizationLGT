import KSRefinement.SlabHierarchy

/-!
# Dirichlet integration in a rescaled time slab

J integrates from zero. Subtracting the mean of Jf gives a primitive
of f with integral zero. Integrating once more gives the solution of
u'' = f with both endpoints fixed at zero.
-/

noncomputable section
namespace KS.SlabTime
open Set MeasureTheory

abbrev Time := unitInterval
abbrev Curve := C(Time, ℝ)

def constant (a : ℝ) : Curve := ContinuousMap.const Time a

@[simp] theorem constant_apply (a : ℝ) (t : Time) : constant a t = a := rfl

theorem constant_norm (a : ℝ) : ‖constant a‖ = |a| := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (abs_nonneg _)).mpr
    exact fun _ => le_rfl
  exact (constant a).norm_coe_le_norm 0

def extend (f : Curve) (t : ℝ) := f (projIcc 0 1 zero_le_one t)

theorem continuous_extend (f : Curve) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

@[simp] theorem extend_mem (f : Curve) (t : Time) : extend f t = f t := by
  rw [extend,projIcc_of_mem zero_le_one t.property]

theorem integral_deriv (f : Curve) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, extend f s) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend f).intervalIntegrable _ _)
    ((continuous_extend f).stronglyMeasurableAtFilter _ _) (continuous_extend f).continuousAt

def primitive (f : Curve) : Curve where
  toFun t := ∫ s in (0:ℝ)..t.val, extend f s
  continuous_toFun := (continuous_iff_continuousAt.mpr
    (fun t => (integral_deriv f t).continuousAt)).comp continuous_subtype_val

theorem primitive_le (f : Curve) : ‖primitive f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t.val) (f := extend f) (C := ‖f‖)
    (fun s _ => f.norm_coe_le_norm _)).trans ?_
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) t.property.2

def J : Curve →L[ℝ] Curve :=
  LinearMap.mkContinuous ({
    toFun := primitive
    map_add' := fun f g => by
      ext t
      exact intervalIntegral.integral_add ((continuous_extend f).intervalIntegrable _ _)
        ((continuous_extend g).intervalIntegrable _ _)
    map_smul' := fun a f => by
      ext t
      exact intervalIntegral.integral_smul a (extend f) } : Curve →ₗ[ℝ] Curve)
    1 fun f => by simpa using primitive_le f

theorem J_le (f : Curve) : ‖J f‖ ≤ ‖f‖ := primitive_le _

theorem J_apply (f : Curve) (t : Time) : J f t = ∫ s in (0:ℝ)..t.val, extend f s := rfl

@[simp] theorem J_zero (f : Curve) : J f 0 = 0 := by simp [J_apply]

@[simp] theorem J_constant (a : ℝ) (t : Time) : J (constant a) t = t.val * a := by
  simp [J_apply,extend]

def mean (f : Curve) := J f 1

theorem mean_le (f : Curve) : |mean f| ≤ ‖f‖ :=
  ((J f).norm_coe_le_norm 1).trans (J_le _)

@[simp] theorem mean_constant (a : ℝ) : mean (constant a) = a := by simp [mean]

theorem mean_add (f g : Curve) : mean (f+g) = mean f + mean g := by simp [mean]
theorem mean_sub (f g : Curve) : mean (f-g) = mean f - mean g := by simp [mean]
theorem mean_smul (a : ℝ) (f : Curve) : mean (a • f) = a * mean f := by simp [mean]

def pin (f : Curve) := J f - constant (mean (J f))

@[simp] theorem mean_pin (f : Curve) : mean (pin f) = 0 := by simp [pin,mean_sub]

theorem pin_le (f : Curve) : ‖pin f‖ ≤ 2 * ‖f‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [constant_norm,two_mul]
  exact add_le_add (J_le _) ((mean_le _).trans (J_le _))

theorem pin_sub (f g : Curve) : pin (f-g) = pin f - pin g := by
  ext t
  simp only [pin,map_sub,mean_sub,ContinuousMap.sub_apply,constant_apply]
  ring

theorem pin_continuous : Continuous pin := by
  have hh : Continuous (fun a : ℝ => constant a) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,fun {b} hb => ?_⟩
    rw [dist_eq_norm,show constant b - constant a = constant (b-a) by ext; rfl,constant_norm]
    rwa [Real.dist_eq] at hb
  have hm : Continuous mean := (continuous_eval_const (1:Time)).comp J.continuous
  exact J.continuous.sub (hh.comp (hm.comp J.continuous))

end KS.SlabTime
