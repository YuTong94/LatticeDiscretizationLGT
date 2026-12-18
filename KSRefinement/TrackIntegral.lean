import KSRefinement.SlabStart

/-!
# Vector-valued Dirichlet primitives in the uniform norm

This extends the scalar construction of KSRefinement.SlabTime.
Ordinary derivatives in the interior suffice since each curve
and its specified derivative extend continuously to the endpoints.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

abbrev Time := unitInterval
abbrev Track (E : Type*) [TopologicalSpace E] := C(Time,E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flat : E →L[ℝ] Track E :=
  LinearMap.mkContinuous ({
    toFun := ContinuousMap.const Time
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : E →ₗ[ℝ] Track E) 1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => le_rfl)

@[simp] theorem flat_at (x : E) (t : Time) : flat x t = x := rfl

@[simp] theorem flat_norm (x : E) : ‖flat x‖ = ‖x‖ :=
  le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => le_rfl)
    ((flat x).norm_coe_le_norm 0)

def extend (f : Track E) (t : ℝ) := f (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ E] in
theorem continuous_extend (f : Track E) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] in
@[simp] theorem extend_at (f : Track E) (t : Time) : extend f t = f t := by
  rw [extend,projIcc_of_mem zero_le_one t.property]

def Slope (f g : Track E) :=
  ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend f) (extend g t) t

variable {f g p q : Track E}

theorem slope_flat (x : E) : Slope (Path.flat x) 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem Slope.add (h : Slope f g) (k : Slope p q) : Slope (f+p) (g+q) :=
  fun t ht => (h t ht).add (k t ht)

theorem Slope.sub (h : Slope f g) (k : Slope p q) : Slope (f-p) (g-q) :=
  fun t ht => (h t ht).sub (k t ht)

theorem Slope.smul (h : Slope f g) (a : ℝ) : Slope (a • f) (a • g) :=
  fun t ht => (h t ht).const_smul a

variable [CompleteSpace E]

theorem integral_deriv (f : Track E) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0:ℝ)..u, extend f s) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend f).intervalIntegrable _ _)
    ((continuous_extend f).stronglyMeasurableAtFilter _ _) (continuous_extend f).continuousAt

def primitive (f : Track E) : Track E where
  toFun t := ∫ s in (0:ℝ)..t.val, extend f s
  continuous_toFun := (continuous_iff_continuousAt.mpr
    (fun t => (integral_deriv f t).continuousAt)).comp continuous_subtypeVal

theorem primitive_le (f : Track E) (t : Time) : ‖primitive f t‖ ≤ t.val * ‖f‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t.val) (f := extend f) (C := ‖f‖)
    (fun s _ => f.norm_coe_le_norm _)).trans_eq ?_
  rw [sub_zero,abs_of_nonneg t.property.1,mul_comm]

def J : Track E →L[ℝ] Track E :=
  LinearMap.mkContinuous ({
    toFun := primitive
    map_add' := fun f g => by
      ext t
      exact intervalIntegral.integral_add ((continuous_extend f).intervalIntegrable _ _)
        ((continuous_extend g).intervalIntegrable _ _)
    map_smul' := fun a f => by
      ext t
      exact intervalIntegral.integral_smul a (extend f) } : Track E →ₗ[ℝ] Track E)
    1 fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        (primitive_le f t).trans (mul_le_of_le_one_left (norm_nonneg _) t.property.2)

theorem J_le (f : Track E) : ‖J f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
    (primitive_le f t).trans (mul_le_of_le_one_left (norm_nonneg _) t.property.2)

theorem J_apply (f : Track E) (t : Time) : J f t = ∫ s in (0:ℝ)..t.val, extend f s := rfl

@[simp] theorem J_zero (f : Track E) : J f 0 = 0 := by simp [J_apply]

@[simp] theorem J_flat (x : E) (t : Time) : J (flat x) t = t.val • x := by
  simp [J_apply,extend]

theorem slope_J (f : Track E) : Slope (J f) f := by
  intro t ht
  apply (integral_deriv f t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  rw [extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hy)]
  rfl

theorem Slope.integral (h : Slope f g) (t : Time) : J g t = f t - f 0 := by
  rw [J_apply,intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
    (continuous_extend f).continuousOn _ ((continuous_extend g).intervalIntegrable _ _)]
  · rw [extend_at,show extend f 0 = f 0 from extend_at f 0]
  exact fun u hu => (h u ⟨hu.1,hu.2.trans_le t.property.2⟩).hasDerivWithinAt

def mean : Track E →L[ℝ] E := (ContinuousMap.evalCLM ℝ (1 : Time)).comp J

theorem mean_at (f : Track E) : mean f = J f 1 := rfl

theorem mean_le (f : Track E) : ‖mean f‖ ≤ ‖f‖ :=
  ((J f).norm_coe_le_norm 1).trans (J_le _)

@[simp] theorem mean_flat (x : E) : mean (flat x) = x := by simp [mean_at]

def pin : Track E →L[ℝ] Track E := J - flat.comp (mean.comp J)

theorem pin_eq (f : Track E) : pin f = J f - flat (mean (J f)) := rfl

@[simp] theorem mean_pin (f : Track E) : mean (pin f) = 0 := by simp [pin_eq]

theorem pin_le (f : Track E) : ‖pin f‖ ≤ 2 * ‖f‖ := by
  rw [pin_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [flat_norm,two_mul]
  exact add_le_add (J_le _) ((mean_le _).trans (J_le _))

theorem slope_pin (f : Track E) : Slope (pin f) f := by
  simpa only [sub_zero] using! (slope_J f).sub (slope_flat (mean (J f)))

theorem Slope.recover (h : Slope f g) : f = flat (mean f) + pin g := by
  have he : J g = f - flat (f 0) := ContinuousMap.ext h.integral
  rw [pin_eq,he,map_sub,mean_flat,map_sub]
  abel

end KS.Microscopic.Path
