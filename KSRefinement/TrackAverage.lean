import KSRefinement.TrackSuperposition

/-!
# Integrating along shorter paths

Averaging over each initial segment removes a zero at the diagonal
without division by a time variable. All operators here are contractions.
-/
noncomputable section
namespace KS.Microscopic.Path
open Filter Topology Set Metric Smooth
open scoped Classical
set_option synthInstance.maxSize 2048
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {n : ℕ} {A B : ℝ} {f : E → F} {q : Track E}


section
variable [CompleteSpace E]

omit [CompleteSpace E] in
theorem continuous_compress (v : Track E) : Continuous (fun t => compress t v) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact v.continuous.comp ((continuous_fst.subtype_val.mul
    continuous_snd.subtype_val).subtype_mk _)

def averaging : Track E →L[ℝ] Track E :=
  LinearMap.mkContinuous ({
    toFun v := ⟨fun t => mean (compress t v),mean.continuous.comp (continuous_compress v)⟩
    map_add' := fun a b => ContinuousMap.ext fun t => by
      change mean (compress t (a+b)) = mean (compress t a) + mean (compress t b)
      rw [map_add,map_add]
    map_smul' := fun c a => ContinuousMap.ext fun t => by
      change mean (compress t (c • a)) = c • mean (compress t a)
      rw [map_smul,map_smul] } : Track E →ₗ[ℝ] Track E) 1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        (mean_le _).trans (compress_le t v))

theorem averaging_at (v : Track E) (t : Time) : averaging v t = mean (compress t v) := rfl

theorem averaging_le (v : Track E) : ‖averaging v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => (mean_le _).trans (compress_le t v)

theorem averaging_compress (v : Track E) (t : Time) :
    averaging (compress t v) = compress t (averaging v) := by
  ext u
  rw [compress_at,averaging_at,averaging_at]
  congr 1
  ext r
  simp only [compress_at,mul_assoc]

theorem averaging_identity (v : Track E) (t : Time) :
    t.val • averaging v t = J v t := by
  have hh := ((slope_J v).restrict t).integral 1
  rw [map_smul,ContinuousMap.smul_apply,compress_at,compress_at,
    mul_one,mul_zero,J_zero,sub_zero] at hh
  exact hh

theorem Slope.terminal {v w : Track E} (h : Slope v w) :
    HasDerivWithinAt (extend v) (w 1) (Icc 0 1) (1:ℝ) := by
  have hs : HasDerivAt (fun u => v 0 + ∫ t in (0:ℝ)..u, extend w t) (w 1) 1 := by
    simpa only [show extend w 1 = w 1 from extend_at w 1] using
      (integral_deriv w 1).const_add (v 0)
  refine hs.hasDerivWithinAt.congr (fun t ht => ?_) ?_
  · let u : Time := ⟨t,ht⟩
    change extend v u = v 0 + J w u
    rw [extend_at,h.integral,add_sub_cancel]
  change extend v (1:Time) = v 0 + J w 1
  rw [extend_at,h.integral,add_sub_cancel]

end

def weight (n : ℕ) : Track ℝ := ⟨fun t => t.val^n, continuous_subtype_val.pow _⟩

theorem weight_at (n : ℕ) (t : Time) : weight n t = t.val^n := rfl

theorem weight_le (n : ℕ) : ‖weight n‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t => ?_
  rw [weight_at,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t.property.1 _)]
  exact pow_le_one₀ t.property.1 t.property.2

theorem weighted_mean (v : Track ℝ) (n : ℕ) (t : Time) :
    t.val^(n+1) * mean (weight n * compress t v) = J (weight n * v) t := by
  have hh : compress t (weight n * v) = t.val^n • (weight n * compress t v) := by
    ext u
    simp only [compress_at,ContinuousMap.mul_apply,weight_at,ContinuousMap.smul_apply,smul_eq_mul]
    change (t.val * u.val)^n * _ = _
    rw [mul_pow,mul_assoc]
  rw [← averaging_identity,averaging_at,hh,map_smul,smul_eq_mul,smul_eq_mul,pow_succ']
  rw [mul_assoc]

end KS.Microscopic.Path
