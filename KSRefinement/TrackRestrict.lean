import KSRefinement.TrackShort

/-!
# Restricting the solved path to an initial segment

Multiplying the end time by a factor u multiplies velocity by u and
acceleration by its square. We first prove this for arbitrary tracks.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def compress (u : Time) : Track E →L[ℝ] Track E :=
  LinearMap.mkContinuous ({
    toFun := fun f => f.comp ⟨fun t => u*t,(continuous_const.mul continuous_subtype_val).subtype_mk _⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : Track E →ₗ[ℝ] Track E) 1 (fun f => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t =>
        f.norm_coe_le_norm (u*t))

@[simp] theorem compress_at (u : Time) (f : Track E) (t : Time) :
    compress u f t = f (u*t) := rfl

theorem compress_le (u : Time) (f : Track E) : ‖compress u f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => f.norm_coe_le_norm (u*t)

theorem Slope.restrict {f g : Track E} (h : Slope f g) (u : Time) :
    Slope (compress u f) (u.val • compress u g) := by
  by_cases hu : u.val = 0
  · have he : u = 0 := Subtype.ext hu
    subst u
    have hz : compress 0 f = flat (f 0) := by ext; simp
    rw [hz,hu,zero_smul]
    exact slope_flat _
  intro t ht
  have hm (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : u.val * x ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos (lt_of_le_of_ne u.property.1 (Ne.symm hu)) hx.1,
      (mul_le_of_le_one_left hx.1.le u.property.2).trans_lt hx.2⟩
  have he (k : Track E) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      extend (compress u k) x = extend k (u.val*x) := by
    rw [extend,extend,projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx),
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hm x hx))]
    rfl
  have hh := (h _ (hm _ ht)).scomp t ((hasDerivAt_id' t).const_mul u.val)
  rw [mul_one,← he _ _ ht] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact he f x hx

theorem Slope.expansion [CompleteSpace E] {f g : Track E} (h : Slope f g) :
    flat (f 0) + J g = f := by
  ext t
  change f 0 + J g t = f t
  rw [h.integral,add_sub_cancel]

def part (u : Time) (P : Motion N) : Motion N := fun e => compress u (P e)

def scaled (u : Time) (P : Motion N) := u.val • part u P

omit [NeZero N] in
theorem part_at (P : Motion N) (e : Link N) (u t : Time) : part u P e t = P e (u*t) := rfl

omit [NeZero N] in
theorem scaled_at (P : Motion N) (e : Link N) (u t : Time) :
    scaled u P e t = u.val • P e (u*t) := rfl

theorem scaled_le (P : Motion N) (u : Time) : ‖scaled u P‖ ≤ ‖P‖ := by
  refine (norm_smul u.val (part u P)).trans_le ?_
  rw [Real.norm_eq_abs,abs_of_nonneg u.property.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans ?_
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun e =>
    (compress_le _ _).trans (norm_le_pi_norm P e)

omit [NeZero N] in
theorem scaled_position (X : Frame N) (P : Motion N) (u : Time) :
    position X (scaled u P) = part u (position X P) := by
  funext e
  have hh := ((position_slope X P e).restrict u).expansion
  rw [compress_at,mul_zero,← at_time,start] at hh
  exact hh

omit [NeZero N] in
theorem scaled_average (X : Frame N) (P : Motion N) (u : Time) :
    average (scaled u P) = atTime u (position X P) - X := by
  have he := stop X (scaled u P)
  rw [scaled_position] at he
  have hh : atTime 1 (part u (position X P)) = atTime u (position X P) := by
    funext e
    rw [at_time,part_at,mul_one,at_time]
  rw [hh] at he
  rw [he,add_sub_cancel_left]

end KS.Microscopic.Path
