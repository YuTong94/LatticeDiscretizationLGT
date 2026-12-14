import KSRefinement.Graded

/-!
# Compactness of the shifted inverse

The inverse is first defined on the range of the core. The lower bound
and density proved in Graded give a unique continuous extension R. Testing
on the high-degree part of a polynomial gives a uniform finite-rank
approximation to R, even when adding the bounded potential.
-/

noncomputable section
namespace KS.Graded
open Filter Topology Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (H : Graded E)

private def inverse : LinearMap.range H.shift →L[ℂ] E :=
  (H.D.subtype.comp (LinearEquiv.ofInjective H.shift H.shift_injective).symm.toLinearMap
    ).mkContinuous 1 (by
      intro x
      rw [one_mul]
      have h := H.shift_lower ((LinearEquiv.ofInjective H.shift H.shift_injective).symm x)
      rwa [LinearEquiv.ofInjective_symm_apply] at h)

variable [CompleteSpace E]

private theorem dense_subtype : DenseRange (LinearMap.range H.shift).subtypeL := by
  change Dense (range (Subtype.val : LinearMap.range H.shift → E))
  rw [Subtype.range_val]
  exact H.dense_shift

def R : E →L[ℂ] E :=
  H.inverse.extend _ H.dense_subtype isUniformEmbedding_subtype_val.isUniformInducing

@[simp] theorem solve (p : H.D) : H.R (H.shift p) = p.val := by
  let e := LinearEquiv.ofInjective H.shift H.shift_injective
  have h := H.inverse.extend_eq _ H.dense_subtype
    isUniformEmbedding_subtype_val.isUniformInducing (e p)
  change H.R (H.shift p) = (e.symm (e p)).val at h
  rwa [e.symm_apply_apply] at h

theorem R_le (x : E) : ‖H.R x‖ ≤ ‖x‖ := by
  refine H.dense_shift.induction_on x
    (isClosed_le H.R.continuous.norm continuous_norm) fun p => ?_
  rw [solve]
  exact H.shift_lower _

theorem R_pos (x : E) : ‖H.R x‖^2 ≤ (⟪H.R x,x⟫_ℂ).re := by
  refine H.dense_shift.induction_on x (isClosed_le (H.R.continuous.norm.pow 2)
    (Complex.continuous_re.comp (H.R.continuous.inner continuous_id))) fun p => ?_
  rw [solve]
  exact H.shift_pos _

theorem R_symmetric : H.R.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪H.R x,y⟫_ℂ = ⟪x,H.R y⟫_ℂ
  refine H.dense_shift.induction_on x (isClosed_eq
    (H.R.continuous.inner continuous_const) (continuous_id.inner continuous_const)) fun p => ?_
  refine H.dense_shift.induction_on y (isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner H.R.continuous)) fun q => ?_
  rw [solve,solve,H.shift_symm]

theorem R_weak (p : H.D) (x : E) : ⟪H.shift p,H.R x⟫_ℂ = ⟪p.val,x⟫_ℂ := by
  rw [← H.R_symmetric.apply_clm, solve]

theorem R_injective : Function.Injective H.R := by
  intro x y he
  have h (p : H.D) : ⟪p.val,x-y⟫_ℂ = 0 := by
    rw [inner_sub_right, ← H.R_weak p, ← H.R_weak p, he, sub_self]
  have h0 : ⟪x-y,x-y⟫_ℂ = 0 :=
    (show DenseRange H.D.subtypeL from by
      change Dense (range (Subtype.val : H.D → E))
      simpa using H.dense).induction_on (x-y) (p := fun z => ⟪z,x-y⟫_ℂ = 0)
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- A coercive estimate on the tail, with V moved to the right side. -/
theorem R_high (n : ℕ) (x : E) :
    (1 + H.gap * n) * ‖H.hi n (H.R x)‖ ≤ ‖H.hi n (x - H.V (H.R x))‖ := by
  refine H.dense_shift.induction_on x (isClosed_le
    (continuous_const.mul ((H.hi n).continuous.comp H.R.continuous).norm)
    ((H.hi n).continuous.comp (continuous_id.sub (H.V.continuous.comp H.R.continuous))).norm)
    fun p => ?_
  rw [solve,shift_eq,add_sub_cancel_right]
  let u : H.D := ⟨H.lo n p.val, H.mem (H.lo_mem n _)⟩
  let q := p-u
  have hq : q.val ∈ (H.F n)ᗮ := H.hi_mem n _
  have hbase : ‖q.val‖^2 + H.gap * n * ‖q.val‖^2 ≤
      (⟪q.val,q.val + H.A q⟫_ℂ).re := by
    rw [inner_add_right, Complex.add_re, show (⟪q.val,q.val⟫_ℂ).re = ‖q.val‖^2 from
      inner_self_eq_norm_sq (𝕜 := ℂ) q.val]
    exact add_le_add_left (H.high n q hq) _
  have hperp (z : E) (hz : z ∈ H.F n) : ⟪q.val,z⟫_ℂ = 0 :=
    inner_eq_zero_symm.mpr (hq _ hz)
  have htest : ⟪q.val,q.val + H.A q⟫_ℂ = ⟪q.val,H.hi n (p.val + H.A p)⟫_ℂ := by
    have hu : u.val ∈ H.F n := H.lo_mem _ _
    rw [hi_eq, inner_sub_right, hperp _ (H.lo_mem n _), sub_zero]
    simp only [q, map_sub, Submodule.coe_sub, inner_add_right, inner_sub_right,
      show ⟪p.val-u.val,u.val⟫_ℂ = 0 from hperp _ hu,
      show ⟪p.val-u.val,H.A u⟫_ℂ = 0 from hperp _ (H.stable n u hu), sub_zero]
  rw [htest] at hbase
  have h := hbase.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  change (1 + H.gap * n) * ‖q.val‖ ≤ _
  by_cases hz : q.val = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  exact le_trans (le_of_eq (by ring)) h

theorem R_approx (n : ℕ) :
    ‖H.R - (H.lo n).comp H.R‖ ≤ (1 + ‖H.V‖) / (1 + H.gap * n) := by
  have hp := H.gap_pos
  have hpos : 0 < 1 + H.gap * n := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖H.hi n (H.R x)‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ (1 + H.gap * n)]
  refine (H.R_high n x).trans ((H.hi_le _ _).trans ((norm_sub_le _ _).trans ?_))
  rw [add_mul, one_mul]
  exact add_le_add_left ((H.V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (H.R_le x) (norm_nonneg _))) _

theorem R_compact : IsCompactOperator H.R := by
  have ht : Tendsto (fun n => (H.lo n).comp H.R) atTop (𝓝 H.R) := by
    have h : Tendsto (fun n : ℕ => (1 + ‖H.V‖) / (1 + H.gap * n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n => le_add_of_nonneg_left zero_le_one)
        (tendsto_natCast_atTop_atTop.const_mul_atTop H.gap_pos))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm, dist_eq_norm]
    exact lt_of_le_of_lt (H.R_approx n) hn
  refine isCompactOperator_of_tendsto ht (Eventually.of_forall ?_)
  intro n
  have hid : IsCompactOperator (id : H.F n → H.F n) := by
    haveI : ProperSpace (H.F n) := FiniteDimensional.proper ℂ _
    exact ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, Metric.closedBall_mem_nhds _
      zero_lt_one⟩
  exact (hid.comp_clm ((H.F n).orthogonalProjection.comp H.R)).clm_comp (H.F n).subtypeL

/-- The resolvent commutes with any bounded symmetry of the polynomial core. -/
theorem commute (U : E →L[ℂ] E)
    (h : ∀ p : H.D, ∃ q : H.D, U p.val = q.val ∧ U (H.shift p) = H.shift q)
    (x : E) : H.R (U x) = U (H.R x) := by
  refine H.dense_shift.induction_on x (isClosed_eq (H.R.continuous.comp U.continuous)
    (U.continuous.comp H.R.continuous)) fun p => ?_
  obtain ⟨q,hp,hq⟩ := h p
  rw [hq,solve,solve,hp]

end KS.Graded
