import KSRefinement.CoordinateCost

/-!
# Gradient proportional to curvature

Use one-coordinate increments at the scale of the curvature bound.
The quadratic estimate for those increments is independent of the
volume, as is the derivative error along the one-dimensional segment.
-/
noncomputable section
namespace KS.Flat
open Axial Block Set Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]
  {f : (I → ℝ) → ℝ} {C L δ : ℝ}

theorem slope_from_increment (hd : 0 < δ) (hl : 0 ≤ L) (i : I)
    (hf : ∀ s ∈ Icc 0 δ, DifferentiableAt ℝ f (s • unit i))
    (hL : ∀ s ∈ Icc 0 δ, ‖gradVec f (s • unit i) - gradVec f 0‖ ≤ L*s)
    (he : |f (δ • unit i) - f 0| ≤ C*δ^2) :
    |gradVec f 0 i| ≤ (C+L)*δ := by
  let F (s : ℝ) := f (s • unit i) - s * gradVec f 0 i
  have hh (s) (hs : s ∈ Icc 0 δ) :
      HasDerivAt F (gradVec f (s • unit i) i - gradVec f 0 i) s := by
    have hg : HasDerivAt (fun u : ℝ => u • unit i) (unit i) s := by
      simpa only [one_smul,id_eq] using (hasDerivAt_id' s).smul_const (unit i)
    exact ((hf s hs).hasFDerivAt.comp_hasDerivAt s hg).sub
      (by simpa only [one_mul] using! (hasDerivAt_id' s).mul_const (gradVec f 0 i))
  have hb (s) (hs : s ∈ Icc 0 δ) : ‖deriv F s‖ ≤ L*δ := by
    rw [(hh s hs).deriv]
    exact (norm_le_pi_norm (gradVec f (s • unit i) - gradVec f 0) i).trans
      ((hL s hs).trans (mul_le_mul_of_nonneg_left hs.2 hl))
  have hv := (convex_Icc 0 δ).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (hh s hs).differentiableAt) hb (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)
  simp only [F,zero_smul,zero_mul,sub_zero,Real.norm_eq_abs,abs_of_pos hd] at hv
  apply le_of_mul_le_mul_left _ hd
  rw [show δ * |gradVec f 0 i| = |δ * gradVec f 0 i| by rw [abs_mul,abs_of_pos hd]]
  rw [show δ * gradVec f 0 i = (f (δ • unit i) - f 0) -
    (f (δ • unit i) - δ * gradVec f 0 i - f 0) by ring]
  exact (abs_sub _ _).trans ((add_le_add he hv).trans_eq (by ring))

variable {S : Schedule}

theorem free_gradient_zero (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/13 → Axial.Regular δ B →
        ‖gradVec (freeEnergy A m t B) (0 : Source N T k → ℝ)‖ ≤ C*δ := by
  obtain ⟨C,hc,he⟩ := coordinate_trial A hA k
  obtain ⟨L,hl,hL⟩ := free_grad_lipschitz A hA k
  refine ⟨C+L,add_nonneg hc hl,?_⟩
  intro N T _ _ B m t ht δ hd hd' hb
  have hp (d : ℝ) (hh : 0 < d) (hu : d ≤ 1/13) (hr : Axial.Regular d B) :
      ‖gradVec (freeEnergy A m t B) (0 : Source N T k → ℝ)‖ ≤ (C+L)*d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have hn (s : ℝ) (hs : s ∈ Icc 0 d) : ‖s • unit i‖ = s := by
      rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.1]
    have hs (s : ℝ) (hh : s ∈ Icc 0 d) : ‖s • unit i‖ < 1/3 :=
      (hn s hh).trans_lt (hh.2.trans_lt (hu.trans_lt (by norm_num)))
    rw [Real.norm_eq_abs]
    refine slope_from_increment hh hl i
      (fun s h => (freeEnergy_smooth A hA m 1 ht B (hs s h)).differentiableAt (by simp))
      (fun s h => ?_) (he N T B m ht hh.le hu hr i)
    simpa only [sub_zero,hn s h] using hL N T B m ht 0 _ (by norm_num) (hs s h)
  rcases hd.eq_or_lt with h|h
  · subst δ
    refine ge_of_tendsto (f := fun d : ℝ => (C+L)*d) (x := 𝓝[>] 0)
      ((continuous_const.mul continuous_id).continuousWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/13)] with d hd
    exact hp d hd.1 hd.2.le (hb.weaken hd.1.le)
  exact hp δ h hd' hb

theorem free_gradient (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1/13 → Axial.Regular δ B →
        ∀ x : Source N T k → ℝ, ‖x‖ < 1/3 →
          ‖gradVec (freeEnergy A m t B) x‖ ≤ C*(δ+‖x‖) := by
  obtain ⟨C,hc,he⟩ := free_gradient_zero A hA k
  obtain ⟨L,hl,hL⟩ := free_grad_lipschitz A hA k
  refine ⟨C+L,add_nonneg hc hl,?_⟩
  intro N T _ _ B m t ht δ hd hd' hb x hx
  have hh := hL N T B m ht 0 x (by norm_num) hx
  rw [sub_zero] at hh
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans ((add_le_add hh (he N T B m ht hd hd' hb)).trans
    (by nlinarith only [mul_nonneg hc (norm_nonneg x),mul_nonneg hl hd]))

end KS.Flat
