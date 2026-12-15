import KSRefinement.TrackRadial

/-!
# Unit norm along the ambient solution

The scalar squared-norm defect satisfies a homogeneous linear
Dirichlet equation. Small speed makes its supremum norm zero.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {s r b c d : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

theorem dirichlet_le {f g h : Track ℝ} (hf : Slope f g) (hg : Slope g h)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) : ‖f‖ ≤ 2*‖h‖ := by
  have he : J g = f := ContinuousMap.ext fun t => by rw [hf.integral,h₀,sub_zero]
  have hm : mean g = 0 := by rw [mean_at,he,h₁]
  have hq : g = pin h := by simpa only [hm,map_zero,zero_add] using hg.recover
  rw [← he,hq]
  exact (J_le _).trans (pin_le _)

theorem radial_le (x v : Track Quat) :
    ‖radialTerm x v‖ ≤ 2*‖v‖^2 * ‖defect x‖ := by
  have hv : ‖dot v v‖ ≤ ‖v‖^2 := by
    refine (ContinuousMap.norm_le _ (sq_nonneg _)).mpr fun t => ?_
    rw [dot_eq,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (v.norm_coe_le_norm t) _
  unfold radialTerm
  refine (norm_smul (-(2:ℝ)) (dot v v * defect x)).trans_le ?_
  rw [norm_neg,Real.norm_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _))) zero_le_two

theorem unit_track {x v a z : Track Quat} (h : Slope x v) (k : Slope v a)
    (ha : ∀ t, a t = accel s (x t) (v t) (z t))
    (h₀ : ‖x 0‖ = 1) (h₁ : ‖x 1‖ = 1) (hv : ‖v‖ ≤ 1/32) :
    ∀ t, ‖x t‖ = 1 := by
  have hi := dirichlet_le (slope_defect h) (slope_drift h k ha)
    (by rw [defect_at,h₀]; norm_num) (by rw [defect_at,h₁]; norm_num)
  have hh : ‖defect x‖ ≤ 2 * (2*(1/32:ℝ)^2 * ‖defect x‖) := by
    refine hi.trans (mul_le_mul_of_nonneg_left ((radial_le _ _).trans ?_) zero_le_two)
    gcongr
  have he := norm_eq_zero.mp (show ‖defect x‖ = 0 by linarith [norm_nonneg (defect x)])
  intro t
  have ht := defect_at x t
  rw [he,ContinuousMap.zero_apply] at ht
  nlinarith [norm_nonneg (x t)]

theorem Solves.unit (h : Solves (base U) (base V) s P) (e : Link N) (t : Time) :
    ‖position (base U) P e t‖ = 1 := by
  refine unit_track (s := s) (z := staple (position (base U) P) e)
    (position_slope _ _ _) (h.slope e)
    (fun t => acceleration_at s _ _ e t) ?_ ?_ ((norm_le_pi_norm P e).trans h.small) t
  · rw [← at_time,start]
    exact Axial.unit_norm _
  rw [← at_time,h.ends]
  exact Axial.unit_norm _

def onGroup {q : Quat} (hq : ‖q‖ = 1) : SU2 :=
  ⟨q,by
    rw [unitary.mem_iff,Quaternion.star_mul_self,Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self,hq,one_mul,Quaternion.coe_one]
    exact ⟨rfl,rfl⟩⟩

def Solves.curve (h : Solves (base U) (base V) s P) (t : Time) : Config N :=
  fun x i => onGroup (h.unit (x,i) t)

theorem Solves.base_curve (h : Solves (base U) (base V) s P) (t : Time) :
    base (h.curve t) = atTime t (position (base U) P) := rfl

omit [NeZero N] in
theorem base_injective : Injective (base (N := N)) :=
  fun _ _ he => funext fun x => funext fun i => Subtype.ext (congrFun he (x,i))

theorem Solves.endpoints (h : Solves (base U) (base V) s P) : h.curve 0 = U ∧ h.curve 1 = V :=
  ⟨base_injective (by rw [h.base_curve,start]),base_injective (by rw [h.base_curve,h.ends])⟩

end KS.Microscopic.Path
