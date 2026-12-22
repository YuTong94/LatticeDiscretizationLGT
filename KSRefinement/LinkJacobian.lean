import KSRefinement.LevelDeterminant
import KSRefinement.LinkProbability

/-!
# The local volume form in exponential link coordinates

At x we differentiate the logarithm of the right displacement from
the link represented by x. Right multiplication therefore preserves
the resulting volume form on every overlap of two small charts.
-/
noncomputable section
namespace KS.Cube
open Wilson Axial Filter Topology Metric Set

theorem continuous_rotate : Continuous rotate := by
  have h : ContDiff ℝ 1 (fun x => (rotate x : Q)) :=
    contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth 1)
  exact h.continuous.subtype_mk _

theorem continuous_angle : Continuous angle :=
  continuous_pi fun i => (component_smooth i 0).continuous.comp continuous_subtypeVal

theorem continuous_gap : Continuous gap :=
  (continuous_subtypeVal.sub continuous_const).norm

def move (g : SU2) (x : Color) := angle (rotate x * g)

theorem move_smooth (g : SU2) (n : ℕ) : ContDiff ℝ n (move g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact contDiffAt_pi.mpr fun i =>
    ((Flat.rotate_smooth n x).mul (SmoothLink.const g)).log i

theorem move_deriv (g : SU2) (x : Color) : DifferentiableAt ℝ (move g) x :=
  (move_smooth g 1).contDiffAt.differentiableAt (by simp)

def linkJac (x : Color) := (fderiv ℝ (move (rotate x)⁻¹) x).det

theorem linkJac_smooth (n : ℕ) : ContDiff ℝ n linkJac := by
  let F : Color → Color → Color := fun x => move (rotate x)⁻¹
  have h (m : ℕ) : ContDiff ℝ m (Function.uncurry F) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hr : ContDiff ℝ m (fun v => (rotate v : Q)) :=
      contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth m)
    have ha : SmoothLink m (fun p : Color × Color => rotate p.2) x :=
      (hr.comp contDiff_snd).contDiffAt
    have hb : SmoothLink m (fun p : Color × Color => rotate p.1) x :=
      (hr.comp contDiff_fst).contDiffAt
    exact contDiffAt_pi.mpr fun i => (ha.mul hb.inv).log i
  have hd : ContDiff ℝ n (fun x => fderiv ℝ (F x) x) :=
    (h (n+1)).fderiv (g := id) contDiff_id (by simp)
  have he : linkJac = fun x => (Flat.jacobian (F x) x).det := by
    funext x
    rw [← Matrix.det_mulVecLin,← Matrix.toLin'_apply']
    have heq : Matrix.toLin' (Flat.jacobian (F x) x) = (fderiv ℝ (F x) x).toLinearMap :=
      LinearMap.ext (Flat.jacobian_apply (F x) x)
    rw [heq]
    rfl
  rw [he]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact Decay.det_smooth fun i j =>
    contDiffAt_pi.mp (hd.contDiffAt.clm_apply (contDiffAt_const (c := Flat.unit j))) i

@[simp] theorem linkJac_zero : linkJac 0 = 1 := by
  obtain ⟨r,hr,hi⟩ := angle_rotate
  have he : move (rotate 0)⁻¹ =ᶠ[𝓝 (0 : Color)] id := by
    filter_upwards [ball_mem_nhds (0 : Color) hr] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [move,rotate_zero,inv_one,mul_one,hi x hx,id]
  rw [linkJac,he.fderiv_eq,fderiv_id]
  exact LinearMap.det_id

theorem linkJac_move (g : SU2) (x : Color) (hg : gap (rotate x * g) < Chart.width/4) :
    linkJac (move g x) * (fderiv ℝ (move g) x).det = linkJac x := by
  have hc : Continuous (fun w => gap (rotate w * g)) :=
    continuous_gap.comp (continuous_rotate.mul continuous_const)
  have he : move (rotate (move g x))⁻¹ ∘ move g =ᶠ[𝓝 x] move (rotate x)⁻¹ := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hg)] with w hw
    simp only [Function.comp_apply,move,rotate_angle hg,rotate_angle hw,mul_inv_rev]
    rw [← mul_assoc,mul_inv_cancel_right]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (move_deriv _ _) (move_deriv _ _)] at hd
  unfold linkJac
  rw [← hd]
  exact (LinearMap.det_comp _ _).symm

end KS.Cube
