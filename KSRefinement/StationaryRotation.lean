import KSRefinement.FrameComparison

/-!
# Covariance of the stationary point and its classical density

Differentiate the local energy identity on a neighborhood, then
apply uniqueness inside the other chart. This also identifies the
individual inherited site contributions exactly.
-/
noncomputable section
namespace KS.Decay.Rotation
open Flat Filter Topology
open scoped Matrix

variable {J : Type} [Fintype J] [DecidableEq J]
  {f g : (J → ℝ) → ℝ} {x : J → ℝ} {R : Rotation J}

theorem grad (h : f =ᶠ[𝓝 x] g ∘ R.op) (hg : DifferentiableAt ℝ g (R.op x)) :
    gradVec g (R.op x) = R.op (gradVec f x) := by
  have he : gradVec f x = gradVec (g ∘ R.op) x := by
    funext i
    rw [gradVec,gradVec,h.fderiv_eq]
  have hm : (Matrix.toLin' R.mat).toContinuousLinearMap = R.op := by
    ext u i
    exact congrFun (R.mulVec u) i
  have hd : HasFDerivAt R.op (Matrix.toLin' R.mat).toContinuousLinearMap x := by
    rw [hm]
    exact R.op.hasFDerivAt
  rw [he,gradVec_comp hg hd,← R.mulVec (R.matᵀ *ᵥ _),Matrix.mulVec_mulVec,R.right,Matrix.one_mulVec]

theorem second (h : f =ᶠ[𝓝 x] g ∘ R.op)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (R.op x)) :
    R.Carries R (hessian f x) (hessian g (R.op x)) := by
  have he : gradVec g ∘ R.op =ᶠ[𝓝 x] R.op ∘ gradVec f := by
    filter_upwards [h.eventuallyEq_nhds,R.op.continuous.continuousAt.eventually
      (hg.eventually (by norm_num))] with y hy hd
    exact grad hy (hd.differentiableAt (by norm_num))
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (gradVec_derivative hg).differentiableAt R.op.differentiableAt,
    fderiv_comp _ R.op.differentiableAt (gradVec_derivative hf).differentiableAt,
    (gradVec_derivative hf).fderiv,(gradVec_derivative hg).fderiv,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.fderiv] at hh
  exact carries_of_apply fun v => DFunLike.congr_fun hh v

end KS.Decay.Rotation

namespace KS.Tile.ShellChart
open Flat Axial Grid Decay Filter Topology Trial Block Cube
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} {Q : ShellChart A k}

namespace FrameComparison
variable (h : Q.FrameComparison m U W g)
include h

theorem local_energy : Q.energy m U =ᶠ[𝓝 (Q.center m U)]
    Q.energy m W ∘ (sourceSpin N T k g).op := by
  filter_upwards [h.nearby] with y hy
  exact (h.energy hy).symm

theorem center_eq :
    Q.center m W = (sourceSpin N T k g).op (Q.center m U) := by
  have ha := (Q.center_control h.left m).1
  have hb := (Q.center_control h.right m).1
  have hm : ‖(sourceSpin N T k g).op (Q.center m U)‖ ≤ 2*Q.d.a :=
    (spin_bound _ _).trans (by linarith [h.room.1,Q.d.radius])
  refine (hb.minimum.unique _ hm ?_).symm
  rw [Rotation.grad h.local_energy ((hb.smooth _ hm 1).differentiableAt (by simp)),
    ha.minimum.stationary,map_zero]

theorem free_eq : Q.solution W (Q.center m W) =
    (sourceSpin N T k g).op (Q.solution U (Q.center m U)) := by
  rw [h.center_eq,h.solution h.room]

theorem minimum_field : Q.fieldAtMin m W =
    Axial.gauge (g ∘ Cover.cell (2^k)) (Q.fieldAtMin m U) := by
  rw [fieldAtMin,h.center_eq,h.field h.room]
  rfl

theorem old (t : ℝ) {v : Jets} (hc : ColorInvariant S.μ v) :
    Q.oldRoot m W t v = Q.oldRoot m U t v := by
  simp only [oldRoot,h.minimum_field,scaledRoot,hc.gauge]

theorem classical : Q.classicalRoot m W = Q.classicalRoot m U := h.old 0 h.color

theorem inherited (j : ℕ) : Q.inheritedRoot m W j = Q.inheritedRoot m U j :=
  h.old 1 (h.color.loop _)

end FrameComparison
end KS.Tile.ShellChart
