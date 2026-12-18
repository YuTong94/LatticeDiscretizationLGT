import KSRefinement.HardSmooth
import KSRefinement.HessianPullback

/-!
# Second derivative of the solution of the hard equation

Differentiate the identity for the rectified coordinate twice.
Only the original second derivative and the same inverse as for the
first derivative occur.
-/
noncomputable section
namespace KS
open Filter Topology
open scoped Matrix

namespace Flat
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem d2_linear (A : E →L[ℝ] F) (x : E) : fderiv ℝ (fderiv ℝ A) x = 0 := by
  rw [show fderiv ℝ A = fun _ => A from funext fun _ => A.hasFDerivAt.fderiv]
  exact fderiv_const_apply _

theorem d2_affine {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (K : E →L[ℝ] G)
    (R : F →L[ℝ] G) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => K y + R (f y))) x u v =
      R (fderiv ℝ (fderiv ℝ f) x u v) := by
  have hd := R.contDiff.contDiffAt.comp x hf
  have h := fun_iteratedFDeriv_add_apply (i := 2) K.contDiff.contDiffAt hd
  have he := congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) G =>
    A ![u,v]) h
  simp only [_root_.add_apply,iteratedFDeriv_two_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,d2_linear,_root_.zero_apply,
    zero_add] at he
  rw [d2_comp R.contDiff.contDiffAt hf,d2_linear,_root_.zero_apply,
    _root_.zero_apply,zero_add,R.hasFDerivAt.fderiv] at he
  exact he

theorem d2_of_linear {g : E → F} {x : E} (K : E →L[ℝ] F)
    (he : g =ᶠ[𝓝 x] K) (u v : E) :
    fderiv ℝ (fderiv ℝ g) x u v = 0 := by
  rw [he.fderiv.fderiv_eq,d2_linear]
  rfl

end Flat
namespace Decay
open Flat
variable {X Y Z : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [PseudoMetricSpace Z] {p : X → Z} {L : Matrix Y X ℝ} {R : Matrix X Y ℝ}
    {f : (X → ℝ) → Y → ℝ} {r η : ℝ} {y z : X → ℝ}

theorem rectify_second (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (hf : ContDiffAt ℝ 2 f z)
    (u v : X → ℝ) :
    fderiv ℝ (fderiv ℝ (rectify L R f)) z u v = R *ᵥ fderiv ℝ (fderiv ℝ f) z u v := by
  rw [show rectify L R f = _ from funext (rectify_eq L R f)]
  have h := d2_affine hf (Matrix.toLin' (1-R*L)).toContinuousLinearMap
    (Matrix.toLin' R).toContinuousLinearMap u v
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply] at h
  exact h

def levelNormal (L : Matrix Y X ℝ) (R : Matrix X Y ℝ) (f : (X → ℝ) → Y → ℝ)
    (z : X → ℝ) := (1 + liftMatrix L R f z)⁻¹ * R

theorem LevelChart.second (h : LevelChart p L R f r η)
    (hs : ‖(1-R*L) *ᵥ y‖ + ‖R *ᵥ f 0‖ < r/2) (u v : X → ℝ) :
    let g := levelMap L R f r
    let z := g y
    let D := levelMatrix L R f z
    fderiv ℝ (fderiv ℝ g) y u v =
      -(levelNormal L R f z *ᵥ fderiv ℝ (fderiv ℝ f) z (D *ᵥ u) (D *ᵥ v)) := by
  let g := levelMap L R f r
  let K := (Matrix.toLin' (1-R*L)).toContinuousLinearMap
  have hh : (rectify L R f ∘ g) =ᶠ[𝓝 y] K := by
    have hh : Continuous (fun w => ‖K w‖ + ‖R *ᵥ f 0‖) := K.continuous.norm.add continuous_const
    filter_upwards [hh.continuousAt.eventually (gt_mem_nhds
      (show ‖K y‖ + ‖R *ᵥ f 0‖ < r/2 from hs))] with w hw
    exact h.forward hw
  have hy := d2_of_linear K hh u v
  have hz : ‖g y‖ ≤ r := (h.solve hs).1.le
  obtain ⟨he,hg⟩ := h.level_smooth hs
  unfold g at hy hz
  rw [d2_comp (h.smooth_forward hz 2) (hg 2),rectify_second L R (h.smooth _ hz 2),
    (rectify_derivative L R (h.diff hz)).fderiv,he.fderiv] at hy
  let J := 1 + liftMatrix L R f (g y)
  let D := levelMatrix L R f (g y)
  change R *ᵥ fderiv ℝ (fderiv ℝ f) (g y) (D *ᵥ u) (D *ᵥ v) +
    J *ᵥ fderiv ℝ (fderiv ℝ g) y u v = 0 at hy
  have hu := congrArg (fun v => J⁻¹ *ᵥ v) (eq_neg_of_add_eq_zero_right hy)
  simp only [Matrix.mulVec_neg,Matrix.mulVec_mulVec,show J⁻¹ * J = 1 from (h.inverse hz).2.1,
    Matrix.one_mulVec] at hu
  exact hu

end Decay
end KS
