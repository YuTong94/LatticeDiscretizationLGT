import KSRefinement.SelectedGraph
import KSRefinement.EnergyWell

/-!
# The gradient in the dependent variable of a parametrized energy

Joint derivatives bound derivatives of the whole gradient in the
sup norm. Differentiation in the dependent variable yields the exact
Hessian used by the stationary point theorem.
-/
noncomputable section
namespace KS.Smooth
open Flat Decay Filter Topology
open scoped Matrix
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [DecidableEq I]
  {n : ℕ} {A B C D a b K η V : ℝ} {x : E} {y : I → ℝ} {f : E → I → ℝ}
  {P : E × (I → ℝ) → ℝ}

def verticalGrad (P : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) :=
  gradVec (fun y => P (p.1,y)) p.2

theorem vertical_apply {p : E × (I → ℝ)} (hp : DifferentiableAt ℝ P p) (i : I) :
    verticalGrad P p i = fderiv ℝ P p (0,unit i) := by
  rcases p with ⟨a,z⟩
  have hd := hp.hasFDerivAt.comp z ((hasFDerivAt_const a z).prodMk
    (hasFDerivAt_id z))
  exact DFunLike.congr_fun hd.fderiv (unit i)

theorem vertical_bound {p : E × (I → ℝ)} (hp : AtBound (n+1) P p A) :
    AtBound n (verticalGrad P) p A := by
  refine AtBound.pi hp.nonneg fun i => ?_
  have hu : ‖((0:E),unit i)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨by simp,(unit_norm i).le⟩
  apply (hp.fixedDir_le hu).congr
  filter_upwards [hp.smooth.eventually (by simp)] with z hz
  exact vertical_apply (hz.differentiableAt (by simp)) i

theorem vertical_hessian (hp : AtBound (n+2) P (x,y) A) (v : I → ℝ) :
    fderiv ℝ (verticalGrad P) (x,y) (0,v) = hessian (fun z => P (x,z)) y *ᵥ v := by
  have hv := (vertical_bound hp).smooth.differentiableAt (by simp)
  have hd := hv.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  have hs : ContDiffAt ℝ 2 (fun z => P (x,z)) y := by
    have h := (hp.lower (show 2 ≤ n+2 by omega)).smooth
    exact (show ContDiffAt ℝ 2 P (x,y) by simpa using h).comp y
      (contDiffAt_const.prodMk contDiffAt_id)
  exact DFunLike.congr_fun (hd.unique (gradVec_derivative hs)) v

end KS.Smooth
