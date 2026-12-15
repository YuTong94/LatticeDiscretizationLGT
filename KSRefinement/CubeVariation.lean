import KSRefinement.CubeSites

/-!
# Joint derivatives of the stationary redistribution on cubic tori

Differentiation in the slice direction is evaluation of the joint
derivative on a vector with zero background component. This keeps
the estimate independent of the number of variables in the slice.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

variable {B : Interaction S} (G : ShellChart B k) {v w : ℕ → ℝ}

theorem cube_site_at_center (hs : 0 < s) (hu : Subexponential u) (hv : Subexponential v)
    (hf : Q.SiteBoundsOnCubes n s u) (hg : Q.CenterBoundsOnCubes n s v) :
    ∃ D : ℕ → ℝ, Subexponential D ∧ ∀ m i z x, ‖x‖ < s →
      AtBound n (fun y => Q.siteEnergy m (cubeInput i y) z (Q.cubeCenter m i y)) x (D i) := by
  have ha := (Subexponential.const hs.le).max (Subexponential.const zero_le_one)
  refine ⟨_,hu.compose (ha.max hv) n,?_⟩
  intro m i z x hx
  exact AtBound.comp (f := fun y => (y,Q.cubeCenter m i y)) (x := x)
    (hf m i z x hx) ((AtBound.identity hx.le n).prod (hg m i x hx))

theorem slice_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E × F → ℝ} {x : E} {z : F}
    (hp : DifferentiableAt ℝ P (x,z)) (v : F) :
    fderiv ℝ (fun w => P (x,w)) z v = fderiv ℝ P (x,z) (0,v) :=
  DFunLike.congr_fun (hp.hasFDerivAt.comp z
    ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))).fderiv v

theorem cube_variation (hs : 0 < s) (hu : Subexponential u) (hv : Subexponential v)
    (hw : Subexponential w) (hf : G.SiteBoundsOnCubes (n+1) s u)
    (hg : G.CenterBoundsOnCubes n s v) (hq : Q.CenterBoundsOnCubes n s w) :
    ∃ D : ℕ → ℝ, Subexponential D ∧ ∀ m i z x, ‖x‖ < s →
      AtBound n (fun y => G.siteSlope m (cubeInput i y)
        (Q.centerGap G m (cubeInput i y)) z) x (D i) := by
  have ha := (Subexponential.const hs.le).max (Subexponential.const zero_le_one)
  have hb := hu.compose (ha.max hv) n
  have hd := (Subexponential.const (le_refl (0:ℝ))).max (hw.add hv)
  refine ⟨_,((Subexponential.const (by positivity : 0 ≤ (2:ℝ)^n)).mul hb).mul hd,?_⟩
  intro m i z x hx
  have hL := AtBound.comp (f := fun y => (y,G.cubeCenter m i y)) (x := x)
    (hf m i z x hx).derivative ((AtBound.identity hx.le n).prod (hg m i x hx))
  have hd' := (AtBound.const (le_of_eq (show ‖(0:LogField)‖ = 0 by simp))).prod
    ((hq m i x hx).sub (hg m i x hx))
  apply (hL.clm_apply hd').congr
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with y hy
  exact slice_direction ((hf m i z y hy).smooth.differentiableAt (by simp)) _

end KS.Tile.ShellChart
