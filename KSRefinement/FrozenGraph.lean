import KSRefinement.BoundedApplication
import KSRefinement.ForwardJet
import KSRefinement.Subexponential

/-!
# First variation with the inverse frozen at the evaluation point

The coefficient of the highest unknown derivative vanishes at the
base point. This uses only a left inverse in the dependent variable.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {A B C D : ℝ} {x : E}
variable {f : E → F} {P : E × F → G} {T : G →L[ℝ] F}

def alongGraph (P : E × F → G) (f : E → F) (y : E) := fderiv ℝ P (y, f y)

theorem alongGraph_zero (hP : ContDiffAt ℝ (↑(n+1:ℕ)) P (x,f x))
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0) :
    ∀ᶠ y in 𝓝 x, ∀ u, alongGraph P f y (u,fixedDir f u y) = 0 := by
  have hc : ContinuousAt (fun y => (y,f y)) x :=
    continuousAt_id.prodMk_nhds hf.continuousAt
  filter_upwards [hc.eventually (hP.eventually (by simp)),hf.eventually (by simp),
    (show (fun y => P (y,f y)) =ᶠ[𝓝 x] fun _ => 0 from he).eventuallyEq_nhds]
    with y hq hg hj
  have hd := (hq.differentiableAt (by simp)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hg.differentiableAt (by simp)).hasFDerivAt)
  have heq := hd.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:G) y).congr_of_eventuallyEq hj)
  exact fun u => DFunLike.congr_fun heq u

theorem frozen_derivative (hP : ContDiffAt ℝ (↑(n+1:ℕ)) P (x,f x))
    (hf : ContDiffAt ℝ (↑(n+1:ℕ)) f x) (he : ∀ᶠ y in 𝓝 x, P (y,f y) = 0)
    (ht : ∀ v, T (alongGraph P f x (0,v)) = v) (u : E) :
    fixedDir f u =ᶠ[𝓝 x] fun y =>
      -T (alongGraph P f x (u,0) + (alongGraph P f y - alongGraph P f x) (u,fixedDir f u y)) := by
  filter_upwards [alongGraph_zero hP hf he] with y hy
  let v := fixedDir f u y
  have h : (u,v) = (u,0) + (0,v) := by simp
  rw [ContinuousLinearMap.sub_apply,hy,zero_sub]
  change v = -T (alongGraph P f x (u,0) + -alongGraph P f x (u,v))
  rw [h,map_add,map_add,map_neg,map_add,ht]
  abel

end KS.Smooth
