import KSRefinement.RatioCenter

/-!
# Stationary substitution in a joint estimate

The incoming ratios affect both the function and its evaluation
point. Work in the original product norm so that replacing the
center costs its displacement in the sup norm.
-/
noncomputable section
namespace KS.Smooth
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x y : E} {C s : ℝ}

theorem AtBound.ball_change (h : ∀ z, ‖z‖ < s → AtBound 1 f z C)
    (hx : ‖x‖ < s) (hy : ‖y‖ < s) : ‖f x - f y‖ ≤ C * ‖x-y‖ :=
  (convex_ball (0:E) s).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (h z (mem_ball_zero_iff.mp hz)).smooth.differentiableAt (by simp))
    (fun z hz => (h z (mem_ball_zero_iff.mp hz)).derivative.value)
    (mem_ball_zero_iff.mpr hy) (mem_ball_zero_iff.mpr hx)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem norm_vertical (x : E) (y z : F) : ‖(x,y)-(x,z)‖ = ‖y-z‖ := by
  change ‖(x-x,y-z)‖ = _
  rw [Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg _)]

end KS.Smooth

namespace KS.Block
open Trial
open Iteration Rooted Real Finset Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {p q ν : ℝ} {d : Degree 5} {E : Type} [NormedAddCommGroup E]
  {f g : ℕ → E} {X : ℕ → Jets}


theorem Schedule.Allows.quadratic_compared (h : S.Allows p) : S.quadraticOnly.ComparedAt p := by
  intro d
  by_cases hd : d.Gaussian
  · rw [principal_of_gaussian d hd]
    simpa only [principal_value,Schedule.quadratic] using! h.quadratic_rate
  have he : (fun i => S.quadraticOnly.atRatio i d) = fun _ => 0 :=
    funext fun i => by rw [Schedule.quadratic_at S.quadraticOnly i d,ite_eq_right hd]
  rw [he]
  exact MeshRate.zero _ _

end KS.Block

noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

theorem centered_site_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
      ∀ i j l n z x, ‖x‖ < s →
        ‖Q.cubeSite (j+S.k*n) i z (x,Q.cubeCenter (j+S.k*n) i x) -
          Q.cubeSite (l+S.k*n) i z (x,Q.cubeCenter (l+S.k*n) i x)‖ ≤
          u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.site_comparison h 0
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.planted_sites hA 1
  obtain ⟨c,hc,w,hw,h₃⟩ := Q.center_comparison h
  obtain ⟨s,hs,_,hh⟩ := Q.small_center_graph (lt_min ha hb)
  refine ⟨_,lt_min hc hs,_,hu.add (hv.mul hw),?_⟩
  intro i j l n z x hx
  obtain ⟨hc',hs'⟩ := lt_min_iff.mp hx
  let I := j+S.k*n
  let J := l+S.k*n
  let y := (x,Q.cubeCenter I i x)
  let t := (x,Q.cubeCenter J i x)
  have hy := lt_min_iff.mp (hh I i x hs')
  have ht := lt_min_iff.mp (hh J i x hs')
  have he : ‖y-t‖ = ‖Q.cubeCenter I i x - Q.cubeCenter J i x‖ := by
    exact norm_vertical x _ _
  have h₄ := AtBound.ball_change (h₂ J i z) hy.2 ht.2
  change ‖Q.cubeSite J i z y - Q.cubeSite J i z t‖ ≤ v i * ‖y-t‖ at h₄
  rw [he] at h₄
  rw [add_mul,mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q.cubeSite J i z y) _).trans
    (add_le_add (h₁ i j l n z y hy.1).value (h₄.trans
      (mul_le_mul_of_nonneg_left (h₃ i j l n x hc') (hv.nonneg _))))

end KS.Tile.ShellChart
