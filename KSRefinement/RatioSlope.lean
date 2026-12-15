import KSRefinement.RatioShift

/-!
# The first variations at two stationary points

The reference slopes are tested on the difference of the two centers
in the classical correction. This step compares the linear functionals
before those directions are substituted.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

theorem slope_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u v : ℕ → ℝ, Subexponential u ∧ Subexponential v ∧
    ∀ i j l n z x, ‖x‖ < s → ∀ r t : CubeSlice i k, ‖r‖ ≤ 1 →
      ‖Q.siteSlope (j+S.k*n) (cubeInput i x) r z -
        Q.siteSlope (l+S.k*n) (cubeInput i x) t z‖ ≤
        u i * ((S.s:ℝ)^(-p))^n + v i * ‖r-t‖ := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.site_comparison h 1
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.planted_sites hA 2
  obtain ⟨c,hc,w,hw,h₃⟩ := Q.center_comparison h
  obtain ⟨s,hs,_,hh⟩ := Q.small_center_graph (lt_min ha hb)
  refine ⟨_,lt_min hc hs,_,v,hu.add (hv.mul hw),hv,?_⟩
  intro i j l n z x hx r t hr
  obtain ⟨hc',hs'⟩ := lt_min_iff.mp hx
  let I := j+S.k*n
  let J := l+S.k*n
  let y := (x,Q.cubeCenter I i x)
  let y' := (x,Q.cubeCenter J i x)
  let f := Q.cubeSite I i z
  let g := Q.cubeSite J i z
  have hy := lt_min_iff.mp (hh I i x hs')
  have ht := lt_min_iff.mp (hh J i x hs')
  have df : DifferentiableAt ℝ f y := (h₂ I i z _ hy.2).smooth.differentiableAt (by norm_num)
  have dg : DifferentiableAt ℝ g y := (h₂ J i z _ hy.2).smooth.differentiableAt (by norm_num)
  have dg' : DifferentiableAt ℝ g y' := (h₂ J i z _ ht.2).smooth.differentiableAt (by norm_num)
  let e := ((S.s:ℝ)^(-p))^n
  have hd : ‖fderiv ℝ f y - fderiv ℝ g y'‖ ≤ (u i + v i * w i) * e := by
    have h₀ := (h₁ i j l n z y hy.1).derivative.value
    change ‖fderiv ℝ (fun y => f y - g y) y‖ ≤ u i * e at h₀
    rw [fderiv_sub df dg] at h₀
    have he : ‖y-y'‖ = ‖Q.cubeCenter I i x - Q.cubeCenter J i x‖ :=
      norm_vertical x _ _
    have h₄ : ‖fderiv ℝ g y - fderiv ℝ g y'‖ ≤ v i * ‖y-y'‖ :=
      AtBound.ball_change (fun a ha => (h₂ J i z a ha).derivative) hy.2 ht.2
    rw [he] at h₄
    rw [add_mul (u i),mul_assoc (v i)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ g y) _).trans (add_le_add h₀
      (h₄.trans (mul_le_mul_of_nonneg_left (h₃ i j l n x hc') (hv.nonneg _))))
  have hz : ‖fderiv ℝ g y'‖ ≤ v i := (h₂ J i z _ ht.2).derivative.value
  have he : ‖((0:LogField),r)‖ ≤ 1 := norm_prod_le_iff.mpr ⟨by simp,hr⟩
  change ‖fderiv ℝ (fun a => f (x,a)) y.2 r - fderiv ℝ (fun a => g (x,a)) y'.2 t‖ ≤ _
  rw [slice_direction df,slice_direction dg']
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ g y' (0,r)) _).trans (add_le_add ?_ ?_)
  · rw [← ContinuousLinearMap.sub_apply]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) he)).trans hd
  rw [← map_sub,← norm_vertical (0:LogField) r t]
  exact ((fderiv ℝ g y').le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

end KS.Tile.ShellChart
