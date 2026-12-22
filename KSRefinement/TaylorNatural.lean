import KSRefinement.TaylorBall

/-!
# Naturality of the first two coefficients under linear maps

All smoothness hypotheses are local. In particular the charts
need only be smooth on a neighborhood of the origin.
-/
noncomputable section
namespace KS.Smooth
open Metric Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : E → F} {x y : E} {r C : ℝ}

variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {g : E → F}

theorem first_natural (hf : DifferentiableAt ℝ f 0) (L : G →L[ℝ] E) (P : F →L[ℝ] H) (v : G) :
    fderiv ℝ (P ∘ f ∘ L) 0 v = P (fderiv ℝ f 0 (L v)) := by
  have hd := (show DifferentiableAt ℝ f (L 0) by rw [map_zero]; exact hf)
  rw [fderiv_comp _ P.differentiableAt (hd.comp _ L.differentiableAt),
    fderiv_comp _ hd L.differentiableAt,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv,map_zero]
  rfl

theorem second_natural (hf : ContDiffAt ℝ 2 f 0) (L : G →L[ℝ] E)
    (P : F →L[ℝ] H) (u v : G) :
    fderiv ℝ (fderiv ℝ (P ∘ f ∘ L)) 0 u v = P (fderiv ℝ (fderiv ℝ f) 0 (L u) (L v)) := by
  let A := ContinuousLinearMap.apply ℝ F (L v)
  let B := ContinuousLinearMap.apply ℝ H v
  let D := P.comp A
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have he : B ∘ fderiv ℝ (P ∘ f ∘ L) =ᶠ[𝓝 0] D ∘ fderiv ℝ f ∘ L := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with x hx
    have hd : DifferentiableAt ℝ f (L x) := hx.differentiableAt (by norm_num)
    simp only [Function.comp_apply]
    rw [fderiv_comp _ P.differentiableAt (hd.comp _ L.differentiableAt),
      fderiv_comp _ hd L.differentiableAt,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv]
    rfl
  have hs : ContDiffAt ℝ 2 (P ∘ f ∘ L) 0 :=
    P.contDiff.contDiffAt.comp _ ((show ContDiffAt ℝ 2 f (L 0) by rwa [map_zero]).comp _
      L.contDiff.contDiffAt)
  have hd : DifferentiableAt ℝ (fderiv ℝ (P ∘ f ∘ L)) 0 :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) u
  rw [fderiv_comp _ B.differentiableAt hd,ContinuousLinearMap.fderiv,first_natural hf'] at hh
  exact hh

theorem second_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hz
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

end KS.Smooth
