import KSRefinement.SeparateGerm

/-!
# Differentiating a symmetry seen in each fiber
-/
noncomputable section
namespace KS.Smooth
open Filter Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E × F → G}

theorem SeparateGerm.symmetry (hf : ContDiffAt ℝ 2 f 0)
    {L : E × F →L[ℝ] E × F} {P : G →L[ℝ] G}
    (he : SeparateGerm (f ∘ L) (P ∘ f)) :
    (∀ x, fderiv ℝ f 0 (L x) = P (fderiv ℝ f 0 x)) ∧
    (∀ x y, fderiv ℝ (fderiv ℝ f) 0 (L x) (L y) = P (fderiv ℝ (fderiv ℝ f) 0 x y)) := by
  have h₁ : ContDiffAt ℝ 2 (f ∘ L) 0 :=
    (show ContDiffAt ℝ 2 f (L 0) by rwa [map_zero]).comp _ L.contDiff.contDiffAt
  have h₂ : ContDiffAt ℝ 2 (P ∘ f) 0 := P.contDiff.contDiffAt.comp _ hf
  let I := ContinuousLinearMap.id ℝ G
  let J := ContinuousLinearMap.id ℝ (E × F)
  constructor
  · intro x
    have hh : fderiv ℝ (I ∘ f ∘ L) 0 x = fderiv ℝ (P ∘ f ∘ J) 0 x :=
      DFunLike.congr_fun (he.first h₁ h₂) x
    rw [first_natural (hf.differentiableAt (by norm_num)),
        first_natural (hf.differentiableAt (by norm_num))] at hh
    exact hh
  intro x y
  have hh : fderiv ℝ (fderiv ℝ (I ∘ f ∘ L)) 0 x y = fderiv ℝ (fderiv ℝ (P ∘ f ∘ J)) 0 x y :=
    DFunLike.congr_fun (DFunLike.congr_fun (he.second h₁ h₂) x) y
  rw [second_natural hf,second_natural hf] at hh
  exact hh

end KS.Smooth
