import KSRefinement.TaylorNatural

/-!
# Recovering joint derivatives from equality on individual fibers

The neighborhood in the second variable can depend on the first.
First differentiate on each fiber. Equality on the zero section
also fixes horizontal derivatives. Differentiating the resulting
identity along the zero section gives the mixed derivatives.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E × F → G}

def SeparateGerm (f g : E × F → G) :=
  ∀ᶠ x in 𝓝 (0:E), (fun y => f (x,y)) =ᶠ[𝓝 (0:F)] (fun y => g (x,y))

namespace SeparateGerm

theorem section_deriv (h : SeparateGerm f g)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    (fun x => fderiv ℝ f (x,0)) =ᶠ[𝓝 (0:E)] (fun x => fderiv ℝ g (x,0)) := by
  have h₀ : (fun x => f (x,0)) =ᶠ[𝓝 (0:E)] (fun x => g (x,0)) :=
    h.mono fun _ hx => hx.self_of_nhds
  have ht : Tendsto (fun x : E => (x,(0:F))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h,h₀.eventuallyEq_nhds,ht.eventually (hf.eventually (by simp)),
    ht.eventually (hg.eventually (by simp))] with x hx hy hf' hg'
  have h₁ : DifferentiableAt ℝ f (x,0) := hf'.differentiableAt (by norm_num)
  have h₂ : DifferentiableAt ℝ g (x,0) := hg'.differentiableAt (by norm_num)
  have hh := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (0:F) x)
  have hv := (hasFDerivAt_const (𝕜 := ℝ) x (0:F)).prodMk (hasFDerivAt_id (0:F))
  have ha := (h₁.hasFDerivAt.comp x hh).unique
    ((h₂.hasFDerivAt.comp x hh).congr_of_eventuallyEq hy)
  have hb := (h₁.hasFDerivAt.comp 0 hv).unique
    ((h₂.hasFDerivAt.comp 0 hv).congr_of_eventuallyEq hx)
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  rw [show (u,v) = (u,(0:F)) + ((0:E),v) by simp,map_add,map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun ha u) (DFunLike.congr_fun hb v)

theorem first (h : SeparateGerm f g)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    fderiv ℝ f 0 = fderiv ℝ g 0 :=
  (h.section_deriv hf hg).self_of_nhds

theorem second (h : SeparateGerm f g)
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ g) 0 := by
  let L := ContinuousLinearMap.inl ℝ E F
  let R := ContinuousLinearMap.inr ℝ E F
  have h₁ : fderiv ℝ f ∘ L =ᶠ[𝓝 0] fderiv ℝ g ∘ L := h.section_deriv hf hg
  have h₂ : f ∘ R =ᶠ[𝓝 0] g ∘ R := h.self_of_nhds
  have hd : ∀ u, fderiv ℝ (fderiv ℝ f) 0 (L u) =
      fderiv ℝ (fderiv ℝ g) 0 (L u) := by
    have df : DifferentiableAt ℝ (fderiv ℝ f) (L 0) := by
      rw [map_zero]
      exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have dg : DifferentiableAt ℝ (fderiv ℝ g) (L 0) := by
      rw [map_zero]
      exact (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have he := h₁.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ df L.differentiableAt,fderiv_comp _ dg L.differentiableAt,
      ContinuousLinearMap.fderiv,map_zero] at he
    exact DFunLike.congr_fun he
  have hv (u v : F) : fderiv ℝ (fderiv ℝ f) 0 (R u) (R v) =
      fderiv ℝ (fderiv ℝ g) 0 (R u) (R v) := by
    let I := ContinuousLinearMap.id ℝ G
    have he : I ∘ f ∘ R =ᶠ[𝓝 0] I ∘ g ∘ R := h₂
    have he' : fderiv ℝ (I ∘ f ∘ R) =ᶠ[𝓝 0] fderiv ℝ (I ∘ g ∘ R) :=
      he.eventuallyEq_nhds.mono fun _ hx => hx.fderiv_eq
    have hh := DFunLike.congr_fun (DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) u) v
    rw [second_natural hf,second_natural hg] at hh
    exact hh
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  have hs (a : E) (b : F) : (a,b) = L a + R b := by simp [L,R]
  rw [hs u v,map_add,map_add,hd]
  congr 1
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  rw [hs a b,map_add,map_add,hv,hf.isSymmSndFDerivAt (by norm_num) (R v) (L a),
    hg.isSymmSndFDerivAt (by norm_num) (R v) (L a),hd]

end SeparateGerm
end KS.Smooth
