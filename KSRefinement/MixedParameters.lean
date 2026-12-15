import KSRefinement.HessianLipschitz

/-!
# Parameter continuity of higher directional derivatives

Only a finite-dimensional family of directions is varied at a time.
The parameter space itself can carry the topology of pointwise
convergence. The local representation uses a smooth map with
continuously varying arguments.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}

theorem iterated_linear_at (L : E →L[ℝ] F) {f : F → G} {x : E}
    (hf : ContDiffAt ℝ n f (L x)) (m : Fin n → E) :
    iteratedFDeriv ℝ n (f ∘ L) x m = iteratedFDeriv ℝ n f (L x) (fun i => L (m i)) := by
  obtain ⟨s,hs,hd⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hs
  have hp := ho.preimage L.continuous
  rw [← iteratedFDerivWithin_of_isOpen n hp (show x ∈ L ⁻¹' U from hx),
    L.iteratedFDerivWithin_comp_right (hd.mono hu) ho.uniqueDiffOn hp.uniqueDiffOn hx le_rfl,
    iteratedFDerivWithin_of_isOpen n ho hx]
  rfl

theorem iterated_affine_at (L : E →L[ℝ] F) {f : F → G} {x : F}
    (hf : ContDiffAt ℝ n f x) (m : Fin n → E) :
    iteratedFDeriv ℝ n (fun t => f (x + L t)) 0 m =
      iteratedFDeriv ℝ n f x (fun i => L (m i)) := by
  have hv : ContDiffAt ℝ n (fun y => f (x+y)) (L 0) :=
    ContDiffAt.comp _ (by simpa using hf : ContDiffAt ℝ n f (x+L 0))
      (contDiffAt_const.add contDiffAt_id)
  simpa only [Function.comp_def,iteratedFDeriv_comp_add_left,map_zero,add_zero] using
    iterated_linear_at L hv m

variable {P : Type} [TopologicalSpace P] {p : P} {f : P → E → F}

def Parametric (n : ℕ) (f : P → E → F) (p : P) :=
  ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D)
    (u : P → D) (H : D × E → F), ContinuousAt u p ∧ ContDiffAt ℝ n H (u p,0) ∧
    ∀ᶠ q in 𝓝 p, f q =ᶠ[𝓝 0] fun t => H (u q,t)

namespace Parametric

theorem const {u : P → F} (h : ContinuousAt u p) :
    Parametric n (fun q (_ : E) => u q) p :=
  ⟨F,_,_,u,Prod.fst,h,contDiff_fst.contDiffAt,Eventually.of_forall fun _ => .rfl⟩

theorem variable_map {g : E → F} (h : ContDiffAt ℝ n g 0) :
    Parametric n (fun (_ : P) => g) p :=
  ⟨ℝ,_,_,fun _ => 0,fun x => g x.2,continuousAt_const,
    h.comp (f := Prod.snd) ((0:ℝ),(0:E)) contDiff_snd.contDiffAt,Eventually.of_forall fun _ => .rfl⟩

theorem pair {g : P → E → G} (hf : Parametric n f p) (hg : Parametric n g p) :
    Parametric n (fun q t => (f q t,g q t)) p := by
  obtain ⟨A,_,_,u,H,hu,hh,he⟩ := hf
  obtain ⟨B,_,_,v,K,hv,hk,hf⟩ := hg
  refine ⟨A × B,inferInstance,inferInstance,fun q => (u q,v q),fun x => (H (x.1.1,x.2),K (x.1.2,x.2)),
    hu.prodMk_nhds hv,?_,?_⟩
  · exact (hh.comp (f := fun x : (A × B) × E => (x.1.1,x.2)) _ ((contDiff_fst.fst.prodMk contDiff_snd).contDiffAt)).prodMk
      (hk.comp (f := fun x : (A × B) × E => (x.1.2,x.2)) _ ((contDiff_fst.snd.prodMk contDiff_snd).contDiffAt))
  filter_upwards [he,hf] with q h1 h2
  filter_upwards [h1,h2] with x hx hy
  exact Prod.ext hx hy

theorem comp (hf : Parametric n f p) {g : F → G} (hg : ContDiffAt ℝ n g (f p 0)) :
    Parametric n (fun q t => g (f q t)) p := by
  obtain ⟨D,_,_,u,H,hu,hh,he⟩ := hf
  rw [he.self_of_nhds.eq_of_nhds] at hg
  exact ⟨D,_,_,u,g ∘ H,hu,hg.comp _ hh,he.mono fun _ h => h.mono fun _ e => congrArg g e⟩

theorem congr (hf : Parametric n f p) {g : P → E → F}
    (hg : ∀ᶠ q in 𝓝 p, g q =ᶠ[𝓝 0] f q) : Parametric n g p := by
  obtain ⟨D,_,_,u,H,hu,hh,he⟩ := hf
  exact ⟨D,_,_,u,H,hu,hh,(hg.and he).mono fun _ h => h.1.trans h.2⟩

theorem base (hf : Parametric n f p) : ContinuousAt (fun q => f q 0) p := by
  obtain ⟨D,_,_,u,H,hu,hh,he⟩ := hf
  have hu' : ContinuousAt (fun q => (u q,(0:E))) p := hu.prodMk_nhds continuousAt_const
  exact (hh.continuousAt.comp (f := fun q => (u q,(0:E))) hu').congr_of_eventuallyEq
    (he.mono fun _ h => h.eq_of_nhds)

theorem smooth (hf : Parametric n f p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ n (f q) 0 := by
  obtain ⟨D,_,_,u,H,hu,hh,he⟩ := hf
  filter_upwards [he,(hu.prodMk_nhds continuousAt_const).eventually
    (hh.eventually (by simp))] with q hq hd
  exact (hd.comp _ (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq hq

theorem higher (hf : Parametric (n+1) f p) (m : Fin n → E) :
    ContinuousAt (fun q => iteratedFDeriv ℝ n (f q) 0 m) p := by
  obtain ⟨D,_,_,u,H,hu,hh,he⟩ := hf
  let L := ContinuousLinearMap.inr ℝ D E
  let v (q : P) := (u q,(0:E))
  have hv : ContinuousAt v p := hu.prodMk_nhds continuousAt_const
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n H) (v p) := by
    rw [← differentiableWithinAt_univ,← iteratedFDerivWithin_univ]
    exact (hh.contDiffWithinAt (s := Set.univ)).differentiableWithinAt_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) (by simpa using uniqueDiffOn_univ (𝕜 := ℝ) (E := D × E))
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => D × E) F (fun i => L (m i))
  refine (A.continuous.continuousAt.comp (hd.continuousAt.comp hv)).congr_of_eventuallyEq ?_
  filter_upwards [he,hv.eventually (hh.eventually (by simp))] with q hq hh'
  rw [iterated_eq hq]
  have hg : ContDiffAt ℝ n H (v q) := hh'.of_le (by exact_mod_cast Nat.le_succ n)
  have hl : (fun t => H (u q,t)) = fun t => H (v q + L t) := by
    funext t
    simp [v,L]
  rw [hl,iterated_affine_at L hg]
  rfl

end Parametric
end KS.Smooth
