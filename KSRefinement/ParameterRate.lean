import KSRefinement.SmoothWords

/-!
# Continuous variation of a partial derivative

The other parameters live in an arbitrary topological space. In
particular all cover fields carry the product topology. Only values
and derivatives at time zero are needed.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset

variable {P E F : Type} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : P} {f : P → ℝ → E}

structure Param (f : P → ℝ → E) (p : P) : Prop where
  base : ContinuousAt (fun y => f y 0) p
  diff : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ (f y) 0
  rate : ContinuousAt (fun y => deriv (f y) 0) p

namespace Param

theorem via {d : P → E} (h : ContinuousAt (fun y => f y 0) p)
    (hd : ContinuousAt d p) (h' : ∀ᶠ y in 𝓝 p, HasDerivAt (f y) (d y) 0) :
    Param f p :=
  ⟨h,h'.mono fun _ hy => hy.differentiableAt,
    hd.congr_of_eventuallyEq (h'.mono fun _ hy => hy.deriv)⟩

theorem const {u : P → E} (h : ContinuousAt u p) : Param (fun y _ => u y) p :=
  via h continuousAt_const (Eventually.of_forall fun y => hasDerivAt_const 0 (u y))

theorem affine {u v : P → E} (h : ContinuousAt u p) (h' : ContinuousAt v p) :
    Param (fun y t => u y + t • v y) p := by
  refine via (by simpa only [zero_smul,add_zero] using h) h' (Eventually.of_forall fun y => ?_)
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (v y)).const_add (u y)

theorem congr {g : P → ℝ → E} (hf : Param f p)
    (h : ∀ᶠ y in 𝓝 p, g y =ᶠ[𝓝 0] f y) : Param g p := by
  refine via (hf.base.congr_of_eventuallyEq (h.mono fun _ hy => hy.eq_of_nhds)) hf.rate ?_
  filter_upwards [hf.diff,h] with y hy h'
  exact hy.hasDerivAt.congr_of_eventuallyEq h'

theorem comp (hf : Param f p) {g : E → F} (hg : ContDiffAt ℝ 1 g (f p 0)) :
    Param (fun y t => g (f y t)) p := by
  have hg' := ((hg.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun y => f y 0) hf.base)
  have hd := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.continuousAt.comp
    (hg'.prodMk hf.rate)
  refine via (hg.continuousAt.comp (f := fun y => f y 0) hf.base) hd ?_
  filter_upwards [hf.diff, hf.base.eventually (hg.eventually (by simp))] with y hy h'
  exact (h'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hy.hasDerivAt

theorem pair {g : P → ℝ → F} (hf : Param f p) (hg : Param g p) :
    Param (fun y t => (f y t,g y t)) p := by
  refine via (hf.base.prodMk hg.base) (hf.rate.prodMk hg.rate) ?_
  filter_upwards [hf.diff,hg.diff] with y h h'
  exact h.hasDerivAt.prodMk h'.hasDerivAt

theorem add {g : P → ℝ → E} (hf : Param f p) (hg : Param g p) :
    Param (fun y t => f y t + g y t) p :=
  (hf.pair hg).comp (contDiff_fst.add contDiff_snd).contDiffAt

theorem sum {I : Type} (s : Finset I) (u : I → P → ℝ → E) (h : ∀ i, Param (u i) p) :
    Param (fun y t => ∑ i ∈ s, u i y t) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const continuousAt_const
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end Param
end KS.Smooth
