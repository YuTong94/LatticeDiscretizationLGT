import KSRefinement.WeightedTransport
import KSRefinement.ShiftSandwich

/-!
# Parameter-dependent triangular maps with pointwise displacement bounds
-/

noncomputable section
namespace KS.Quantile
open MeasureTheory ProbabilityTheory Shell Set
open scoped NNReal

variable {A X Y : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : A → X → ℝ} {R : X → X → Prop} {S : Y → Y → Prop}

def Draw (μ : Measure X) (p : A → X → ℝ) (R : X → X → Prop) :=
  ∃ F : A → X → X, Measurable (Function.uncurry F) ∧
    (∀ a, MeasurePreserving (F a) μ (weighted μ (p a))) ∧ ∀ a x, R x (F a x)

theorem Positive.section_at (hp : Positive (Function.uncurry p)) (a : A) :
    Positive (p a) := hp.comp (measurable_const.prodMk measurable_id)

theorem Draw.scalar {p : A → ℝ → ℝ} (hp : Positive (Function.uncurry p))
    {D : ℝ} (h : ∀ a, RatioBound (p a) D) {t : ℝ≥0} (ht : t ≠ 0) (hd : 0 ≤ D) :
    Draw (gaussianReal 0 t) p (fun x y => |y-x| ≤ D*t) := by
  letI : ∀ a, IsProbabilityMeasure (weighted (gaussianReal 0 t) (p a)) :=
    fun a => (hp.section_at a).prob _
  have H := KS.Quantile.scalar hp h ht hd
  exact ⟨H.draw,H.measurable_draw,H.preserves,H.deviation⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem Draw.trivial [Subsingleton X] (hp : Positive (Function.uncurry p)) (hr : ∀ x, R x x) :
    Draw μ p R := by
  refine ⟨fun _ => id,measurable_snd,fun a => ?_,fun _ => hr⟩
  letI := (hp.section_at a).prob μ
  refine preserves_of_test measurable_id fun g _ => ?_
  letI : Nonempty X := Measure.nonempty_of_neZero μ
  let x := Classical.arbitrary X
  have he : g = fun _ => g x := funext fun y => congrArg g (Subsingleton.elim y x)
  rw [he]
  simp

theorem Draw.equiv (e : Y ≃ᵐ X) (he : MeasurePreserving e ν μ)
    (hp : Positive (Function.uncurry p))
    (hr : ∀ x y, S x y → R (e x) (e y))
    (h : Draw ν (fun a => p a ∘ e) S) : Draw μ p R := by
  obtain ⟨G,hm,hp',hc⟩ := h
  refine ⟨fun a x => e (G a (e.symm x)),?_,fun a => ?_,fun a x => ?_⟩
  · exact e.measurable.comp (hm.comp (measurable_fst.prodMk
      (e.symm.measurable.comp measurable_snd)))
  · exact (weighted_push he (hp.section_at a)).comp ((hp' a).comp he.symm)
  · simpa only [MeasurableEquiv.apply_symm_apply] using hr _ _ (hc a (e.symm x))

theorem Draw.prod {q : A → X × Y → ℝ} (hp : Positive (Function.uncurry q))
    (ht : Draw μ (fun a x => ∫ y, q a (x,y) ∂ν) R)
    (hu : Draw ν (fun a : A × X => fun y => q a.1 (a.2,y)) S) :
    Draw (μ.prod ν) q (fun x y => R x.1 y.1 ∧ S x.2 y.2) := by
  obtain ⟨T,hT,hT',hT''⟩ := ht
  obtain ⟨U,hU,hU',hU''⟩ := hu
  refine ⟨fun a => combine (T a) (fun x => U (a,x)), ?_,fun a => ?_,fun a z => ?_⟩
  · have hl : Measurable (fun z : A × X × Y => T z.1 z.2.1) :=
      hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact hl.prodMk (hU.comp ((measurable_fst.prodMk hl).prodMk
      (measurable_snd.comp measurable_snd)))
  · exact combine_preserves (hp.section_at a) (hT' a)
      (hU.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (fun x => hU' (a,x))
  · exact ⟨hT'' _ _,hU'' _ _⟩

end KS.Quantile
