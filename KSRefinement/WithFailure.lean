import KSRefinement.HeatHistory

/-!
# Measurable exceptional sets for simultaneous bounds

The property outside the exceptional set can quantify over
arbitrary fields. No measurability of that property is needed.
-/
noncomputable section
namespace KS
open MeasureTheory Real
open scoped Classical
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {P Q : Ω → Prop} {a b : ℝ}

def WithFailure (μ : Measure Ω) (a : ℝ) (P : Ω → Prop) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤ a ∧ ∀ x ∉ E, P x

theorem WithFailure.weaken (h : WithFailure μ a P) (hle : a ≤ b) : WithFailure μ b P := by
  obtain ⟨E,hE,hp,hh⟩ := h
  exact ⟨E,hE,hp.trans hle,hh⟩

theorem WithFailure.imp (h : WithFailure μ a P) (hp : ∀ x, P x → Q x) : WithFailure μ a Q := by
  obtain ⟨E,hE,he,hh⟩ := h
  exact ⟨E,hE,he,fun x hx => hp x (hh x hx)⟩

theorem WithFailure.and (h : WithFailure μ a P) (h' : WithFailure μ b Q) :
    WithFailure μ (a+b) (fun x => P x ∧ Q x) := by
  obtain ⟨E,hE,he,hh⟩ := h
  obtain ⟨F,hF,hf,hi⟩ := h'
  refine ⟨E∪F,hE.union hF,(measureReal_union_le _ _).trans (add_le_add he hf),?_⟩
  exact fun x hx => ⟨hh x (fun hx' => hx (Or.inl hx')),hi x (fun hx' => hx (Or.inr hx'))⟩

theorem WithFailure.all [Fintype I] {T : I → Ω → Prop} (h : ∀ i, WithFailure μ a (T i)) :
    WithFailure μ (Fintype.card I * a) (fun x => ∀ i, T i x) := by
  choose E hE he hh using h
  refine ⟨⋃ i, E i,MeasurableSet.iUnion hE,(measureReal_iUnion_fintype_le _).trans ?_,?_⟩
  · exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)
  exact fun x hx i => hh i x (fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩))

namespace Tile.Route
variable {N T n k m : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {f : R.Inputs → ℝ}

theorem Moment.outside (h : R.Moment f m b) (hc : Continuous f)
    (ha : 0 < a) (hb : 2*b ≤ a) :
    WithFailure R.joint (exp (-(m:ℝ))) (fun x => f x ≤ a) :=
  ⟨{x | a ≤ |f x|},measurableSet_le measurable_const hc.abs.measurable,h.tail ha hb,
    fun _ hx => (le_abs_self _).trans (le_of_not_ge hx)⟩

end Tile.Route
end KS
