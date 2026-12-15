import KSRefinement.MorseOverlap
import KSRefinement.ShellIntegral

/-!
# Passing from the retained integral to the order-five shell estimate

The auxiliary and main product boxes use the same fine index set.
The premise about the physical support is stated before the nonlinear
change of variables. The inverse estimate gives the box in its image.
-/
noncomputable section
namespace KS.Flat
open Decay Metric MeasureTheory Set
open scoped Matrix ENNReal NNReal

variable {I X : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace I]
  {d : MorseParameters} {x : I → ℝ} {f : (I → ℝ) → ℝ} {s : Set (I → ℝ)}
  {t c D W r R η C : ℝ}

namespace MorseData
variable (h : MorseData f x d.a d.η d.root d.inverse d.ρ d.G d.Q d.V)
include h

theorem image_box (hr : 0 < R) (hd : R ≤ d.image)
    (hi : ball x (2*d.inverse*R) ⊆ s) :
    Shell.box I R ⊆ centeredMorse f x '' s := by
  intro w hw
  have hn : ‖w‖ < R := (pi_norm_lt_iff hr).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact Shell.mem_box.mp hw i
  have hp := hn.trans_le hd
  have hg := (h.inverse_size d.window hp).trans_lt
    (mul_lt_mul_of_pos_left hn (mul_pos zero_lt_two d.inverse_pos))
  refine ⟨x + inverseMorse f x d.domain w,hi ?_,?_⟩
  · rwa [mem_ball,dist_eq_norm,add_sub_cancel_left]
  rw [centeredMorse,add_sub_cancel_left]
  exact (h.solve d.window hp).2.1

variable [MeasurableSpace X] {u : (I → ℝ) → X} {P : Matrix I I ℝ}
  {F : (I → ℝ) → ℝ≥0∞} {v : ℕ → Shell.Row I → ℝ}

theorem represents (ht : 0 < t) (hc : 0 < c)
    (hl : SplitLaw P t.toNNReal F u) (hp : Rows η C P) (he : 0 ≤ η) (hC : 0 ≤ C)
    (hw : (Fintype.card I : ℝ) ≤ W) (hd : Shell.radius c t ≤ d.image)
    (hm : MeasurableSet s) (hs : ∀ y ∈ s, ‖y-x‖ < d.domain)
    (hb : s ⊆ normalWindow P r) (hz : ∀ y ∈ normalWindow P r, y ∉ s → F y = 0)
    (hr : C*c ≤ r) (hi : ball x (2*d.inverse*Shell.radius c t) ⊆ s)
    (hv : Shell.Perturbation v 5 9 (Fintype.card I * D) D)
    (heq : ∀ y ∈ s, F y = ENNReal.ofReal (morseDensity f x t.toNNReal y) *
      ENNReal.ofReal (Shell.weight (Shell.potential v 5 t.toNNReal) 1 (centeredMorse f x y))) :
    Shell.Represents c D W t ((readLaw F u).real univ) (Shell.loopCoeffs v) := by
  have hpos : 0 < Shell.radius c t := by unfold Shell.radius; positivity
  have ho := h.coordinates.overlap hm hs (Real.toNNReal_pos.mpr ht).ne' hl
    (hv.bounded _).meas hb hz heq
  exact ⟨I,inferInstance,inferInstance,v,hv,fun _ _ => rfl,X,I,inferInstance,inferInstance,
    readLaw F u,centeredMorse f x '' s,normalWindow P r,readMorse d f x s u,rfl,max_le hw hw,ho,
    h.image_box hpos hd hi,normalWindow_box hp he hC hc.le hr⟩

end MorseData
end KS.Flat
