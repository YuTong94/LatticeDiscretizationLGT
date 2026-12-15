import KSRefinement.TaylorNatural
import KSRefinement.InteriorJet
import KSRefinement.ParameterLinks

/-!
# Exponential tails of the first and second derivatives

Approximating one component by dropping distant inputs controls
both derivatives in operator norm. The constants work for every
input and output space, linear truncation and output coordinate.
-/
noncomputable section
namespace KS.Smooth
open Metric Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {f : E → F} {x y : E} {r C : ℝ}

open Decay Real

theorem coefficient_tail (a : KernelCost) (hr : 0 < r) (hc : 0 ≤ C) :
    ∃ b : KernelCost,
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F],
    ∀ (f : E → F) (P : F →L[ℝ] ℝ) (L : E →L[ℝ] E) (R : ℝ),
      (∀ x, ‖x‖ < r → AtBound 3 f x C) →
      (∀ y, ‖P y‖ ≤ ‖y‖) → (∀ x, ‖L x‖ ≤ ‖x‖) → 0 ≤ R →
      (∀ x, ‖x‖ < r → ‖P (f x) - P (f (L x))‖ ≤ a.size * exp (-a.rate*R)) →
        (∀ u, ‖P (fderiv ℝ f 0 u) - P (fderiv ℝ f 0 (L u))‖ ≤
          b.size * exp (-b.rate*R) * ‖u‖) ∧
        (∀ u v, ‖P (fderiv ℝ (fderiv ℝ f) 0 u v) -
          P (fderiv ℝ (fderiv ℝ f) 0 (L u) (L v))‖ ≤
          b.size * exp (-b.rate*R) * ‖u‖ * ‖v‖) := by
  let s := min r 1
  have hs : 0 < s := lt_min hr zero_lt_one
  have hB := AtBound.compCost_nonneg 3 hc 1
  obtain ⟨b,hb⟩ := interior_jet 2 (half_lt_self hs) a (add_nonneg hB hB)
  refine ⟨b,?_⟩
  intro E F _ _ _ _ f P L R hf hp hl hR he
  let I := ContinuousLinearMap.id ℝ E
  let G (M : E →L[ℝ] E) := P ∘ f ∘ M
  let D := fun x => G I x - G L x
  have hG (M : E →L[ℝ] E) (hm : ∀ x, ‖M x‖ ≤ ‖x‖) (x : E) (hx : ‖x‖ < s) :
      AtBound 3 (G M) x (AtBound.compCost 3 C 1) := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
    exact (AtBound.comp (f := M) (x := x) (hf _ ((hm x).trans_lt h₁))
      ((AtBound.unitBall h₂.le 3).contraction M hm)).contraction P hp
  have hw (c : KernelCost) : c.weight R 0 = c.size * exp (-c.rate*R) := by
    rw [KernelCost.weight,Real.dist_eq,sub_zero,abs_of_nonneg hR]
  have hD := hb E ℝ D R 0
    (fun x hx => (hG I (fun _ => le_rfl) x hx).sub (hG L hl x hx))
    (fun x hx => by rw [hw]; exact he x (hx.trans_le (min_le_left ..))) 0
    (by rw [norm_zero]; exact half_pos hs)
  rw [hw] at hD
  have h₀ : ‖(0:E)‖ < s := by rw [norm_zero]; exact hs
  have hg (M : E →L[ℝ] E) (hm : ∀ x, ‖M x‖ ≤ ‖x‖) : ContDiffAt ℝ 2 (G M) 0 :=
    ((hG M hm 0 h₀).lower (show 2 ≤ 3 by decide)).smooth
  have hi := hg I (fun _ => le_rfl)
  have h₁ := hg L hl
  have h₂ : ContDiffAt ℝ 2 f 0 :=
    ((hf 0 (h₀.trans_le (min_le_left ..))).lower (show 2 ≤ 3 by decide)).smooth
  constructor
  · intro u
    have hu := ((fderiv ℝ D 0).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hD.fderiv_le.value (norm_nonneg _))
    unfold D at hu
    rw [fderiv_sub (hi.differentiableAt (by norm_num)) (h₁.differentiableAt (by norm_num)),
      ContinuousLinearMap.sub_apply] at hu
    unfold G at hu
    rw [first_natural (h₂.differentiableAt (by norm_num)),
      first_natural (h₂.differentiableAt (by norm_num))] at hu
    exact hu
  intro u v
  have hu := (fderiv ℝ (fderiv ℝ D) 0).le_opNorm u
  have hv := ((fderiv ℝ (fderiv ℝ D) 0 u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_right
      hD.fderiv_le.fderiv_le.value (norm_nonneg _))) (norm_nonneg _))
  unfold D at hv
  rw [second_sub hi h₁,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply] at hv
  unfold G at hv
  rw [second_natural h₂,second_natural h₂] at hv
  exact hv

end KS.Smooth
