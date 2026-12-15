import KSRefinement.UniformPulled
import KSRefinement.GradientBox

/-!
# Uniform weighted Hessian estimates in the actual Gaussian variables

The reference matrix is evaluated at zero free coordinates but at the
same background as the full Hessian. Only positivity of this reference
still needs comparison with the identity-background computation.
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block Metric
open scoped Matrix Classical

set_option synthInstance.maxSize 1024

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {a δ d r g θ η C U V D : ℝ}

theorem HardChart.level_control (h : HardChart N T k B r g η C)
    (A : Interaction S) (hA : A.Regular) (m : ℕ) {t : ℝ} (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (hu : δ ≤ d) (ha : a < 1/3)
    (he : EnergyRadius k r C d a)
    (hp : RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) θ U V
      (pulledMatrix N T k B (freeEnergy A m t B))) :
    RowControl (finePos N T k) (finePos N T k) (closedBall 0 d) θ U (V*(2*C))
      (hessian (constrainedEnergy A m t B r)) := by
  have hl {y : Source N T k → ℝ} (hy : y ∈ closedBall 0 d) :=
    he.inside h hb hd hu (mem_closedBall_zero_iff.mp hy)
  have hs {y : Source N T k → ℝ} (hy : y ∈ closedBall 0 d) :=
    h.solution hb hd (hl hy).1
  have hz {y : Source N T k → ℝ} (hy : y ∈ closedBall 0 d) :=
    h.pulled_eq A hA m ht hb hd (hl hy).1 ((hl hy).2.trans ha)
  have hw := hp.comp (g := hardSolve N T k B r) (t := closedBall 0 d)
    (mul_nonneg zero_le_two h.cost.le) (fun _ hy => mem_closedBall_zero_iff.mpr (hl hy).2.le)
    (fun _ hx _ hy => h.solution_lipschitz (hs hy) (hs hx))
  refine ⟨hw.size,hw.slope,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [hz hx]
    exact hw.bound x hx
  rw [hz hx,hz hy]
  exact hw.change x hx y hy

theorem HardChart.level_reference (h : HardChart N T k B r g η C)
    (A : Interaction S) (hA : A.Regular) (m : ℕ) {t : ℝ} (ht : |t| ≤ 1)
    (hb : Axial.Regular δ B) (hd : 0 ≤ δ) (hu : δ ≤ d) (ha : 0 < a) (ha' : a < 1/3)
    (he : EnergyRadius k r C d a)
    (hp : RowControl (finePos N T k) (finePos N T k) (closedBall 0 a) θ U V
      (pulledMatrix N T k B (freeEnergy A m t B)))
    (hr : ExpRows (finePos N T k) (finePos N T k) θ (D*δ)
      (pulledMatrix N T k B (freeEnergy A m t B) 0 -
        referenceHessian N T k B (freeEnergy A m t B))) :
    ExpRows (finePos N T k) (finePos N T k) θ ((V*(2*C*originCost k)+D)*δ)
      (hessian (constrainedEnergy A m t B r) 0 - referenceHessian N T k B (freeEnergy A m t B)) := by
  obtain ⟨hs,hz⟩ := he.inside h hb hd hu (y := 0) (by rw [norm_zero]; exact he.pos.le)
  have hw := (hp.change 0 (mem_closedBall_self ha.le) _ (mem_closedBall_zero_iff.mpr hz.le)).add hr
  rw [sub_add_sub_cancel,sub_zero] at hw
  rw [h.pulled_eq A hA m ht hb hd hs (hz.trans ha')]
  apply hw.mono
  have hl := (h.solution hb hd hs).size
  rw [norm_zero,zero_add] at hl
  exact (add_le_add (mul_le_mul_of_nonneg_left hl hp.slope) le_rfl).trans_eq (by ring)

structure EnergyBounds (N T k : ℕ) [NeZero N] [NeZero T] (B : Links)
    {S : Schedule} (A : Interaction S) (m : ℕ) (t δ r d θ U V D M : ℝ) : Prop where
  regular : ∀ y : Source N T k → ℝ, ‖y‖ ≤ d → ∀ n : ℕ,
    ContDiffAt ℝ n (constrainedEnergy A m t B r) y
  gradient : ‖gradVec (constrainedEnergy A m t B r) (0 : Source N T k → ℝ)‖ ≤ M*δ
  stationary : ∀ y : Source N T k → ℝ, ‖y‖ ≤ d → gradVec (constrainedEnergy A m t B r) y = 0 →
    flatProjection (baseMatrix N T k B) *ᵥ y = 0
  rows : RowControl (finePos N T k) (finePos N T k) (closedBall 0 d) θ U V
    (hessian (constrainedEnergy A m t B r))
  reference : ExpRows (finePos N T k) (finePos N T k) θ (D*δ)
    (hessian (constrainedEnergy A m t B r) 0 - referenceHessian N T k B (freeEnergy A m t B))

theorem constrained_rows (A : Interaction S) (hA : A.Regular) (k : ℕ)
    (hr : 0 < r) (hc : 0 < C) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ d θ U V D M : ℝ, 0 < d ∧ 0 < θ ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ D ∧ 0 ≤ M ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, ∀ {g : ℝ}, HardChart N T k B r g η C →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d → Axial.Regular δ B → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
        EnergyBounds N T k B A m t δ r d θ U V D M := by
  obtain ⟨a,θ,U,V,D,ha,ha',hθ,hU,hV,hD,hp⟩ := uniform_pulled A hA k hr hc hη hη'
  obtain ⟨b,hb⟩ := energy_radius k hr hc ha
  let d := min b a
  have hd := lt_min hb.pos ha
  have he := hb.shrink hc hd (min_le_left ..)
  have ht' : a < 1/3 := ha'.trans_lt (by norm_num)
  obtain ⟨M,hm,hg⟩ := gradient_origin A hA k hc
  have ho := originCost_nonneg k
  refine ⟨d,θ,U,V*(2*C),V*(2*C*originCost k)+D,M,hd,hθ,hU,by positivity,by positivity,hm,?_⟩
  intro N T _ _ B g h δ hδ hu hB m t ht
  obtain ⟨hw,hz⟩ := hp N T B h m ht hδ (hu.trans (min_le_right ..)) hB
  have hi {y : Source N T k → ℝ} (hy : ‖y‖ ≤ d) := he.inside h hB hδ hu hy
  have h₀ : originCost k * δ ≤ d + originCost k * d :=
    (mul_le_mul_of_nonneg_left hu ho).trans (le_add_of_nonneg_left hd.le)
  refine ⟨?_,hg N T B m ht hδ (hu.trans he.curvature) hB h
    ((mul_le_mul_of_nonneg_left h₀ hc.le).trans_lt he.margin)
    ((mul_le_mul_of_nonneg_left h₀ (by positivity)).trans_lt (he.range.trans ht')),?_,
    h.level_control A hA m ht hB hδ hu ht' he hw,
    h.level_reference A hA m ht hB hδ hu ha ht' he hw hz⟩
  · intro y hy n
    exact h.energy_smooth A hA m n ht hB hδ (hi hy).1 ((hi hy).2.trans ht')
  intro y hy
  exact h.critical_kernel A hA m ht hB hδ (hi hy).1 ((hi hy).2.trans ht')

end KS.Flat
