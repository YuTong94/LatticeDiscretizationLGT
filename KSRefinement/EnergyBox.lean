import KSRefinement.ConstrainedRows

/-!
# A uniform box for the energy after solving the constraint
-/
noncomputable section
namespace KS.Decay.RowControl

theorem mono_set {E I J Z : Type} [NormedAddCommGroup E] [Fintype J] [PseudoMetricSpace Z]
    {p : I → Z} {q : J → Z} {s t : Set E} {η A L : ℝ} {U : E → Matrix I J ℝ}
    (h : RowControl p q s η A L U) (ht : t ⊆ s) : RowControl p q t η A L U :=
  ⟨h.size,h.slope,fun _ hx => h.bound _ (ht hx),fun _ hx _ hy => h.change _ (ht hx) _ (ht hy)⟩

end KS.Decay.RowControl

namespace KS.Flat
open Decay Axial Block Metric
open scoped Matrix Classical

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule}
  {B : Links} {A : Interaction S} {m : ℕ} {t δ d r θ U V D M : ℝ}

namespace EnergyBounds

theorem shrink (h : EnergyBounds N T k B A m t δ r d θ U V D M)
    {e : ℝ} (he : e ≤ d) : EnergyBounds N T k B A m t δ r e θ U V D M :=
  ⟨fun y hy => h.regular y (hy.trans he),h.gradient,
    fun y hy => h.stationary y (hy.trans he),h.rows.mono_set (closedBall_subset_closedBall he),
    h.reference⟩

theorem hessian_close (h : EnergyBounds N T k B A m t δ r d θ U V D M)
    {y : Source N T k → ℝ} (hy : ‖y‖ ≤ d) :
    ExpRows (finePos N T k) (finePos N T k) θ (V*‖y‖+D*δ)
      (hessian (constrainedEnergy A m t B r) y - referenceHessian N T k B (freeEnergy A m t B)) := by
  have hv := (h.rows.change 0 (mem_closedBall_self ((norm_nonneg _).trans hy)) y
    (mem_closedBall_zero_iff.mpr hy)).add h.reference
  rwa [sub_add_sub_cancel,sub_zero] at hv

theorem reference_rows (h : EnergyBounds N T k B A m t δ r d θ U V D M) (hd : 0 ≤ d) :
    ExpRows (finePos N T k) (finePos N T k) θ (U+D*δ)
      (referenceHessian N T k B (freeEnergy A m t B)) := by
  have hv := (h.rows.bound 0 (mem_closedBall_self hd)).sub h.reference
  rwa [sub_sub_cancel] at hv

end EnergyBounds

/-- The Gaussian variables and the curvature use the same small radius.
All choices precede the periods, background, incoming ratio and power parameter. -/
theorem uniform_energy_bounds (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ r g η C d θ U V D M : ℝ, 0 < r ∧ 0 < g ∧ 0 < η ∧ η ≤ 1 ∧ 0 < C ∧
      0 < d ∧ d ≤ r ∧ 0 < θ ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ D ∧ 0 ≤ M ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Grid.Repeats N T B →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ d → Axial.Regular δ B →
        HardChart N T k B r g η C ∧ ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
          EnergyBounds N T k B A m t δ r d θ U V D M := by
  obtain ⟨r,g,η,C,hr,hg,hη,hη',hc,h⟩ := hard_chart k
  obtain ⟨d,θ,U,V,D,M,hd,hθ,hU,hV,hD,hM,hw⟩ := constrained_rows A hA k hr hc hη hη'
  refine ⟨r,g,η,C,min d r,θ,U,V,D,M,hr,hg,hη,hη',hc,lt_min hd hr,min_le_right ..,hθ,
    hU,hV,hD,hM,?_⟩
  intro N T _ _ B hp δ hδ hu hB
  have hh := h N T B hp (hB.weaken (hu.trans (min_le_right ..)))
  exact ⟨hh,fun m _ ht => (hw N T B hh hδ (hu.trans (min_le_left ..)) hB m ht).shrink
    (min_le_left ..)⟩

end KS.Flat
