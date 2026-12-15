import KSRefinement.ProjectionSwap
import KSRefinement.NormalWindow
import KSRefinement.ShellBoxes

/-!
# Exact retained fraction for a window on the normal projection

The same identity holds after imposing any event that depends only
on the kernel component. The scale used in the event can therefore
be kept independent of the observables.
-/
noncomputable section
namespace KS.Decay
open MeasureTheory Set Real Metric
open scoped NNReal ENNReal Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {P : Matrix X X ℝ}
  {t : ℝ≥0} {r η C a : ℝ} {F : (X → ℝ) → ℝ≥0∞}

/-- Swapping the normal components preserves the joint weight of
the weighted field and a fresh, independent Gaussian. -/
def NormalGaussian (P : Matrix X X ℝ) (t : ℝ≥0) (F : (X → ℝ) → ℝ≥0∞) :=
  ∀ v w, F (mixNormal P v w) * ENNReal.ofReal (Shell.density t (mixNormal P w v)) =
    F v * ENNReal.ofReal (Shell.density t w)

theorem OrthogonalSplit.gaussian (h : OrthogonalSplit P) (t : ℝ≥0)
    (U : (X → ℝ) → ℝ≥0∞) (hu : ∀ v w, U (mixNormal P v w) = U v) :
    NormalGaussian P t (fun v =>
      ENNReal.ofReal (exp (-(2*(t:ℝ))⁻¹ * mass (P *ᵥ v))) * U v) := by
  intro v w
  dsimp only
  rw [hu,mul_right_comm,mul_right_comm _ (U v),← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,h.normal_density]

theorem NormalGaussian.indicator (h : NormalGaussian P t F) {s : Set (X → ℝ)}
    (hs : ∀ v w, mixNormal P v w ∈ s ↔ v ∈ s) : NormalGaussian P t (s.indicator F) := by
  intro v w
  by_cases hv : v ∈ s
  · rw [indicator_of_mem ((hs _ _).mpr hv),indicator_of_mem hv,h v w]
  rw [indicator_of_not_mem (mt (hs _ _).mp hv),indicator_of_not_mem hv,zero_mul,zero_mul]

def normalWindow (P : Matrix X X ℝ) (r : ℝ) := P.mulVec ⁻¹' closedBall 0 r

theorem normalWindow_measurable (P : Matrix X X ℝ) (r : ℝ) :
    MeasurableSet (normalWindow P r) :=
  (mulVec_continuous P).measurable measurableSet_closedBall

omit [DecidableEq X] in
theorem normalWindow_box [PseudoMetricSpace X] (hp : Rows η C P)
    (he : 0 ≤ η) (hc : 0 ≤ C) (ha : 0 ≤ a) (hr : C*a ≤ r) :
    Shell.box X a ⊆ normalWindow P r := by
  intro v hv
  have hn : ‖v‖ ≤ a := (pi_norm_le_iff_of_nonneg ha).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact (Shell.mem_box.mp hv i).le
  exact mem_closedBall_zero_iff.mpr ((hp.sup_bound he hc v).trans
    ((mul_le_mul_of_nonneg_left hn hc).trans hr))

theorem OrthogonalSplit.fraction (h : OrthogonalSplit P)
    (ht : t ≠ 0) (hf : Measurable F) (hn : NormalGaussian P t F) (r : ℝ) :
    (∫⁻ v, F v) * Shell.law X t (normalWindow P r) = ∫⁻ v in normalWindow P r, F v := by
  let s := normalWindow P r
  let g := fun w : X → ℝ => ENNReal.ofReal (Shell.density t w)
  have hc : Continuous (Shell.density (J := X) t) :=
    continuous_iff_continuousAt.mpr (fun w => (Shell.density_deriv t w).continuousAt)
  have hg : Measurable g := hc.measurable.ennreal_ofReal
  have hs : MeasurableSet s := normalWindow_measurable _ _
  have he : ∫⁻ v, g v = 1 := by
    have hi : Shell.law X t univ = 1 := measure_univ
    rw [Shell.law_density ht,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hi
    exact hi
  let H (z : (X → ℝ) × (X → ℝ)) := F z.1 * s.indicator g z.2
  have hh : Measurable H := (hf.comp measurable_fst).mul ((hg.indicator hs).comp measurable_snd)
  have hx (z : (X → ℝ) × (X → ℝ)) : H (swapNormal P z) = s.indicator F z.1 * g z.2 := by
    have hz : mixNormal P z.2 z.1 ∈ s ↔ z.1 ∈ s := by
      change P *ᵥ mixNormal P z.2 z.1 ∈ closedBall 0 r ↔ P *ᵥ z.1 ∈ closedBall 0 r
      rw [h.projected]
    change F (mixNormal P z.1 z.2) * s.indicator g (mixNormal P z.2 z.1) = _
    by_cases h₁ : z.1 ∈ s
    · rw [indicator_of_mem (hz.mpr h₁),indicator_of_mem h₁]
      exact hn _ _
    rw [indicator_of_not_mem (mt hz.mp h₁),indicator_of_not_mem h₁,mul_zero,zero_mul]
  have hw := h.preserving.lintegral_comp hh
  simp only [hx] at hw
  change _ = (∫⁻ z, F z.1 * s.indicator g z.2 ∂volume.prod volume) at hw
  rw [lintegral_prod_mul (hf.indicator hs).aemeasurable hg.aemeasurable,
    lintegral_prod_mul hf.aemeasurable (hg.indicator hs).aemeasurable,
    he,mul_one,lintegral_indicator hs,lintegral_indicator hs] at hw
  rw [Shell.law_density ht,withDensity_apply _ hs]
  exact hw.symm

end KS.Decay
